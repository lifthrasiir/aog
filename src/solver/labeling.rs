//! Cell-labelling search for puzzles whose pieces are in one-to-one
//! correspondence with known anchor cells:
//!
//! - solitude: every piece holds exactly one clue cell (anchors = clue cells);
//! - rose: every piece holds exactly one cell of each symbol (anchors = the
//!   cells of the first symbol).
//!
//! Each cell gets a set of possible anchor labels. A labelling with one label
//! per cell is a partition, and every partition has exactly one labelling, so
//! solutions are counted exactly. Propagation keeps labels connected to their
//! anchors and enforces area bounds, area clues, compass counts and the rose
//! symbols (each symbol matched one to one with the labels); full
//! validation runs on every complete labelling.
//!
//! Rose puzzles also get cut capacity reasoning and branch on areas first
//! (see `cuts`). Cells are branched on by fewest labels per failure weight:
//! a cell gains weight whenever one of its labels fails to propagate.

use super::Solver;
use crate::types::*;

mod cuts;

const NIL: usize = usize::MAX;

/// More labels than fit in a `u64` domain fall back to other searches.
const MAX_LABELS: usize = 64;

/// Until a first solution is found, give up after this long and let edge
/// search take over (which is faster on loosely constrained puzzles).
const TIME_BUDGET: std::time::Duration = std::time::Duration::from_secs(1);

/// The budget for rose puzzles made of areas (see `cuts`): the area
/// branching suits them far better than edge search.
const AREA_TIME_BUDGET: std::time::Duration = std::time::Duration::from_secs(10);

/// `AOG_LAB_BUDGET` seconds, or `default`.
fn labeling_budget(default: std::time::Duration) -> std::time::Duration {
    static BUDGET: std::sync::OnceLock<Option<std::time::Duration>> = std::sync::OnceLock::new();
    BUDGET
        .get_or_init(|| {
            std::env::var("AOG_LAB_BUDGET")
                .ok()
                .and_then(|v| v.parse::<f64>().ok())
                .map(std::time::Duration::from_secs_f64)
        })
        .unwrap_or(default)
}

/// Cells counted (as a list) and how many of them a piece holds.
type DirCounts = Vec<(Vec<CellId>, usize)>;
/// Cells counted (as a mask) and how many of them a piece holds at least.
type MaskCounts = Vec<(Vec<bool>, usize)>;

struct Labeling {
    labels: usize,
    anchor: Vec<CellId>,
    /// Neighbours across edges that are not Cut.
    adj: Vec<Vec<CellId>>,
    /// Existing cells.
    cells: Vec<CellId>,
    /// Pairs joined by a decided Uncut edge (same label).
    same: Vec<(CellId, CellId)>,
    /// Pairs split by a decided Cut edge (different labels).
    split: Vec<(CellId, CellId)>,
    min_area: usize,
    max_area: usize,
    /// (cell, area)
    areas: Vec<(CellId, usize)>,
    /// (cell, [(direction cells, count)])
    compasses: Vec<(CellId, DirCounts)>,
    /// Cells of each non-anchor rose symbol; each label takes exactly one.
    rose_groups: Vec<Vec<CellId>>,
    /// Lower bounds a piece meets once it holds the cell: (cell, [(cells
    /// counted, at least)]), from area and compass clues.
    count_clues: Vec<(CellId, MaskCounts)>,
    /// Every existing cell, for the area lower bound.
    all_mask: Vec<bool>,
    /// Rose symbol of each cell (u8::MAX: none).
    sym: Vec<u8>,
    /// Cells of each rose symbol, the anchor symbol included.
    gems_by_sym: Vec<Vec<CellId>>,
    /// Cut capacity reasoning (rose puzzles), see `cuts`.
    cuts: Option<cuts::Cuts>,
    /// Time to find a first solution before giving up.
    budget: std::time::Duration,
}

/// Depth-first search state for `Labeling::articulation`.
struct Dfs<'a> {
    lab: &'a Labeling,
    dom: &'a [u64],
    bit: u64,
    needs: &'a [(&'a [bool], usize)],
    time: usize,
    disc: Vec<usize>,
    low: Vec<usize>,
    /// Per cell: counts of each need within its DFS subtree.
    sub: Vec<Vec<usize>>,
    /// Per cell: its DFS subtree holds a cell decided to the label.
    sub_def: Vec<bool>,
    /// Cells to force to the label.
    forced: Vec<CellId>,
    /// Counts of each need over all reachable cells.
    total: Vec<usize>,
}

impl Dfs<'_> {
    fn visit(&mut self, c: CellId, root: bool) {
        self.time += 1;
        self.disc[c] = self.time;
        self.low[c] = self.time;
        let k = self.needs.len();
        let mut own = vec![0usize; k];
        for (i, (mask, _)) in self.needs.iter().enumerate() {
            own[i] = mask[c] as usize;
        }
        let mut def = self.dom[c] == self.bit;
        // Needs counted in the subtrees only x reaches.
        let mut cut_off = vec![0usize; k];
        let mut cut_def = false;
        for idx in 0..self.lab.adj[c].len() {
            let o = self.lab.adj[c][idx];
            if self.dom[o] & self.bit == 0 {
                continue;
            }
            if self.disc[o] == 0 {
                self.visit(o, false);
                self.low[c] = self.low[c].min(self.low[o]);
                for (x, y) in own.iter_mut().zip(&self.sub[o]) {
                    *x += y;
                }
                def |= self.sub_def[o];
                if !root && self.low[o] >= self.disc[c] {
                    for (x, y) in cut_off.iter_mut().zip(&self.sub[o]) {
                        *x += y;
                    }
                    cut_def |= self.sub_def[o];
                }
            } else {
                self.low[c] = self.low[c].min(self.disc[o]);
            }
        }
        if !root && self.dom[c] != self.bit {
            // Without c the label keeps total - cut_off - c of each need.
            let short = self.needs.iter().enumerate().any(|(i, (mask, at_least))| {
                self.total[i] - cut_off[i] - (mask[c] as usize) < *at_least
            });
            if cut_def || short {
                self.forced.push(c);
            }
        }
        self.sub[c] = own;
        self.sub_def[c] = def;
    }
}

impl Labeling {
    /// Cells every completion of label `l` must pass through: removing one
    /// cuts off a cell decided to `l`, or leaves too few cells for one of
    /// the label's lower bounds. Returns whether domains changed.
    fn articulation(&self, dom: &mut [u64], l: usize) -> bool {
        let n = dom.len();
        let bit = 1u64 << l;
        let mut needs: Vec<(&[bool], usize)> = Vec::new();
        if self.min_area > 1 {
            needs.push((&self.all_mask, self.min_area));
        }
        for (c, list) in &self.count_clues {
            if dom[*c] == bit {
                for (mask, v) in list {
                    needs.push((mask, *v));
                }
            }
        }
        let needs = &needs[..];
        let a = self.anchor[l];
        // Totals over the cells reachable from the anchor.
        let mut total = vec![0usize; needs.len()];
        let mut seen = vec![false; n];
        let mut stack = vec![a];
        seen[a] = true;
        while let Some(c) = stack.pop() {
            for (i, (mask, _)) in needs.iter().enumerate() {
                total[i] += mask[c] as usize;
            }
            for &o in &self.adj[c] {
                if !seen[o] && dom[o] & bit != 0 {
                    seen[o] = true;
                    stack.push(o);
                }
            }
        }
        let mut dfs = Dfs {
            lab: self,
            dom,
            bit,
            needs,
            time: 0,
            disc: vec![0; n],
            low: vec![0; n],
            sub: vec![Vec::new(); n],
            sub_def: vec![false; n],
            forced: Vec::new(),
            total,
        };
        dfs.visit(a, true);
        let forced = dfs.forced;
        for &c in &forced {
            dom[c] = bit;
        }
        !forced.is_empty()
    }
}

fn single(d: u64) -> Option<usize> {
    (d != 0 && d & (d - 1) == 0).then(|| d.trailing_zeros() as usize)
}

impl Labeling {
    /// Propagate to a fixpoint.
    fn propagate(&self, dom: &mut [u64]) -> Result<(), ()> {
        let mut stack = Vec::new();
        let mut seen = vec![false; dom.len()];
        loop {
            let mut changed = false;
            for &(a, b) in &self.same {
                let d = dom[a] & dom[b];
                if d != dom[a] || d != dom[b] {
                    dom[a] = d;
                    dom[b] = d;
                    changed = true;
                }
            }
            for &(a, b) in &self.split {
                for (x, y) in [(a, b), (b, a)] {
                    if let Some(l) = single(dom[x]) {
                        if dom[y] >> l & 1 == 1 {
                            dom[y] &= !(1 << l);
                            changed = true;
                        }
                    }
                }
            }
            // Connectivity: a label survives only where its anchor reaches.
            for l in 0..self.labels {
                let bit = 1u64 << l;
                seen.iter_mut().for_each(|s| *s = false);
                let a = self.anchor[l];
                if dom[a] & bit == 0 {
                    return Err(());
                }
                seen[a] = true;
                stack.push(a);
                while let Some(c) = stack.pop() {
                    for &o in &self.adj[c] {
                        if !seen[o] && dom[o] & bit != 0 {
                            seen[o] = true;
                            stack.push(o);
                        }
                    }
                }
                for &c in &self.cells {
                    if !seen[c] && dom[c] & bit != 0 {
                        dom[c] &= !bit;
                        changed = true;
                    }
                }
            }
            if self.cells.iter().any(|&c| dom[c] == 0) {
                return Err(());
            }
            if !changed {
                for l in 0..self.labels {
                    if self.articulation(dom, l) {
                        changed = true;
                    }
                }
                if changed {
                    continue;
                }
                if self.rose_matching(dom)? {
                    continue;
                }
                if let Some(cuts) = &self.cuts {
                    if self.cut_propagate(cuts, dom)? {
                        continue;
                    }
                }
            }
            // Area bounds per label.
            for l in 0..self.labels {
                match self.bound_count(dom, l, &self.cells, self.min_area, self.max_area) {
                    None => return Err(()),
                    Some(ch) => changed |= ch,
                }
            }
            for &(c, v) in &self.areas {
                if let Some(l) = single(dom[c]) {
                    match self.bound_count(dom, l, &self.cells, v, v) {
                        None => return Err(()),
                        Some(ch) => changed |= ch,
                    }
                }
            }
            for (c, dirs) in &self.compasses {
                if let Some(l) = single(dom[*c]) {
                    for (cells, v) in dirs {
                        match self.bound_count(dom, l, cells, *v, *v) {
                            None => return Err(()),
                            Some(ch) => changed |= ch,
                        }
                    }
                }
            }
            for group in &self.rose_groups {
                for l in 0..self.labels {
                    let bit = 1u64 << l;
                    let mut cand = 0;
                    let mut last = 0;
                    let mut fixed = None;
                    for &c in group {
                        if dom[c] & bit != 0 {
                            cand += 1;
                            last = c;
                            if dom[c] == bit {
                                if fixed.is_some() {
                                    return Err(());
                                }
                                fixed = Some(c);
                            }
                        }
                    }
                    if cand == 0 {
                        return Err(());
                    }
                    if let Some(f) = fixed {
                        for &c in group {
                            if c != f && dom[c] & bit != 0 {
                                dom[c] &= !bit;
                                changed = true;
                            }
                        }
                    } else if cand == 1 {
                        dom[last] = bit;
                        changed = true;
                    }
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }

    /// All-different over each rose group (its cells take distinct labels,
    /// one per label): drop the labels no perfect matching supports.
    fn rose_matching(&self, dom: &mut [u64]) -> Result<bool, ()> {
        let mut changed = false;
        for group in &self.rose_groups {
            if !group_matches(group, dom, None) {
                return Err(());
            }
            for (i, &c) in group.iter().enumerate() {
                let mut rest = if dom[c].count_ones() > 1 { dom[c] } else { 0 };
                while rest != 0 {
                    let l = rest.trailing_zeros() as usize;
                    rest &= rest - 1;
                    if !group_matches(group, dom, Some((i, l))) {
                        dom[c] &= !(1u64 << l);
                        changed = true;
                    }
                }
            }
        }
        Ok(changed)
    }

    /// Among `cells`, label `l` must take between `lo` and `hi` cells.
    /// Returns None on contradiction, otherwise whether domains changed.
    fn bound_count(
        &self,
        dom: &mut [u64],
        l: usize,
        cells: &[CellId],
        lo: usize,
        hi: usize,
    ) -> Option<bool> {
        let bit = 1u64 << l;
        let (mut possible, mut definite) = (0, 0);
        for &c in cells {
            if dom[c] & bit != 0 {
                possible += 1;
                if dom[c] == bit {
                    definite += 1;
                }
            }
        }
        if possible < lo || definite > hi {
            return None;
        }
        let mut changed = false;
        if definite == hi && possible > definite {
            for &c in cells {
                if dom[c] & bit != 0 && dom[c] != bit {
                    dom[c] &= !bit;
                    changed = true;
                }
            }
        } else if possible == lo && definite < possible {
            for &c in cells {
                if dom[c] & bit != 0 && dom[c] != bit {
                    dom[c] = bit;
                    changed = true;
                }
            }
        }
        Some(changed)
    }
}

impl Solver {
    /// Try the labelling search; returns false (having found nothing) when
    /// the puzzle has no suitable anchors or the search ran out of budget
    /// before finding a solution.
    pub(crate) fn solve_labeling(&mut self) -> bool {
        let Some(mut lab) = self.build_labeling() else {
            return false;
        };
        let n = self.grid.num_cells();
        let full = if lab.labels == 64 {
            u64::MAX
        } else {
            (1u64 << lab.labels) - 1
        };
        let mut dom = vec![0u64; n];
        for &c in &lab.cells {
            dom[c] = full;
        }
        for (l, &a) in lab.anchor.iter().enumerate() {
            dom[a] = 1 << l;
        }
        lab.cells.sort_unstable();
        lab.cuts = lab.find_cuts(&dom);
        if lab.cuts.as_ref().is_some_and(|cuts| cuts.area_count() >= 2) {
            lab.budget = labeling_budget(AREA_TIME_BUDGET);
        }
        tracing::info!(labels = lab.labels, "labeling search");
        let started = std::time::Instant::now();
        let mut weight = vec![1.0; n];
        let finished = self.labeling_search(&lab, &mut weight, dom, false, started);
        if !finished {
            tracing::info!("labeling search: out of budget, falling back");
        }
        finished
    }

    fn build_labeling(&self) -> Option<Labeling> {
        let n = self.grid.num_cells();
        let clues = &self.puzzle.cell_clues;
        let anchor: Vec<CellId> = if self.puzzle.rules.solitude {
            clues.iter().map(|cl| cl.cell()).collect()
        } else if self.rose_bits_all != 0 {
            let first = self.rose_bits_all.trailing_zeros() as u8;
            (0..n)
                .filter(|&c| self.grid.cell_exists[c] && self.cell_rose_sym[c] == first)
                .collect()
        } else {
            return None;
        };
        if anchor.is_empty() || anchor.len() > MAX_LABELS {
            return None;
        }

        let mut adj = vec![Vec::new(); n];
        let mut same = Vec::new();
        let mut split = Vec::new();
        for e in 0..self.grid.num_edges() {
            let (a, b) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            match self.edges[e] {
                EdgeState::Cut => split.push((a, b)),
                EdgeState::Uncut => {
                    same.push((a, b));
                    adj[a].push(b);
                    adj[b].push(a);
                }
                EdgeState::Unknown => {
                    adj[a].push(b);
                    adj[b].push(a);
                }
            }
        }
        let cells: Vec<CellId> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();

        let mut areas = Vec::new();
        let mut compasses = Vec::new();
        for cl in clues {
            match cl {
                CellClue::Area { cell, value } => areas.push((*cell, *value)),
                CellClue::Compass { cell, compass } => {
                    let (cr, cc) = self.grid.cell_pos(*cell);
                    let spec = [compass.n, compass.s, compass.e, compass.w];
                    let mut dirs = Vec::new();
                    for (k, v) in spec.iter().enumerate() {
                        let Some(v) = *v else { continue };
                        let dir_cells: Vec<CellId> = cells
                            .iter()
                            .copied()
                            .filter(|&c| {
                                let (r, col) = self.grid.cell_pos(c);
                                match k {
                                    0 => r < cr,
                                    1 => r > cr,
                                    2 => col > cc,
                                    _ => col < cc,
                                }
                            })
                            .collect();
                        dirs.push((dir_cells, v));
                    }
                    compasses.push((*cell, dirs));
                }
                _ => {}
            }
        }

        let mut rose_groups = Vec::new();
        if self.rose_bits_all != 0 {
            // With rose anchors the first symbol is the anchor set itself.
            let skip = if self.puzzle.rules.solitude {
                u32::MAX
            } else {
                self.rose_bits_all.trailing_zeros()
            };
            for s in 0..8u8 {
                if self.rose_bits_all >> s & 1 == 0 || s as u32 == skip {
                    continue;
                }
                let group: Vec<CellId> = cells
                    .iter()
                    .copied()
                    .filter(|&c| self.cell_rose_sym[c] == s)
                    .collect();
                if group.len() != anchor.len() {
                    return None; // rose counts differ: no solution elsewhere
                }
                rose_groups.push(group);
            }
        }

        let all_mask: Vec<bool> = (0..n).map(|c| self.grid.cell_exists[c]).collect();
        let mut count_clues: Vec<(CellId, MaskCounts)> = Vec::new();
        for &(c, v) in &areas {
            count_clues.push((c, vec![(all_mask.clone(), v)]));
        }
        for (c, dirs) in &compasses {
            let list = dirs
                .iter()
                .filter(|(_, v)| *v > 0)
                .map(|(dir_cells, v)| {
                    let mut mask = vec![false; n];
                    for &d in dir_cells {
                        mask[d] = true;
                    }
                    (mask, *v)
                })
                .collect();
            count_clues.push((*c, list));
        }
        let sym: Vec<u8> = (0..n)
            .map(|c| {
                if self.grid.cell_exists[c] {
                    self.cell_rose_sym[c]
                } else {
                    u8::MAX
                }
            })
            .collect();
        let mut gems_by_sym = vec![Vec::new(); 8];
        for &c in &cells {
            if sym[c] != u8::MAX {
                gems_by_sym[sym[c] as usize].push(c);
            }
        }
        Some(Labeling {
            sym,
            gems_by_sym,
            cuts: None,
            budget: labeling_budget(TIME_BUDGET),
            count_clues,
            all_mask,
            labels: anchor.len(),
            anchor,
            adj,
            cells,
            same,
            split,
            min_area: self.eff_min_area.max(1),
            max_area: self.eff_max_area,
            areas,
            compasses,
            rose_groups,
        })
    }

    /// Returns false when abandoned for the time budget (only possible
    /// before any solution was found, so nothing has been recorded).
    /// `weight[c]` counts the children of cell c that failed to propagate;
    /// `propagated`: `dom` is already at a fixpoint.
    fn labeling_search(
        &mut self,
        lab: &Labeling,
        weight: &mut [f64],
        mut dom: Vec<u64>,
        propagated: bool,
        started: std::time::Instant,
    ) -> bool {
        if self.halted() {
            return true;
        }
        if self.solution_count == 0 && started.elapsed() > lab.budget {
            return false;
        }
        self.node_count += 1;
        self.report_progress();
        if !propagated && lab.propagate(&mut dom).is_err() {
            return true;
        }
        // Rose areas first: which area gives each label each symbol.
        if let Some((l, inside, outside)) = lab
            .cuts
            .as_ref()
            .and_then(|cuts| lab.area_branch(cuts, &dom))
        {
            for side in [&outside, &inside] {
                let mut next = dom.clone();
                for &g in side {
                    next[g] &= !(1u64 << l);
                }
                if !self.labeling_search(lab, weight, next, false, started) {
                    return false;
                }
                if self.halted() {
                    return true;
                }
            }
            return true;
        }
        // Branch on the undecided cell with the fewest labels per failure
        // weight, preferring cells next to decided ones.
        let mut best: Option<(f64, bool, CellId)> = None;
        for &c in &lab.cells {
            let k = dom[c].count_ones();
            if k <= 1 {
                continue;
            }
            let score = k as f64 / weight[c];
            let touches = lab.adj[c].iter().any(|&o| single(dom[o]).is_some());
            let better = match best {
                None => true,
                Some((bs, bt, _)) => score < bs || (score == bs && touches && !bt),
            };
            if better {
                best = Some((score, touches, c));
            }
        }
        let Some((_, _, c)) = best else {
            self.labeling_leaf(lab, &dom);
            return true;
        };
        let mut rest = dom[c];
        while rest != 0 {
            let l = rest.trailing_zeros();
            rest &= rest - 1;
            let mut next = dom.clone();
            next[c] = 1 << l;
            if lab.propagate(&mut next).is_err() {
                weight[c] += 1.0;
                continue;
            }
            if !self.labeling_search(lab, weight, next, true, started) {
                return false;
            }
            if self.halted() {
                return true;
            }
        }
        true
    }

    fn labeling_leaf(&mut self, lab: &Labeling, dom: &[u64]) {
        let n = self.grid.num_cells();
        let mut cell_to_piece = vec![usize::MAX; n];
        let mut cells_of: Vec<Vec<CellId>> = vec![Vec::new(); lab.labels];
        for &c in &lab.cells {
            let l = dom[c].trailing_zeros() as usize;
            cell_to_piece[c] = l;
            cells_of[l].push(c);
        }
        let pieces: Vec<Piece> = cells_of
            .into_iter()
            .map(|cells| {
                let shape = self.shape_of(&cells);
                Piece {
                    area: cells.len(),
                    cells,
                    canonical: shape,
                }
            })
            .collect();
        let snap = self.snapshot();
        self.set_edges_from_pieces(&pieces, &cell_to_piece);
        if self.validate(&pieces) {
            self.save_solution(pieces);
        }
        self.restore(snap);
    }
}

/// A perfect matching of the `group` cells to their labels within `dom`
/// (cell `force.0` taking label `force.1` when given). Groups have exactly
/// one cell per label.
fn group_matches(group: &[CellId], dom: &[u64], force: Option<(usize, usize)>) -> bool {
    let doms: Vec<u64> = group
        .iter()
        .enumerate()
        .map(|(i, &c)| match force {
            Some((j, l)) if j == i => 1u64 << l,
            Some((_, l)) => dom[c] & !(1u64 << l),
            None => dom[c],
        })
        .collect();
    fn augment(i: usize, doms: &[u64], owner: &mut [usize], seen: &mut u64) -> bool {
        let mut rest = doms[i] & !*seen;
        while rest != 0 {
            let l = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            *seen |= 1 << l;
            if owner[l] == NIL || augment(owner[l], doms, owner, seen) {
                owner[l] = i;
                return true;
            }
        }
        false
    }
    let mut owner = vec![NIL; 64];
    (0..doms.len()).all(|i| augment(i, &doms, &mut owner, &mut 0))
}
