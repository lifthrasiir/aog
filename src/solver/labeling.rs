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
//! symbols; full validation runs on every complete labelling.

use super::Solver;
use crate::types::*;

/// More labels than fit in a `u64` domain fall back to other searches.
const MAX_LABELS: usize = 64;

/// Until a first solution is found, give up after this long and let edge
/// search take over (which is faster on loosely constrained puzzles).
const TIME_BUDGET: std::time::Duration = std::time::Duration::from_secs(1);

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
    compasses: Vec<(CellId, Vec<(Vec<CellId>, usize)>)>,
    /// Cells of each non-anchor rose symbol; each label takes exactly one.
    rose_groups: Vec<Vec<CellId>>,
}

fn single(d: u64) -> Option<usize> {
    (d != 0 && d & (d - 1) == 0).then(|| d.trailing_zeros() as usize)
}

impl Labeling {
    /// Propagate to a fixpoint; false on contradiction.
    fn propagate(&self, dom: &mut [u64]) -> bool {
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
                    return false;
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
                return false;
            }
            // Area bounds per label.
            for l in 0..self.labels {
                match self.bound_count(dom, l, &self.cells, self.min_area, self.max_area) {
                    None => return false,
                    Some(ch) => changed |= ch,
                }
            }
            for &(c, v) in &self.areas {
                if let Some(l) = single(dom[c]) {
                    match self.bound_count(dom, l, &self.cells, v, v) {
                        None => return false,
                        Some(ch) => changed |= ch,
                    }
                }
            }
            for (c, dirs) in &self.compasses {
                if let Some(l) = single(dom[*c]) {
                    for (cells, v) in dirs {
                        match self.bound_count(dom, l, cells, *v, *v) {
                            None => return false,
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
                                    return false;
                                }
                                fixed = Some(c);
                            }
                        }
                    }
                    if cand == 0 {
                        return false;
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
                return true;
            }
        }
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
        tracing::info!(labels = lab.labels, "labeling search");
        let started = std::time::Instant::now();
        let finished = self.labeling_search(&lab, dom, started);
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

        Some(Labeling {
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
    fn labeling_search(
        &mut self,
        lab: &Labeling,
        mut dom: Vec<u64>,
        started: std::time::Instant,
    ) -> bool {
        if self.solution_count >= 2 {
            return true;
        }
        if self.solution_count == 0 && started.elapsed() > TIME_BUDGET {
            return false;
        }
        self.node_count += 1;
        self.report_progress();
        if !lab.propagate(&mut dom) {
            return true;
        }
        // Branch on the undecided cell with the fewest labels, preferring
        // cells next to decided ones.
        let mut best: Option<(u32, bool, CellId)> = None;
        for &c in &lab.cells {
            let k = dom[c].count_ones();
            if k <= 1 {
                continue;
            }
            let touches = lab.adj[c].iter().any(|&o| single(dom[o]).is_some());
            let key = (k, !touches, c);
            if best.is_none_or(|b| key < b) {
                best = Some(key);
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
            if !self.labeling_search(lab, next, started) {
                return false;
            }
            if self.solution_count >= 2 {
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
