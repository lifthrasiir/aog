//! SAT backend (CaDiCaL) with lazily added constraints.
//!
//! One variable per edge between existing cells, true when the edge is Cut.
//! Local rules are clauses from the start: no vertex with exactly one split
//! edge (true for any partition), bricky and loopy junctions, palisades and
//! the watchtowers decided by their four cells. Everything global is checked
//! on each model: the pieces are computed and every violation adds a clause
//! excluding it, until a model passes `validate`. Each solution is then
//! excluded in turn to count up to two.

use super::Solver;
use crate::polyomino;
use crate::types::*;

/// Lets CaDiCaL stop when the solver is told to.
pub(super) struct StopFlag(Option<std::sync::Arc<std::sync::atomic::AtomicBool>>);

impl cadical::Callbacks for StopFlag {
    fn terminate(&mut self) -> bool {
        self.0
            .as_ref()
            .is_some_and(|s| s.load(std::sync::atomic::Ordering::Relaxed))
    }
}

pub(super) struct Sat {
    pub(super) solver: cadical::Solver<StopFlag>,
    /// Variable of each edge between existing cells (0 when none).
    pub(super) var: Vec<i32>,
    /// Edges with a variable.
    pub(super) real: Vec<EdgeId>,
    /// Last variable allocated.
    pub(super) top: i32,
    /// Anchor cells, see `sat_anchor`.
    pub(super) anchors: Vec<CellId>,
    /// `member[k][c]`: cell c lies in the piece of anchor k (0: never).
    pub(super) member: Vec<Vec<i32>>,
}

impl Sat {
    /// Literal "edge e is Cut" (or Uncut when `cut` is false).
    pub(super) fn lit(&self, e: EdgeId, cut: bool) -> i32 {
        if cut {
            self.var[e]
        } else {
            -self.var[e]
        }
    }
}

/// Pieces of a model: cell -> piece index, and the cells of each piece.
pub(super) struct Parts {
    pub(super) of: Vec<usize>,
    pub(super) cells: Vec<Vec<CellId>>,
}

impl Solver {
    /// `AOG_SAT` set: the SAT backend alone, without a time budget.
    pub(crate) fn sat_only() -> bool {
        std::env::var_os("AOG_SAT").is_some()
    }

    /// Solve with the SAT backend, counting up to two solutions. When told
    /// to stop (see `halted`) nothing is recorded and false is returned;
    /// otherwise the solutions found are recorded and true is returned.
    pub(crate) fn solve_sat(&mut self) -> bool {
        let mut sat = self.build_sat();
        sat.solver.set_callbacks(Some(StopFlag(self.stop.clone())));
        // Debugging aid: with --solution-kill, AOG_SAT_FIX pins the known
        // solution, so "No solution" means some clause is unsound.
        if !self.debug_known_solution.is_empty() && std::env::var_os("AOG_SAT_FIX").is_some() {
            for &e in &sat.real.clone() {
                let st = self.debug_known_solution[e];
                if st != EdgeState::Unknown {
                    sat.solver.add_clause([sat.lit(e, st == EdgeState::Cut)]);
                }
            }
        }
        let started = std::time::Instant::now();
        let mut rounds = 0usize;
        let mut found: Vec<(Vec<Piece>, Vec<usize>)> = Vec::new();
        let mut finished = true;
        loop {
            rounds += 1;
            if self.halted() {
                finished = false;
                break;
            }
            match sat.solver.solve() {
                Some(true) => {}
                Some(false) => break,
                None => {
                    finished = false;
                    break;
                }
            }
            let cut: Vec<bool> = (0..self.grid.num_edges())
                .map(|e| sat.var[e] != 0 && sat.solver.value(sat.var[e]) == Some(true))
                .collect();
            let parts = self.sat_parts(&cut);
            let mut added = self.sat_consistency(&mut sat, &cut, &parts);
            if added == 0 {
                added = self.sat_piece_rules(&mut sat, &cut, &parts);
            }
            if added == 0 {
                added = self.sat_group_rules(&mut sat, &cut, &parts);
            }
            if added == 0 {
                let pieces = self.sat_pieces(&parts);
                let mut cell_to_piece = parts.of.clone();
                for c in 0..cell_to_piece.len() {
                    if !self.grid.cell_exists[c] {
                        cell_to_piece[c] = usize::MAX;
                    }
                }
                let snap = self.snapshot();
                self.set_edges_from_pieces(&pieces, &cell_to_piece);
                let valid = self.validate(&pieces);
                self.restore(snap);
                if valid {
                    found.push((pieces, cell_to_piece));
                    if found.len() >= 2 {
                        break;
                    }
                }
                // Exclude this model (a solution, or a violation not
                // localised above).
                let clause: Vec<i32> = sat.real.iter().map(|&e| sat.lit(e, !cut[e])).collect();
                sat.solver.add_clause(clause);
            }
            if rounds % 1000 == 0 {
                tracing::debug!(rounds, secs = started.elapsed().as_secs_f64(), "sat rounds");
            }
        }
        tracing::info!(
            rounds,
            clauses = sat.solver.num_clauses(),
            solutions = found.len(),
            finished,
            "sat backend"
        );
        if !finished {
            return false;
        }
        for (pieces, cell_to_piece) in found {
            let snap = self.snapshot();
            self.set_edges_from_pieces(&pieces, &cell_to_piece);
            self.save_solution(pieces);
            self.restore(snap);
        }
        true
    }

    fn build_sat(&self) -> Sat {
        let ne = self.grid.num_edges();
        let mut var = vec![0i32; ne];
        let mut real = Vec::new();
        for (e, v) in var.iter_mut().enumerate() {
            let (a, b) = self.grid.edge_cells(e);
            if self.grid.cell_exists[a] && self.grid.cell_exists[b] {
                real.push(e);
                *v = real.len() as i32;
            }
        }
        let top = real.len() as i32;
        let mut sat = Sat {
            solver: cadical::Solver::<StopFlag>::new(),
            var,
            real,
            top,
            anchors: Vec::new(),
            member: Vec::new(),
        };
        // Decided edges.
        for &e in &sat.real.clone() {
            match self.edges[e] {
                EdgeState::Cut => sat.solver.add_clause([sat.lit(e, true)]),
                EdgeState::Uncut => sat.solver.add_clause([sat.lit(e, false)]),
                EdgeState::Unknown => {}
            }
        }
        self.sat_vertex_clauses(&mut sat);
        self.sat_palisade_clauses(&mut sat);
        self.sat_anchor_clauses(&mut sat);
        sat
    }

    /// Forbid assignments of `vars` (literal "cut" each) under which
    /// `allowed(cut mask over all positions)` fails; `fixed` holds the
    /// constant positions.
    fn forbid_patterns(
        sat: &mut Sat,
        vars: &[(usize, EdgeId)],
        fixed: u8,
        allowed: &dyn Fn(u8) -> bool,
    ) {
        for assign in 0u32..(1 << vars.len()) {
            let mut mask = fixed;
            for (i, &(pos, _)) in vars.iter().enumerate() {
                if assign >> i & 1 != 0 {
                    mask |= 1 << pos;
                }
            }
            if !allowed(mask) {
                let clause: Vec<i32> = vars
                    .iter()
                    .enumerate()
                    .map(|(i, &(_, e))| sat.lit(e, assign >> i & 1 == 0))
                    .collect();
                sat.solver.add_clause(clause);
            }
        }
    }

    fn sat_vertex_clauses(&self, sat: &mut Sat) {
        let (bricky, loopy) = (self.puzzle.rules.bricky, self.puzzle.rules.loopy);
        let exists = |c: Option<CellId>| c.is_some_and(|c| self.grid.cell_exists[c]);
        for i in 0..=self.grid.rows {
            for j in 0..=self.grid.cols {
                let [nw, ne, sw, se] = self.grid.vertex_cells(i, j);
                let mut fixed = 0u8;
                let mut vars = Vec::new();
                for (pos, (a, b)) in [(nw, ne), (sw, se), (nw, sw), (ne, se)]
                    .into_iter()
                    .enumerate()
                {
                    match (exists(a), exists(b)) {
                        (true, true) => {
                            let e = self.grid.edge_between(a.unwrap(), b.unwrap()).unwrap();
                            vars.push((pos, e));
                        }
                        (false, false) => {}
                        _ => fixed |= 1 << pos,
                    }
                }
                if vars.is_empty() {
                    continue;
                }
                Self::forbid_patterns(sat, &vars, fixed, &|m| {
                    let k = m.count_ones();
                    k != 1 && !(bricky && k == 4) && !(loopy && k == 3)
                });
            }
        }
        // Watchtowers whose value their cells decide alone.
        for clue in &self.puzzle.vertex_clues {
            let (vi, vj) = self.grid.vertex_pos(clue.vertex);
            let cells: Vec<CellId> = self
                .grid
                .vertex_cells(vi, vj)
                .into_iter()
                .flatten()
                .filter(|&c| self.grid.cell_exists[c])
                .collect();
            let all_cut = clue.value == cells.len();
            if clue.value != 1 && !all_cut {
                continue;
            }
            for (x, &a) in cells.iter().enumerate() {
                for &b in &cells[x + 1..] {
                    if let Some(e) = self.grid.edge_between(a, b) {
                        sat.solver.add_clause([sat.lit(e, all_cut)]);
                    }
                }
            }
        }
    }

    fn sat_palisade_clauses(&self, sat: &mut Sat) {
        for clue in &self.puzzle.cell_clues {
            let CellClue::Palisade { cell, kind } = clue else {
                continue;
            };
            let mut fixed = 0u8;
            let mut vars = Vec::new();
            for (pos, e) in self
                .grid
                .cell_edges(*cell)
                .into_array()
                .into_iter()
                .enumerate()
            {
                match e {
                    Some(e) if sat.var[e] != 0 => vars.push((pos, e)),
                    _ => fixed |= 1 << pos,
                }
            }
            let kind = *kind;
            Self::forbid_patterns(sat, &vars, fixed, &|m| {
                (0..4).any(|rot| {
                    let (count, must) = kind.pattern_at_rotation(rot);
                    m.count_ones() as usize == count && m & must == must
                })
            });
        }
    }

    fn sat_parts(&self, cut: &[bool]) -> Parts {
        let n = self.grid.num_cells();
        let mut of = vec![usize::MAX; n];
        let mut cells = Vec::new();
        for s in 0..n {
            if !self.grid.cell_exists[s] || of[s] != usize::MAX {
                continue;
            }
            let p = cells.len();
            let mut list = vec![s];
            of[s] = p;
            let mut i = 0;
            while i < list.len() {
                let c = list[i];
                i += 1;
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if self.grid.cell_exists[o] && !cut[e] && of[o] == usize::MAX {
                        of[o] = p;
                        list.push(o);
                    }
                }
            }
            cells.push(list);
        }
        Parts { of, cells }
    }

    /// Uncut edges of a path from `from` to `to` inside their piece.
    fn sat_path(&self, cut: &[bool], from: CellId, to: CellId) -> Vec<EdgeId> {
        let n = self.grid.num_cells();
        let mut prev: Vec<Option<(CellId, EdgeId)>> = vec![None; n];
        let mut seen = vec![false; n];
        let mut queue = std::collections::VecDeque::from([from]);
        seen[from] = true;
        while let Some(c) = queue.pop_front() {
            if c == to {
                break;
            }
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if self.grid.cell_exists[o] && !cut[e] && !seen[o] {
                    seen[o] = true;
                    prev[o] = Some((c, e));
                    queue.push_back(o);
                }
            }
        }
        let mut path = Vec::new();
        let mut at = to;
        while let Some((p, e)) = prev[at] {
            path.push(e);
            at = p;
        }
        path
    }

    /// A Cut edge inside a piece: it is Uncut, or the path around it breaks.
    fn sat_consistency(&self, sat: &mut Sat, cut: &[bool], parts: &Parts) -> usize {
        let mut added = self.sat_anchor_consistency(sat, parts);
        for &e in &sat.real {
            let (a, b) = self.grid.edge_cells(e);
            if cut[e] && parts.of[a] == parts.of[b] {
                let mut clause = vec![sat.lit(e, false)];
                clause.extend(self.sat_path(cut, a, b).iter().map(|&p| sat.lit(p, true)));
                sat.solver.add_clause(clause);
                added += 1;
            }
        }
        added
    }

    /// Literals saying "this piece is not exactly `cells`": a spanning-tree
    /// edge is Cut or a boundary edge is Uncut.
    fn sat_not_piece(&self, sat: &Sat, cut: &[bool], cells: &[CellId], of: &[usize]) -> Vec<i32> {
        let p = of[cells[0]];
        let mut lits = Vec::new();
        let n = self.grid.num_cells();
        let mut seen = vec![false; n];
        let mut stack = vec![cells[0]];
        seen[cells[0]] = true;
        while let Some(c) = stack.pop() {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if sat.var[e] == 0 {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if of[o] != p {
                    lits.push(sat.lit(e, false));
                } else if !cut[e] && !seen[o] {
                    seen[o] = true;
                    lits.push(sat.lit(e, true));
                    stack.push(o);
                }
            }
        }
        lits.sort_unstable();
        lits.dedup();
        lits
    }

    /// Area bounds and clue conflicts of single pieces.
    fn sat_piece_rules(&self, sat: &mut Sat, cut: &[bool], parts: &Parts) -> usize {
        let mut added = 0;
        let solitude = self.puzzle.rules.solitude;
        let rose_all = self.rose_bits_all;
        for cells in &parts.cells {
            let size = cells.len();
            let mut area: Option<(CellId, usize)> = None;
            let mut clue_cell: Option<CellId> = None;
            let mut rose_at: [Option<CellId>; 8] = [None; 8];
            let mut conflict: Option<(CellId, CellId)> = None;
            for &c in cells {
                if self.has_any_clue[c] {
                    if solitude && conflict.is_none() {
                        if let Some(o) = clue_cell {
                            conflict = Some((o, c));
                        }
                    }
                    clue_cell.get_or_insert(c);
                }
                if let Some(v) = self.required_area(c) {
                    match area {
                        Some((o, w)) if w != v && conflict.is_none() => conflict = Some((o, c)),
                        None => area = Some((c, v)),
                        _ => {}
                    }
                }
                let s = self.cell_rose_sym[c];
                if s != u8::MAX {
                    match rose_at[s as usize] {
                        Some(o) if conflict.is_none() => conflict = Some((o, c)),
                        None => rose_at[s as usize] = Some(c),
                        _ => {}
                    }
                }
            }
            if let Some((a, b)) = conflict {
                let clause: Vec<i32> = self
                    .sat_path(cut, a, b)
                    .iter()
                    .map(|&e| sat.lit(e, true))
                    .collect();
                sat.solver.add_clause(clause);
                added += 1;
                continue;
            }
            let hi = area.map_or(self.eff_max_area, |(_, v)| v);
            let lo = area.map_or(self.eff_min_area, |(_, v)| v);
            let rose_missing = rose_all != 0 && {
                let mut have = 0u8;
                for (s, at) in rose_at.iter().enumerate() {
                    if at.is_some() {
                        have |= 1 << s;
                    }
                }
                have != rose_all
            };
            if size > hi {
                // A connected part of hi + 1 cells (around the clue) breaks.
                let start = area.map_or(cells[0], |(c, _)| c);
                let clause = self.sat_subtree_cut(sat, cut, start, hi + 1);
                sat.solver.add_clause(clause);
                added += 1;
            } else if size < lo || (solitude && clue_cell.is_none()) || rose_missing {
                // Too small or missing something: it must grow.
                let p = parts.of[cells[0]];
                let mut clause = Vec::new();
                for &c in cells {
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        let (a, b) = self.grid.edge_cells(e);
                        let o = if a == c { b } else { a };
                        if sat.var[e] != 0 && parts.of[o] != p {
                            clause.push(sat.lit(e, false));
                        }
                    }
                }
                sat.solver.add_clause(clause);
                added += 1;
            } else if !self.sat_piece_shape_ok(cells) {
                let clause = self.sat_not_piece(sat, cut, cells, &parts.of);
                sat.solver.add_clause(clause);
                added += 1;
            }
        }
        added
    }

    /// Rules on several pieces at once: size separation, mingle shape,
    /// mismatch, match, edge clues and watchtowers. A violation excludes the
    /// pieces involved, not the whole model: one of them is not exactly
    /// what it is now.
    fn sat_group_rules(&self, sat: &mut Sat, cut: &[bool], parts: &Parts) -> usize {
        let rules = &self.puzzle.rules;
        let pieces = self.sat_pieces(parts);
        let mut bad: Vec<Vec<usize>> = Vec::new();
        if rules.size_separation || rules.mingle_shape {
            let mut pairs = std::collections::HashSet::new();
            for &e in &sat.real {
                let (a, b) = self.grid.edge_cells(e);
                let (p, q) = (parts.of[a], parts.of[b]);
                if cut[e] && p != q && pairs.insert((p.min(q), p.max(q))) {
                    let (x, y) = (&pieces[p], &pieces[q]);
                    if (rules.size_separation && x.area == y.area)
                        || (rules.mingle_shape && x.canonical == y.canonical)
                    {
                        bad.push(vec![p, q]);
                    }
                }
            }
        }
        for clue in &self.puzzle.edge_clues {
            let (a, b) = self.grid.edge_cells(clue.edge);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            let (p, q) = (parts.of[a], parts.of[b]);
            if p == q {
                continue; // left to the consistency clauses
            }
            let (x, y) = (&pieces[p], &pieces[q]);
            let ok = match clue.kind {
                EdgeClueKind::Delta => x.canonical != y.canonical,
                EdgeClueKind::Gemini => x.canonical == y.canonical,
                EdgeClueKind::Inequality { smaller_first } => {
                    if smaller_first {
                        x.area < y.area
                    } else {
                        y.area < x.area
                    }
                }
                EdgeClueKind::Diff { value } => x.area.abs_diff(y.area) == value,
            };
            if !ok {
                bad.push(vec![p, q]);
            }
        }
        if rules.mismatch {
            let mut first = std::collections::HashMap::new();
            for (p, piece) in pieces.iter().enumerate() {
                if let Some(&q) = first.get(&piece.canonical) {
                    bad.push(vec![q, p]);
                } else {
                    first.insert(&piece.canonical, p);
                }
            }
        }
        if rules.match_all {
            for (p, piece) in pieces.iter().enumerate().skip(1) {
                if piece.canonical != pieces[0].canonical {
                    bad.push(vec![0, p]);
                }
            }
        }
        for clue in &self.puzzle.vertex_clues {
            let (vi, vj) = self.grid.vertex_pos(clue.vertex);
            let mut around: Vec<usize> = self
                .grid
                .vertex_cells(vi, vj)
                .into_iter()
                .flatten()
                .filter(|&c| self.grid.cell_exists[c])
                .map(|c| parts.of[c])
                .collect();
            around.sort_unstable();
            around.dedup();
            if around.len() != clue.value {
                bad.push(around);
            }
        }
        for group in &bad {
            let mut clause = Vec::new();
            for &p in group {
                clause.extend(self.sat_not_piece(sat, cut, &parts.cells[p], &parts.of));
            }
            clause.sort_unstable();
            clause.dedup();
            sat.solver.add_clause(clause);
        }
        bad.len()
    }

    /// Tree edges of a connected part of `k` cells grown from `start`.
    fn sat_subtree_cut(&self, sat: &Sat, cut: &[bool], start: CellId, k: usize) -> Vec<i32> {
        let n = self.grid.num_cells();
        let mut seen = vec![false; n];
        let mut queue = std::collections::VecDeque::from([start]);
        seen[start] = true;
        let mut count = 1;
        let mut lits = Vec::new();
        while let Some(c) = queue.pop_front() {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if count >= k {
                    return lits;
                }
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if self.grid.cell_exists[o] && !cut[e] && !seen[o] {
                    seen[o] = true;
                    count += 1;
                    lits.push(sat.lit(e, true));
                    queue.push_back(o);
                }
            }
        }
        lits
    }

    /// Rules a piece decides alone: shape bank, boxy, non-boxy, polyomino
    /// and compass clues.
    fn sat_piece_shape_ok(&self, cells: &[CellId]) -> bool {
        let pos: Vec<(i32, i32)> = cells
            .iter()
            .map(|&c| {
                let (r, col) = self.grid.cell_pos(c);
                (r as i32, col as i32)
            })
            .collect();
        let shape = polyomino::canonical(&polyomino::make_shape(&pos));
        let rules = &self.puzzle.rules;
        if rules.boxy || rules.non_boxy {
            let rect = polyomino::is_rectangular_shape(&shape);
            if rules.boxy != rect {
                return false;
            }
        }
        if !rules.shape_bank.is_empty()
            && !rules
                .shape_bank
                .iter()
                .any(|s| polyomino::canonical(s) == shape)
        {
            return false;
        }
        for &c in cells {
            for &i in &self.cell_clues_indexed[c] {
                match &self.puzzle.cell_clues[i] {
                    CellClue::Polyomino { shape: s, .. } => {
                        if polyomino::canonical(s) != shape {
                            return false;
                        }
                    }
                    CellClue::Compass { cell, compass } => {
                        let (cr, cc) = self.grid.cell_pos(*cell);
                        let (mut nn, mut ss, mut ee, mut ww) = (0, 0, 0, 0);
                        for &o in cells {
                            let (r, col) = self.grid.cell_pos(o);
                            nn += (r < cr) as usize;
                            ss += (r > cr) as usize;
                            ee += (col > cc) as usize;
                            ww += (col < cc) as usize;
                        }
                        if compass.n.is_some_and(|v| v != nn)
                            || compass.s.is_some_and(|v| v != ss)
                            || compass.e.is_some_and(|v| v != ee)
                            || compass.w.is_some_and(|v| v != ww)
                        {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
        }
        true
    }

    fn sat_pieces(&self, parts: &Parts) -> Vec<Piece> {
        parts
            .cells
            .iter()
            .map(|cells| {
                let pos: Vec<(i32, i32)> = cells
                    .iter()
                    .map(|&c| {
                        let (r, col) = self.grid.cell_pos(c);
                        (r as i32, col as i32)
                    })
                    .collect();
                let mut sorted = cells.clone();
                sorted.sort_unstable();
                Piece {
                    area: cells.len(),
                    canonical: polyomino::canonical(&polyomino::make_shape(&pos)),
                    cells: sorted,
                }
            })
            .collect()
    }
}
