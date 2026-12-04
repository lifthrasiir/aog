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
pub(super) struct StopFlag(pub(super) Option<std::sync::Arc<std::sync::atomic::AtomicBool>>);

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
    /// Watchtower diagonals: (variable "same piece", cell, cell).
    pub(super) diagonals: Vec<(i32, CellId, CellId)>,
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
        // Rounds ended by each kind of lazy clause: Cut inside a piece,
        // single piece, several pieces, whole model, anchor membership,
        // watchtower diagonal.
        let mut by_kind = [0usize; 6];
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
            let mut added = self.sat_anchor_consistency(&mut sat, &parts);
            let mut kind = 4;
            if added == 0 {
                added = self.sat_consistency(&mut sat, &cut, &parts);
                kind = 0;
            }
            if added == 0 {
                added = self.sat_diagonal_consistency(&mut sat, &cut, &parts);
                kind = 5;
            }
            if added == 0 {
                added = self.sat_piece_rules(&mut sat, &cut, &parts);
                kind = 1;
            }
            if added == 0 {
                added = self.sat_group_rules(&mut sat, &cut, &parts);
                kind = 2;
            }
            if added == 0 {
                kind = 3;
            }
            by_kind[kind] += 1;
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
                tracing::debug!(
                    rounds,
                    secs = started.elapsed().as_secs_f64(),
                    ?by_kind,
                    "sat rounds"
                );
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
            diagonals: Vec::new(),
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
        self.sat_clue_table_clauses(&mut sat);
        if !self.sat_plain {
            self.sat_anchor_clauses(&mut sat);
        }
        sat
    }

    /// Encode pre-computed exhaustive clue placement tables as edge clauses,
    /// plus direct mismatch and size-separation clauses among placements.
    fn sat_clue_table_clauses(&self, sat: &mut Sat) {
        if self.clue_tables.is_empty() {
            return;
        }
        let mut by_cells: std::collections::HashMap<&[CellId], i32> =
            std::collections::HashMap::new();
        let mut by_shape: std::collections::HashMap<&Shape, Vec<i32>> =
            std::collections::HashMap::new();
        let mut by_area_cell: std::collections::HashMap<usize, Vec<Vec<i32>>> =
            std::collections::HashMap::new();
        let n = self.grid.num_cells();
        let want_mismatch = self.puzzle.rules.mismatch;
        let want_size_sep = self.puzzle.rules.size_separation;

        for table in self.clue_tables.iter() {
            if table.placements.is_empty() {
                sat.solver.add_clause([]);
                return;
            }
            let mut pvars = Vec::with_capacity(table.placements.len());
            for ((placement, cells), canon) in table
                .placements
                .iter()
                .zip(&table.cell_sets)
                .zip(&table.canonicals)
            {
                let pv = if let Some(&existing) = by_cells.get(cells.as_slice()) {
                    existing
                } else {
                    let pv = sat.new_var();
                    by_cells.insert(cells.as_slice(), pv);
                    for &(e, cut) in placement {
                        if sat.var[e] != 0 {
                            sat.solver.add_clause([-pv, sat.lit(e, cut)]);
                        }
                    }
                    if want_mismatch {
                        by_shape.entry(canon).or_default().push(pv);
                    }
                    if want_size_sep {
                        let entry = by_area_cell
                            .entry(cells.len())
                            .or_insert_with(|| vec![Vec::new(); n]);
                        for &c in cells {
                            entry[c].push(pv);
                        }
                    }
                    pv
                };
                pvars.push(pv);
            }
            sat.solver.add_clause(pvars);
        }

        if want_mismatch {
            for pvars in by_shape.values() {
                if pvars.len() >= 2 {
                    sat.cardinality(pvars, 0, 1, false);
                }
            }
        }

        if want_size_sep {
            for cell_pvars in by_area_cell.values() {
                let mut has_area = vec![0i32; n];
                for c in 0..n {
                    if !cell_pvars[c].is_empty() {
                        let v = sat.new_var();
                        has_area[c] = v;
                        for &pv in &cell_pvars[c] {
                            sat.solver.add_clause([-pv, v]);
                        }
                    }
                }
                for &e in &sat.real {
                    let (a, b) = self.grid.edge_cells(e);
                    if has_area[a] != 0 && has_area[b] != 0 {
                        sat.solver
                            .add_clause([-has_area[a], -has_area[b], sat.lit(e, false)]);
                    }
                }
            }
        }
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
        // Watchtowers: the pieces at a vertex follow from its edges and
        // whether diagonal cells share a piece, a variable of its own kept
        // in step with the model lazily (`sat_diagonal_consistency`).
        for clue in &self.puzzle.vertex_clues {
            let (vi, vj) = self.grid.vertex_pos(clue.vertex);
            let corner = self.grid.vertex_cells(vi, vj);
            let cell = |i: usize| corner[i].filter(|&c| self.grid.cell_exists[c]);
            // Pairs among nw, ne, sw, se: four sides, then two diagonals.
            let mut lits: Vec<(usize, usize, i32)> = Vec::new();
            for (i, j) in [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)] {
                let (Some(a), Some(b)) = (cell(i), cell(j)) else {
                    continue;
                };
                // Literal "same piece".
                let lit = match self.grid.edge_between(a, b) {
                    Some(e) => sat.lit(e, false),
                    None => {
                        let v = sat.new_var();
                        sat.diagonals.push((v, a, b));
                        v
                    }
                };
                lits.push((i, j, lit));
            }
            let present: Vec<usize> = (0..4).filter(|&i| cell(i).is_some()).collect();
            for assign in 0u32..(1 << lits.len()) {
                let mut uf = [0usize, 1, 2, 3];
                fn find(uf: &mut [usize; 4], x: usize) -> usize {
                    let mut x = x;
                    while uf[x] != x {
                        x = uf[x];
                    }
                    x
                }
                for (k, &(i, j, _)) in lits.iter().enumerate() {
                    if assign >> k & 1 != 0 {
                        let (ri, rj) = (find(&mut uf, i), find(&mut uf, j));
                        uf[ri] = rj;
                    }
                }
                let consistent = lits.iter().enumerate().all(|(k, &(i, j, _))| {
                    assign >> k & 1 != 0 || find(&mut uf, i) != find(&mut uf, j)
                });
                let mut roots: Vec<usize> = present.iter().map(|&i| find(&mut uf, i)).collect();
                roots.sort_unstable();
                roots.dedup();
                if consistent && roots.len() == clue.value {
                    continue;
                }
                let clause: Vec<i32> = lits
                    .iter()
                    .enumerate()
                    .map(|(k, &(_, _, l))| if assign >> k & 1 != 0 { -l } else { l })
                    .collect();
                sat.solver.add_clause(clause);
            }
        }
    }

    /// Diagonal "same piece" variables against the model's pieces.
    fn sat_diagonal_consistency(&self, sat: &mut Sat, cut: &[bool], parts: &Parts) -> usize {
        let values: Vec<bool> = sat
            .diagonals
            .iter()
            .map(|&(v, _, _)| sat.solver.value(v) == Some(true))
            .collect();
        let mut added = 0;
        for (k, &(v, a, b)) in sat.diagonals.clone().iter().enumerate() {
            let same = parts.of[a] == parts.of[b];
            if values[k] && !same {
                // Not together unless the part of a or of b opens up.
                for p in [parts.of[a], parts.of[b]] {
                    let mut clause = vec![-v];
                    for &c in &parts.cells[p] {
                        for e in self.grid.cell_edges(c).into_iter().flatten() {
                            let (x, y) = self.grid.edge_cells(e);
                            let o = if x == c { y } else { x };
                            if sat.var[e] != 0 && parts.of[o] != p {
                                clause.push(sat.lit(e, false));
                            }
                        }
                    }
                    clause.sort_unstable();
                    clause.dedup();
                    sat.solver.add_clause(clause);
                    added += 1;
                }
            } else if !values[k] && same {
                // Together unless the path between them breaks.
                let mut clause = vec![v];
                clause.extend(self.sat_path(cut, a, b).iter().map(|&e| sat.lit(e, true)));
                sat.solver.add_clause(clause);
                added += 1;
            }
        }
        added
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
        let mut added = 0;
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
