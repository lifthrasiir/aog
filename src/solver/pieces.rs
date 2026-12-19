use super::Solver;
use crate::dlx::Dlx;
use crate::polyomino::{canonical, Rotation};
use crate::types::*;
use std::collections::HashSet;

impl Solver {
    fn is_placement_valid(&self, cells: &[CellId], shape_idx: usize, rose_symbols: &[u8]) -> bool {
        if !self.check_internal_edges(cells) {
            return false;
        }
        if !self.check_boundary_edges(cells) {
            return false;
        }
        if !self.check_solitude(cells) {
            return false;
        }
        if !self.check_rose_in_piece(cells, rose_symbols) {
            return false;
        }
        if !self.check_local_cell_clues(cells, shape_idx) {
            return false;
        }
        true
    }

    fn check_internal_edges(&self, cells: &[CellId]) -> bool {
        // Internal edges must not be Cut or Pre-cut
        let cell_set: HashSet<CellId> = cells.iter().copied().collect();
        for &cid in cells {
            for eid in self.grid.cell_edges(cid).into_iter().flatten() {
                let (c1, c2) = self.grid.edge_cells(eid);
                let other = if c1 == cid { c2 } else { c1 };
                if other > cid
                    && cell_set.contains(&other)
                    && (self.is_pre_cut[eid] || self.edges[eid] == EdgeState::Cut)
                {
                    return false;
                }
            }
        }
        true
    }

    fn check_boundary_edges(&self, cells: &[CellId]) -> bool {
        // Boundary edges must not be Uncut
        for &cid in cells {
            for eid in self.grid.cell_edges(cid).into_iter().flatten() {
                let (c1, c2) = self.grid.edge_cells(eid);
                let other = if c1 == cid { c2 } else { c1 };
                if (!self.grid.cell_exists[other] || cells.binary_search(&other).is_err())
                    && self.edges[eid] == EdgeState::Uncut
                {
                    return false;
                }
            }
        }
        true
    }

    fn check_solitude(&self, cells: &[CellId]) -> bool {
        // Solitude rule: exactly one cell with any clue
        if self.puzzle.rules.solitude {
            let mut clue_count = 0;
            for &cid in cells {
                if self.has_any_clue[cid] {
                    clue_count += 1;
                }
            }
            if clue_count != 1 {
                return false;
            }
        }
        true
    }

    fn check_rose_in_piece(&self, cells: &[CellId], rose_symbols: &[u8]) -> bool {
        // Rose window rule: exactly one of each symbol present in the puzzle
        for &sym in rose_symbols {
            let mut found = false;
            for &cid in cells {
                let has_sym = self.cell_clues_indexed[cid].iter().any(|&idx| {
                    if let CellClue::Rose { symbol, .. } = &self.puzzle.cell_clues[idx] {
                        *symbol == sym
                    } else {
                        false
                    }
                });
                if has_sym {
                    if found {
                        return false;
                    } // already found one
                    found = true;
                }
            }
            if !found {
                return false;
            }
        }
        true
    }

    fn check_local_cell_clues(&self, cells: &[CellId], shape_idx: usize) -> bool {
        for &cid in cells {
            for &idx in &self.cell_clues_indexed[cid] {
                match &self.puzzle.cell_clues[idx] {
                    CellClue::Area { value, .. } => {
                        if cells.len() != *value {
                            return false;
                        }
                    }
                    CellClue::Polyomino { shape, .. } => {
                        if self.shape_search.canonicals[shape_idx].cells != canonical(shape).cells {
                            return false;
                        }
                    }
                    CellClue::Palisade { kind, .. } => {
                        let mut num_cut = 0usize;
                        let mut cut_mask = 0u8;
                        // Bit k must follow News::into_array order (see pattern_at_rotation);
                        // edges outside the grid count as split.
                        for (k, eid) in self
                            .grid
                            .cell_edges(cid)
                            .into_array()
                            .into_iter()
                            .enumerate()
                        {
                            let is_cut = eid.is_none_or(|eid| {
                                let (c1, c2) = self.grid.edge_cells(eid);
                                let other = if c1 == cid { c2 } else { c1 };
                                !self.grid.cell_exists[other]
                                    || cells.binary_search(&other).is_err()
                            });
                            if is_cut {
                                num_cut += 1;
                                cut_mask |= 1 << k;
                            }
                        }
                        let valid = Rotation::all().iter().any(|rot| {
                            let (ec, em) = kind.pattern_at_rotation(rot.index());
                            num_cut == ec && (cut_mask & em) == em
                        });
                        if !valid {
                            return false;
                        }
                    }
                    CellClue::Compass { compass, .. } => {
                        let (cr, cc) = self.grid.cell_pos(cid);
                        let (cr, cc) = (cr as isize, cc as isize);
                        let (mut nc, mut sc, mut ec, mut wc) = (0, 0, 0, 0);
                        for &ocid in cells {
                            let (pr, pc) = self.grid.cell_pos(ocid);
                            let dr = pr as isize - cr;
                            let dc = pc as isize - cc;
                            if dr < 0 {
                                nc += 1;
                            }
                            if dr > 0 {
                                sc += 1;
                            }
                            if dc > 0 {
                                ec += 1;
                            }
                            if dc < 0 {
                                wc += 1;
                            }
                        }
                        if let Some(v) = compass.e {
                            if v != ec {
                                return false;
                            }
                        }
                        if let Some(v) = compass.w {
                            if v != wc {
                                return false;
                            }
                        }
                        if let Some(v) = compass.s {
                            if v != sc {
                                return false;
                            }
                        }
                        if let Some(v) = compass.n {
                            if v != nc {
                                return false;
                            }
                        }
                    }
                    CellClue::Rose { .. } | CellClue::Replica { .. } => {}
                    CellClue::Balance { .. }
                    | CellClue::Anchor { .. }
                    | CellClue::Calipers { .. }
                    | CellClue::AreaAffinity { .. }
                    | CellClue::PolyAffinity { .. }
                    | CellClue::Balloon { .. } => {}
                }
            }
        }

        self.piece_ll_ok(cells)
    }

    fn generate_placements(&self, cell_min: &[usize], cell_max: &[usize]) -> Vec<Piece> {
        let mut placements = Vec::new();

        let mut rose_symbols_set = HashSet::new();
        for clue in &self.puzzle.cell_clues {
            if let CellClue::Rose { symbol, .. } = clue {
                rose_symbols_set.insert(*symbol);
            }
        }
        let rose_symbols: Vec<u8> = rose_symbols_set.into_iter().collect();

        for (si, transforms) in self.shape_search.transforms.iter().enumerate() {
            for transform in transforms {
                let area = transform.len();
                for r in 0..self.grid.rows {
                    for c in 0..self.grid.cols {
                        let mut cells = Vec::with_capacity(area);
                        let mut valid = true;
                        for &(dr, dc) in transform {
                            let nr = r as isize + dr;
                            let nc = c as isize + dc;
                            if nr < 0
                                || nr >= self.grid.rows as isize
                                || nc < 0
                                || nc >= self.grid.cols as isize
                            {
                                valid = false;
                                break;
                            }
                            let cid = self.grid.cell_id(nr as usize, nc as usize);
                            if !self.grid.cell_exists[cid] {
                                valid = false;
                                break;
                            }
                            // Area bounds check from inequality constraints
                            if area < cell_min[cid] || area > cell_max[cid] {
                                valid = false;
                                break;
                            }
                            cells.push(cid);
                        }
                        if !valid {
                            continue;
                        }

                        cells.sort();

                        if self.is_placement_valid(&cells, si, &rose_symbols) {
                            placements.push(Piece {
                                cells,
                                area,
                                canonical: self.shape_search.canonicals[si].clone(),
                            });
                        }
                    }
                }
            }
        }

        let mut unique = Vec::new();
        let mut seen = HashSet::new();
        for p in placements {
            if seen.insert(p.cells.clone()) {
                unique.push(p);
            }
        }
        unique
    }

    pub(crate) fn backtrack_pieces(&mut self) {
        if self.halted() {
            return;
        }

        self.node_count += 1;
        self.report_progress();

        self.backtrack_normal_mode();
    }

    fn build_cell_to_col(&self) -> Vec<usize> {
        let mut cell_to_col = vec![usize::MAX; self.grid.num_cells()];
        let mut active_count = 0;
        for c in 0..self.grid.num_cells() {
            if self.grid.cell_exists[c] {
                cell_to_col[c] = active_count;
                active_count += 1;
            }
        }
        cell_to_col
    }

    fn backtrack_normal_mode(&mut self) {
        let num_cells = self.total_cells;
        let cell_to_col = self.build_cell_to_col();

        // Compute cell area bounds from inequality constraints (arc consistency)
        let n = self.grid.num_cells();
        let mut cell_min = vec![self.eff_min_area; n];
        let mut cell_max = vec![self.eff_max_area; n];

        let mut ineq_pairs: Vec<(CellId, CellId)> = Vec::new();
        for cl in &self.puzzle.edge_clues {
            if let EdgeClueKind::Inequality { smaller_first } = cl.kind {
                let (c1, c2) = self.grid.edge_cells(cl.edge);
                if self.grid.cell_exists[c1] && self.grid.cell_exists[c2] {
                    if smaller_first {
                        ineq_pairs.push((c1, c2)); // area(c1) < area(c2)
                    } else {
                        ineq_pairs.push((c2, c1)); // area(c2) < area(c1)
                    }
                }
            }
        }

        if !ineq_pairs.is_empty() {
            let mut changed = true;
            while changed {
                changed = false;
                for &(small, large) in &ineq_pairs {
                    let new_max_small = cell_max[large].saturating_sub(1);
                    if cell_max[small] > new_max_small {
                        cell_max[small] = new_max_small;
                        changed = true;
                    }
                    let new_min_large = cell_min[small].saturating_add(1);
                    if cell_min[large] < new_min_large {
                        cell_min[large] = new_min_large;
                        changed = true;
                    }
                }
            }
            tracing::info!(
                constraints = ineq_pairs.len(),
                narrowed_cells = (0..n)
                    .filter(|&c| self.grid.cell_exists[c]
                        && (cell_min[c] != self.eff_min_area || cell_max[c] != self.eff_max_area))
                    .count(),
                "inequality bounds computed"
            );
        }

        let placements = self.generate_placements(&cell_min, &cell_max);
        // Mismatch: one secondary column per shape, so DLX never places a
        // shape twice instead of leaving that to the final validation.
        let mut shape_col: std::collections::HashMap<&Shape, usize> =
            std::collections::HashMap::new();
        if self.puzzle.rules.mismatch {
            for p in &placements {
                let next = num_cells + shape_col.len();
                shape_col.entry(&p.canonical).or_insert(next);
            }
        }
        let mut dlx = Dlx::with_secondary(num_cells, shape_col.len());
        dlx.set_stop(self.stop.clone());
        for (i, p) in placements.iter().enumerate() {
            let mut cols: Vec<usize> = p.cells.iter().map(|&c| cell_to_col[c]).collect();
            cols.sort();
            if let Some(&sc) = shape_col.get(&p.canonical) {
                cols.push(sc);
            }
            dlx.add_row(i, &cols);
        }

        // Check if incremental checking is beneficial
        let has_edge_constraints = self.puzzle.edge_clues.iter().any(|cl| {
            matches!(
                cl.kind,
                EdgeClueKind::Inequality { .. }
                    | EdgeClueKind::Delta
                    | EdgeClueKind::Gemini
                    | EdgeClueKind::Diff { .. }
            )
        }) || self.puzzle.rules.size_separation
            || self.puzzle.rules.mingle_shape
            || self.puzzle.rules.bricky
            || self.puzzle.rules.loopy
            || !self.puzzle.vertex_clues.is_empty();

        // Pre-compute watchtower vertex data for row_check
        let watchtower_verts: Vec<(Vec<CellId>, usize)> = self
            .puzzle
            .vertex_clues
            .iter()
            .filter_map(|clue| {
                let (vi, vj) = self.grid.vertex_pos(clue.vertex);
                let cell_opts = self.grid.vertex_cells(vi, vj);
                let cells: Vec<CellId> = cell_opts
                    .into_iter()
                    .flatten()
                    .filter(|&cid| self.grid.cell_exists[cid])
                    .collect();
                if cells.len() >= 2 && clue.value <= cells.len() {
                    Some((cells, clue.value))
                } else {
                    None
                }
            })
            .collect();

        let mut cell_to_piece = vec![usize::MAX; self.grid.num_cells()];

        if has_edge_constraints || !watchtower_verts.is_empty() {
            if placements.len() <= 5000 && !self.puzzle.edge_clues.is_empty() {
                tracing::info!(
                    placements = placements.len(),
                    "piece-based exact cover via SAT"
                );
                self.solve_pieces_sat(&placements);
            } else {
                tracing::info!(
                    placements = placements.len(),
                    "piece-based search with incremental edge-clue check"
                );
                self.backtrack_normal_with_check(
                    dlx,
                    placements,
                    watchtower_verts,
                    &mut cell_to_piece,
                );
            }
        } else {
            let mut solution = Vec::new();
            dlx.search(&mut solution, &mut |sol_rows| {
                let snap = self.snapshot();
                let pieces: Vec<Piece> = sol_rows
                    .iter()
                    .enumerate()
                    .map(|(pi, &idx)| {
                        let p = placements[idx].clone();
                        for &cid in &p.cells {
                            cell_to_piece[cid] = pi;
                        }
                        p
                    })
                    .collect();
                self.set_edges_from_pieces(&pieces, &cell_to_piece);
                if self.validate(&pieces) {
                    self.save_solution(pieces);
                }
                self.restore(snap);
                !self.halted()
            });
        }
    }

    fn backtrack_normal_with_check(
        &mut self,
        mut dlx: Dlx,
        placements: Vec<Piece>,
        watchtower_verts: Vec<(Vec<CellId>, usize)>,
        cell_to_piece: &mut [usize],
    ) {
        // Pre-compute edge constraint pairs: (cell1, cell2, kind)
        let edge_constraints: Vec<(CellId, CellId, EdgeClueKind)> = self
            .puzzle
            .edge_clues
            .iter()
            .filter_map(|cl| {
                let (c1, c2) = self.grid.edge_cells(cl.edge);
                if self.grid.cell_exists[c1] && self.grid.cell_exists[c2] {
                    Some((c1, c2, cl.kind))
                } else {
                    None
                }
            })
            .collect();

        // Pre-compute all adjacent cell pairs for size_separation/mingle_shape checks
        let adjacent_pairs: Vec<(CellId, CellId)> = (0..self.grid.num_edges())
            .filter_map(|e| {
                let (c1, c2) = self.grid.edge_cells(e);
                if self.grid.cell_exists[c1] && self.grid.cell_exists[c2] {
                    Some((c1, c2))
                } else {
                    None
                }
            })
            .collect();

        let check_size_sep = self.puzzle.rules.size_separation;
        let check_mingle = self.puzzle.rules.mingle_shape;

        // Bricky/loopy: the four cells around each vertex ([NW, NE, SW, SE],
        // None for missing or outside), checked once all are placed.
        let bricky = self.puzzle.rules.bricky;
        let loopy = self.puzzle.rules.loopy;
        let rows = self.grid.rows;
        let cols = self.grid.cols;
        let vertex_cells: Vec<[Option<CellId>; 4]> = if bricky || loopy {
            (0..=rows)
                .flat_map(|i| (0..=cols).map(move |j| (i, j)))
                .map(|(i, j)| {
                    self.grid
                        .vertex_cells(i, j)
                        .map(|c| c.filter(|&c| self.grid.cell_exists[c]))
                })
                .collect()
        } else {
            Vec::new()
        };

        let mut row_check_buf = vec![usize::MAX; self.grid.num_cells()];
        let mut row_check = |solution: &[usize]| -> bool {
            // Rebuild cell→piece mapping from solution
            row_check_buf.fill(usize::MAX);
            for (pi, &row_id) in solution.iter().enumerate() {
                for &c in &placements[row_id].cells {
                    row_check_buf[c] = pi;
                }
            }
            // Check each edge constraint where both cells are assigned
            for &(c1, c2, kind) in &edge_constraints {
                let p1 = row_check_buf[c1];
                let p2 = row_check_buf[c2];
                if p1 == usize::MAX || p2 == usize::MAX {
                    continue;
                }
                let a1 = placements[solution[p1]].area;
                let a2 = placements[solution[p2]].area;
                let s1 = &placements[solution[p1]].canonical;
                let s2 = &placements[solution[p2]].canonical;
                match kind {
                    EdgeClueKind::Inequality { smaller_first } => {
                        if smaller_first && a1 >= a2 {
                            return false;
                        }
                        if !smaller_first && a2 >= a1 {
                            return false;
                        }
                    }
                    EdgeClueKind::Delta => {
                        if s1 == s2 {
                            return false;
                        }
                    }
                    EdgeClueKind::Gemini => {
                        if s1 != s2 {
                            return false;
                        }
                    }
                    EdgeClueKind::Diff { value } => {
                        if a1.abs_diff(a2) != value {
                            return false;
                        }
                    }
                }
            }

            // Size separation: adjacent pieces must have different areas
            if check_size_sep {
                for &(c1, c2) in &adjacent_pairs {
                    let p1 = row_check_buf[c1];
                    let p2 = row_check_buf[c2];
                    if p1 == usize::MAX || p2 == usize::MAX || p1 == p2 {
                        continue;
                    }
                    if placements[solution[p1]].area == placements[solution[p2]].area {
                        return false;
                    }
                }
            }

            // Mingle shape: adjacent pieces must have different shapes
            if check_mingle {
                for &(c1, c2) in &adjacent_pairs {
                    let p1 = row_check_buf[c1];
                    let p2 = row_check_buf[c2];
                    if p1 == usize::MAX || p2 == usize::MAX || p1 == p2 {
                        continue;
                    }
                    if placements[solution[p1]].canonical == placements[solution[p2]].canonical {
                        return false;
                    }
                }
            }

            // Bricky/loopy at the corners of the piece just placed.
            if bricky || loopy {
                let last = &placements[*solution.last().unwrap()];
                for &c in &last.cells {
                    let (r, col) = (c / cols, c % cols);
                    for (i, j) in [(r, col), (r, col + 1), (r + 1, col), (r + 1, col + 1)] {
                        let vc = &vertex_cells[i * (cols + 1) + j];
                        let piece = |x: Option<CellId>| x.map(|c| row_check_buf[c]);
                        if vc.iter().any(|&x| piece(x) == Some(usize::MAX)) {
                            continue; // not all placed yet
                        }
                        let [nw, ne, sw, se] = vc.map(piece);
                        let split = [(nw, ne), (sw, se), (nw, sw), (ne, se)]
                            .iter()
                            .filter(|(a, b)| a != b)
                            .count();
                        if (bricky && split == 4) || (loopy && split == 3) {
                            return false;
                        }
                    }
                }
            }

            // Watchtower: distinct pieces at vertex must match target
            for (cells, value) in &watchtower_verts {
                let mut pieces: Vec<usize> = Vec::new();
                let mut all_assigned = true;
                for &c in cells {
                    let p = row_check_buf[c];
                    if p == usize::MAX {
                        all_assigned = false;
                    } else if !pieces.contains(&p) {
                        pieces.push(p);
                    }
                }
                let distinct = pieces.len();
                if distinct > *value {
                    return false;
                }
                if all_assigned && distinct != *value {
                    return false;
                }
            }

            true
        };

        let mut solution = Vec::new();
        dlx.search_with_check(&mut solution, &mut row_check, &mut |sol_rows| {
            let snap = self.snapshot();
            let pieces: Vec<Piece> = sol_rows
                .iter()
                .enumerate()
                .map(|(pi, &idx)| {
                    let p = placements[idx].clone();
                    for &cid in &p.cells {
                        cell_to_piece[cid] = pi;
                    }
                    p
                })
                .collect();
            self.set_edges_from_pieces(&pieces, cell_to_piece);
            if self.validate(&pieces) {
                self.save_solution(pieces);
            }
            self.restore(snap);
            !self.halted()
        });
    }

    /// Solve a shape-bank exact cover with edge clues / global rules directly in CaDiCaL.
    fn solve_pieces_sat(&mut self, placements: &[Piece]) {
        use std::collections::HashMap;

        let np = placements.len();
        if np == 0 {
            return;
        }
        let n = self.grid.num_cells();
        let ne = self.grid.num_edges();
        let mut solver = cadical::Solver::<super::sat::StopFlag>::new();
        solver.set_callbacks(Some(super::sat::StopFlag(self.stop.clone())));
        let mut top = np as i32; // placement i has var (i + 1)
        let pvar = |i: usize| (i + 1) as i32;

        // Sequential-counter at-most-one helper (3k clauses, O(k) vars).
        let add_amo =
            |solver: &mut cadical::Solver<super::sat::StopFlag>, top: &mut i32, lits: &[i32]| {
                if lits.len() <= 1 {
                    return;
                }
                if lits.len() <= 4 {
                    for i in 0..lits.len() {
                        for j in (i + 1)..lits.len() {
                            solver.add_clause([-lits[i], -lits[j]]);
                        }
                    }
                    return;
                }
                let k = lits.len();
                let mut s = Vec::with_capacity(k - 1);
                for _ in 0..(k - 1) {
                    *top += 1;
                    s.push(*top);
                }
                solver.add_clause([-lits[0], s[0]]);
                for i in 1..(k - 1) {
                    solver.add_clause([-lits[i], s[i]]);
                    solver.add_clause([-s[i - 1], s[i]]);
                    solver.add_clause([-lits[i], -s[i - 1]]);
                }
                solver.add_clause([-lits[k - 1], -s[k - 2]]);
            };

        // Map each existing cell to placements covering it.
        let mut cell_covers: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, p) in placements.iter().enumerate() {
            for &c in &p.cells {
                cell_covers[c].push(i);
            }
        }
        for c in 0..n {
            if !self.grid.cell_exists[c] {
                continue;
            }
            let lits: Vec<i32> = cell_covers[c].iter().map(|&i| pvar(i)).collect();
            if lits.is_empty() {
                return;
            }
            solver.add_clause(lits.clone());
            add_amo(&mut solver, &mut top, &lits);
        }

        // Mismatch: at most one placement per canonical shape.
        let mut shape_id_map: HashMap<&Shape, usize> = HashMap::new();
        let mut p_shape: Vec<usize> = Vec::with_capacity(np);
        for p in placements {
            let next = shape_id_map.len();
            let sid = *shape_id_map.entry(&p.canonical).or_insert(next);
            p_shape.push(sid);
        }
        if self.puzzle.rules.mismatch {
            let mut by_shape: Vec<Vec<i32>> = vec![Vec::new(); shape_id_map.len()];
            for (i, &sid) in p_shape.iter().enumerate() {
                by_shape[sid].push(pvar(i));
            }
            for lits in &by_shape {
                add_amo(&mut solver, &mut top, lits);
            }
        }

        // Helper: create/cache cell-area indicator vars for cells that need them.
        let mut cell_area_vars: HashMap<CellId, HashMap<usize, i32>> = HashMap::new();
        let get_cell_areas = |c: CellId,
                              solver: &mut cadical::Solver<super::sat::StopFlag>,
                              top: &mut i32,
                              cache: &mut HashMap<CellId, HashMap<usize, i32>>|
         -> HashMap<usize, i32> {
            if let Some(m) = cache.get(&c) {
                return m.clone();
            }
            let mut groups: HashMap<usize, Vec<i32>> = HashMap::new();
            for &i in &cell_covers[c] {
                groups.entry(placements[i].area).or_default().push(pvar(i));
            }
            let mut res = HashMap::new();
            for (area, lits) in groups {
                let v = if lits.len() == 1 {
                    lits[0]
                } else {
                    *top += 1;
                    let v = *top;
                    let mut fwd = vec![-v];
                    for &l in &lits {
                        solver.add_clause([-l, v]);
                        fwd.push(l);
                    }
                    solver.add_clause(fwd);
                    v
                };
                res.insert(area, v);
            }
            cache.insert(c, res.clone());
            res
        };

        // Helper: create/cache cell-shape indicator vars for cells that need them.
        let mut cell_shape_vars: HashMap<CellId, HashMap<usize, i32>> = HashMap::new();
        let get_cell_shapes = |c: CellId,
                               solver: &mut cadical::Solver<super::sat::StopFlag>,
                               top: &mut i32,
                               cache: &mut HashMap<CellId, HashMap<usize, i32>>|
         -> HashMap<usize, i32> {
            if let Some(m) = cache.get(&c) {
                return m.clone();
            }
            let mut groups: HashMap<usize, Vec<i32>> = HashMap::new();
            for &i in &cell_covers[c] {
                groups.entry(p_shape[i]).or_default().push(pvar(i));
            }
            let mut res = HashMap::new();
            for (sid, lits) in groups {
                let v = if lits.len() == 1 {
                    lits[0]
                } else {
                    *top += 1;
                    let v = *top;
                    let mut fwd = vec![-v];
                    for &l in &lits {
                        solver.add_clause([-l, v]);
                        fwd.push(l);
                    }
                    solver.add_clause(fwd);
                    v
                };
                res.insert(sid, v);
            }
            cache.insert(c, res.clone());
            res
        };

        // Edge clues.
        for cl in &self.puzzle.edge_clues {
            let (a, b) = self.grid.edge_cells(cl.edge);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            match cl.kind {
                EdgeClueKind::Diff { value } => {
                    let ma = get_cell_areas(a, &mut solver, &mut top, &mut cell_area_vars);
                    let mb = get_cell_areas(b, &mut solver, &mut top, &mut cell_area_vars);
                    for (&aa, &va) in &ma {
                        for (&ab, &vb) in &mb {
                            if aa.abs_diff(ab) != value {
                                solver.add_clause([-va, -vb]);
                            }
                        }
                    }
                }
                EdgeClueKind::Inequality { smaller_first } => {
                    let ma = get_cell_areas(a, &mut solver, &mut top, &mut cell_area_vars);
                    let mb = get_cell_areas(b, &mut solver, &mut top, &mut cell_area_vars);
                    for (&aa, &va) in &ma {
                        for (&ab, &vb) in &mb {
                            let ok = if smaller_first { aa < ab } else { ab < aa };
                            if !ok {
                                solver.add_clause([-va, -vb]);
                            }
                        }
                    }
                }
                EdgeClueKind::Delta => {
                    let ma = get_cell_shapes(a, &mut solver, &mut top, &mut cell_shape_vars);
                    let mb = get_cell_shapes(b, &mut solver, &mut top, &mut cell_shape_vars);
                    for (&sa, &va) in &ma {
                        if let Some(&vb) = mb.get(&sa) {
                            solver.add_clause([-va, -vb]);
                        }
                    }
                }
                EdgeClueKind::Gemini => {
                    let ma = get_cell_shapes(a, &mut solver, &mut top, &mut cell_shape_vars);
                    let mb = get_cell_shapes(b, &mut solver, &mut top, &mut cell_shape_vars);
                    for (&sa, &va) in &ma {
                        if let Some(&vb) = mb.get(&sa) {
                            solver.add_clause([-va, vb]);
                        } else {
                            solver.add_clause([-va]);
                        }
                    }
                    for (&sb, &vb) in &mb {
                        if let Some(&va) = ma.get(&sb) {
                            solver.add_clause([-vb, va]);
                        } else {
                            solver.add_clause([-vb]);
                        }
                    }
                }
            }
        }

        // Edge cut variables (needed for size_separation, mingle_shape, bricky, loopy).
        let need_cut = self.puzzle.rules.size_separation
            || self.puzzle.rules.mingle_shape
            || self.puzzle.rules.bricky
            || self.puzzle.rules.loopy;
        let mut edge_cut = vec![0i32; ne];
        if need_cut {
            for e in 0..ne {
                let (a, b) = self.grid.edge_cells(e);
                if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                    continue;
                }
                top += 1;
                let cv = top;
                edge_cut[e] = cv;
                // Uncut iff some placement covers both a and b.
                let mut both = Vec::new();
                for &i in &cell_covers[a] {
                    if placements[i].cells.binary_search(&b).is_ok() {
                        both.push(pvar(i));
                        solver.add_clause([-pvar(i), -cv]);
                    }
                }
                let mut c = vec![cv];
                c.extend_from_slice(&both);
                solver.add_clause(c);
            }
        }

        if self.puzzle.rules.size_separation {
            for e in 0..ne {
                if edge_cut[e] == 0 {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let ma = get_cell_areas(a, &mut solver, &mut top, &mut cell_area_vars);
                let mb = get_cell_areas(b, &mut solver, &mut top, &mut cell_area_vars);
                for (&aa, &va) in &ma {
                    if let Some(&vb) = mb.get(&aa) {
                        solver.add_clause([-va, -vb, -edge_cut[e]]);
                    }
                }
            }
        }

        if self.puzzle.rules.mingle_shape {
            for e in 0..ne {
                if edge_cut[e] == 0 {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let ma = get_cell_shapes(a, &mut solver, &mut top, &mut cell_shape_vars);
                let mb = get_cell_shapes(b, &mut solver, &mut top, &mut cell_shape_vars);
                for (&sa, &va) in &ma {
                    if let Some(&vb) = mb.get(&sa) {
                        solver.add_clause([-va, -vb, -edge_cut[e]]);
                    }
                }
            }
        }

        if self.puzzle.rules.bricky || self.puzzle.rules.loopy {
            let (bricky, loopy) = (self.puzzle.rules.bricky, self.puzzle.rules.loopy);
            let exists = |c: Option<CellId>| c.is_some_and(|c| self.grid.cell_exists[c]);
            for i in 0..=self.grid.rows {
                for j in 0..=self.grid.cols {
                    let [nw, ne_, sw, se] = self.grid.vertex_cells(i, j);
                    let mut fixed = 0u8;
                    let mut vars: Vec<(usize, i32)> = Vec::new();
                    for (pos, (a, b)) in [(nw, ne_), (sw, se), (nw, sw), (ne_, se)]
                        .into_iter()
                        .enumerate()
                    {
                        match (exists(a), exists(b)) {
                            (true, true) => {
                                let e = self.grid.edge_between(a.unwrap(), b.unwrap()).unwrap();
                                vars.push((pos, edge_cut[e]));
                            }
                            (false, false) => {}
                            _ => fixed |= 1 << pos,
                        }
                    }
                    for assign in 0u32..(1 << vars.len()) {
                        let mut mask = fixed;
                        for (k, &(pos, _)) in vars.iter().enumerate() {
                            if assign >> k & 1 != 0 {
                                mask |= 1 << pos;
                            }
                        }
                        let cnt = mask.count_ones();
                        let ok = !(bricky && cnt == 4 || loopy && cnt == 3);
                        if !ok {
                            let clause: Vec<i32> = vars
                                .iter()
                                .enumerate()
                                .map(|(k, &(_, cv))| if assign >> k & 1 != 0 { -cv } else { cv })
                                .collect();
                            solver.add_clause(clause);
                        }
                    }
                }
            }
        }

        let mut cell_to_piece = vec![usize::MAX; n];
        loop {
            if self.halted() {
                return;
            }
            match solver.solve() {
                Some(true) => {}
                Some(false) | None => return,
            }
            let chosen: Vec<usize> = (0..np)
                .filter(|&i| solver.value(pvar(i)) == Some(true))
                .collect();
            let snap = self.snapshot();
            cell_to_piece.fill(usize::MAX);
            let pieces: Vec<Piece> = chosen
                .iter()
                .enumerate()
                .map(|(pi, &idx)| {
                    let p = placements[idx].clone();
                    for &cid in &p.cells {
                        cell_to_piece[cid] = pi;
                    }
                    p
                })
                .collect();
            self.set_edges_from_pieces(&pieces, &cell_to_piece);
            if self.validate(&pieces) {
                self.save_solution(pieces);
            }
            self.restore(snap);
            if self.halted() {
                return;
            }
            // Exclude this exact set of chosen placements.
            let block: Vec<i32> = chosen.iter().map(|&i| -pvar(i)).collect();
            solver.add_clause(block);
        }
    }
}
