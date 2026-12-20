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
    /// Bipartite size-separation 2-coloring (`hi_size[c]` = cell belongs to an
    /// `eff_max_area`-piece when `size_separation && eff_max_area == eff_min_area + 1`).
    pub(super) bipartite_hi: Vec<i32>,
    /// Membership of LL clue pieces, see `sat_ll`.
    pub(super) ll_members: Vec<super::sat_ll::Membership>,
    /// Exclusive anchor labels are connected eagerly (`sat_layered_reach`),
    /// so every piece is: a set equal to a label's needs no tree of its own.
    pub(super) labels_connected: bool,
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
        let (lo, hi) = (self.eff_min_area, self.eff_max_area);
        let mut found = Vec::new();
        let mut finished = true;
        for area in self.sat_match_areas() {
            if let Some(a) = area {
                tracing::info!(area = a, "sat match: trying area");
                (self.eff_min_area, self.eff_max_area) = (a, a);
            }
            let run = self.sat_run(2 - found.len());
            (self.eff_min_area, self.eff_max_area) = (lo, hi);
            match run {
                Some(f) => found.extend(f),
                None => {
                    finished = false;
                    break;
                }
            }
            if found.len() >= 2 {
                break;
            }
        }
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

    /// Under match without a fixed area, every piece area dividing the
    /// region is solved on its own, so that the congruence encoding of
    /// `sat_match_clauses` applies to each; otherwise a single unrestricted
    /// run (`None`).
    fn sat_match_areas(&self) -> Vec<Option<usize>> {
        let (lo, hi) = (self.eff_min_area, self.eff_max_area.min(self.total_cells));
        if self.sat_plain || !self.puzzle.rules.match_all || lo == hi || self.total_cells == 0 {
            return vec![None];
        }
        // Under meticulous every piece has as many etched cells, so their
        // number divides that of the etched cells too.
        let etched = (0..self.grid.num_cells())
            .filter(|&c| self.grid.cell_exists[c] && self.puzzle.is_etched(c))
            .count();
        (lo.max(1)..=hi)
            .rev()
            .filter(|&a| self.total_cells.is_multiple_of(a))
            .filter(|&a| {
                !self.puzzle.rules.meticulous || etched.is_multiple_of(self.total_cells / a)
            })
            .map(Some)
            .collect()
    }

    /// One SAT search for up to `need` solutions: `None` when stopped
    /// before it could finish.
    fn sat_run(&mut self, need: usize) -> Option<Vec<(Vec<Piece>, Vec<usize>)>> {
        let mut sat = self.build_sat();
        sat.solver.set_callbacks(Some(StopFlag(self.stop.clone())));
        // Debugging aid: with --solution-kill, AOG_SAT_FIX pins the known
        // solution, so "No solution" means some clause is unsound. A value
        // pins part of it, to find what makes a puzzle hard: "r,c;r,c" the
        // pieces holding those cells, "rows:a-b" the edges within rows a..=b.
        if !self.debug_known_solution.is_empty() && std::env::var_os("AOG_SAT_FIX").is_some() {
            let spec = std::env::var("AOG_SAT_FIX").unwrap_or_default();
            let n = self.grid.num_cells();
            let mut keep = vec![spec.len() <= 1; n];
            // Rows pin the edges inside them, pieces their boundaries too.
            let rows = spec.starts_with("rows:");
            if spec.len() > 1 {
                let mut uf = crate::uf::ParityUF::new(n);
                for &e in &sat.real {
                    if self.debug_known_solution[e] == EdgeState::Uncut {
                        let (a, b) = self.grid.edge_cells(e);
                        let _ = uf.union(a, b, 0);
                    }
                }
                if let Some(r) = spec.strip_prefix("rows:") {
                    let v: Vec<usize> = r.split('-').map(|x| x.parse().unwrap()).collect();
                    for (c, k) in keep.iter_mut().enumerate() {
                        let (row, _) = self.grid.cell_pos(c);
                        *k = row >= v[0] && row <= v[1];
                    }
                }
                for p in spec.split(';').filter(|p| !p.starts_with("rows:")) {
                    let v: Vec<usize> = p.split(',').map(|x| x.trim().parse().unwrap()).collect();
                    let root = uf.find(self.grid.cell_id(v[0], v[1])).0;
                    for (c, k) in keep.iter_mut().enumerate() {
                        if uf.find(c).0 == root {
                            *k = true;
                        }
                    }
                }
            }
            for &e in &sat.real.clone() {
                let st = self.debug_known_solution[e];
                let (a, b) = self.grid.edge_cells(e);
                if st != EdgeState::Unknown && (keep[a] && keep[b] || !rows && (keep[a] || keep[b]))
                {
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
            // Each check reads the model, which a clause added before it
            // would invalidate: go on only while nothing was added.
            let mut added = self.sat_anchor_consistency(&mut sat, &parts);
            if added == 0 {
                added = self.sat_ll_consistency(&mut sat, &cut);
            }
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
                    if found.len() >= need {
                        break;
                    }
                }
                // Exclude this model (a solution, or a violation not
                // localised above).
                let clause: Vec<i32> = sat.real.iter().map(|&e| sat.lit(e, !cut[e])).collect();
                sat.solver.add_clause(clause);
            }
            if rounds == 1 || rounds == 10 || rounds == 100 || rounds.is_multiple_of(1000) {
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
        finished.then_some(found)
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
            bipartite_hi: Vec::new(),
            ll_members: Vec::new(),
            labels_connected: false,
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
        self.sat_loopy_clauses(&mut sat);
        self.sat_bipartite_size_clauses(&mut sat);
        self.sat_small_piece_clauses(&mut sat);
        self.sat_palisade_clauses(&mut sat);
        self.sat_clue_table_clauses(&mut sat);
        self.sat_ll_clauses(&mut sat);
        self.sat_ll_boxy_windows(&mut sat);
        self.sat_ll_submatch_sizes(&mut sat);
        // Anchor membership reasons over edges only.
        if !self.sat_plain && self.bridges.is_empty() {
            self.sat_anchor_clauses(&mut sat);
        }
        if !self.sat_plain {
            self.sat_match_clauses(&mut sat);
            self.sat_placement_clauses(&mut sat);
        }
        // Heavy, and slower than lazy clauses on easy puzzles: racing twins
        // run with and without it.
        if self.sat_count_sections {
            self.sat_section_count_clauses(&mut sat);
        }
        self.sat_gemini_clauses(&mut sat);
        sat
    }

    /// Forbid tiny sealed pieces statically when `eff_min_area >= 2`, `>= 3`, or `non_boxy`.
    fn sat_small_piece_clauses(&self, sat: &mut Sat) {
        let min_a = self.eff_min_area;
        let non_boxy = self.puzzle.rules.non_boxy;
        if min_a < 2 && !non_boxy {
            return;
        }
        let n = self.grid.num_cells();
        // No isolated 1-cell pieces when min_area >= 2.
        if min_a >= 2 {
            for c in 0..n {
                if !self.grid.cell_exists[c] || !self.bridge_adj[c].is_empty() {
                    continue;
                }
                let clause: Vec<i32> = self
                    .grid
                    .cell_edges(c)
                    .into_iter()
                    .flatten()
                    .filter(|&e| sat.var[e] != 0)
                    .map(|e| sat.lit(e, false))
                    .collect();
                sat.solver.add_clause(clause);
            }
        }
        // Helper: forbid a small connected cell set from being a sealed piece.
        let forbid_sealed = |sat: &mut Sat, group: &[CellId]| {
            if group.iter().any(|&c| !self.bridge_adj[c].is_empty()) {
                return;
            }
            let mut clause = Vec::new();
            for &c in group {
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if sat.var[e] == 0 {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if group.contains(&o) {
                        if c < o {
                            clause.push(sat.lit(e, true));
                        }
                    } else {
                        clause.push(sat.lit(e, false));
                    }
                }
            }
            sat.solver.add_clause(clause);
        };
        // No sealed 2-cell pieces when min_area >= 3.
        if min_a >= 3 {
            for &e in &sat.real.clone() {
                if self.edges[e] == EdgeState::Cut {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                forbid_sealed(sat, &[a, b]);
            }
        }
        // Under non-boxy, forbid sealed 1x3, 3x1, and 2x2 rectangles.
        if non_boxy {
            let rows = self.grid.rows;
            let cols = self.grid.cols;
            for r in 0..rows {
                for c in 0..cols {
                    let c0 = self.grid.cell_id(r, c);
                    if !self.grid.cell_exists[c0] {
                        continue;
                    }
                    if c + 2 < cols {
                        let c1 = self.grid.cell_id(r, c + 1);
                        let c2 = self.grid.cell_id(r, c + 2);
                        if self.grid.cell_exists[c1] && self.grid.cell_exists[c2] {
                            forbid_sealed(sat, &[c0, c1, c2]);
                        }
                    }
                    if r + 2 < rows {
                        let c1 = self.grid.cell_id(r + 1, c);
                        let c2 = self.grid.cell_id(r + 2, c);
                        if self.grid.cell_exists[c1] && self.grid.cell_exists[c2] {
                            forbid_sealed(sat, &[c0, c1, c2]);
                        }
                    }
                    if r + 1 < rows && c + 1 < cols {
                        let c1 = self.grid.cell_id(r, c + 1);
                        let c2 = self.grid.cell_id(r + 1, c);
                        let c3 = self.grid.cell_id(r + 1, c + 1);
                        if self.grid.cell_exists[c1]
                            && self.grid.cell_exists[c2]
                            && self.grid.cell_exists[c3]
                        {
                            forbid_sealed(sat, &[c0, c1, c2, c3]);
                        }
                    }
                }
            }
        }
    }

    /// Global 2-coloring for `loopy` (every vertex has even cut-degree 0/2/4):
    /// cells touching the outer face have color 1, cells around each interior
    /// hole share one color, and every interior edge is Cut iff its endpoints
    /// have opposite colors.
    fn sat_loopy_clauses(&self, sat: &mut Sat) {
        if !self.puzzle.rules.loopy {
            return;
        }
        let rows = self.grid.rows;
        let cols = self.grid.cols;
        let n = self.grid.num_cells();
        // Flood-fill missing cells (and outside the bounding box) in padded grid.
        let pr = rows + 2;
        let pc = cols + 2;
        let exists_padded = |r: usize, c: usize| -> bool {
            if r == 0 || c == 0 || r > rows || c > cols {
                return false;
            }
            self.grid.cell_exists[self.grid.cell_id(r - 1, c - 1)]
        };
        let mut outside = vec![false; pr * pc];
        let mut q = std::collections::VecDeque::from([(0usize, 0usize)]);
        outside[0] = true;
        while let Some((r, c)) = q.pop_front() {
            for (dr, dc) in [(-1isize, 0isize), (1, 0), (0, -1), (0, 1)] {
                let nr = r as isize + dr;
                let nc = c as isize + dc;
                if nr < 0 || nc < 0 || nr as usize >= pr || nc as usize >= pc {
                    continue;
                }
                let (nr, nc) = (nr as usize, nc as usize);
                let idx = nr * pc + nc;
                if !outside[idx] && !exists_padded(nr, nc) {
                    outside[idx] = true;
                    q.push_back((nr, nc));
                }
            }
        }
        // Identify interior hole components of missing cells.
        let mut hole_id = vec![usize::MAX; pr * pc];
        let mut num_holes = 0usize;
        for r in 1..=rows {
            for c in 1..=cols {
                let idx = r * pc + c;
                if !exists_padded(r, c) && !outside[idx] && hole_id[idx] == usize::MAX {
                    let hid = num_holes;
                    num_holes += 1;
                    hole_id[idx] = hid;
                    let mut hq = std::collections::VecDeque::from([(r, c)]);
                    while let Some((hr, hc)) = hq.pop_front() {
                        for (dr, dc) in [(-1isize, 0isize), (1, 0), (0, -1), (0, 1)] {
                            let nr = (hr as isize + dr) as usize;
                            let nc = (hc as isize + dc) as usize;
                            let nidx = nr * pc + nc;
                            if !exists_padded(nr, nc)
                                && !outside[nidx]
                                && hole_id[nidx] == usize::MAX
                            {
                                hole_id[nidx] = hid;
                                hq.push_back((nr, nc));
                            }
                        }
                    }
                }
            }
        }

        let mut color = vec![0i32; n];
        let mut is_border = vec![false; n];
        for c in 0..n {
            if self.grid.cell_exists[c] {
                color[c] = sat.new_var();
            }
        }
        let hole_vars: Vec<i32> = (0..num_holes).map(|_| sat.new_var()).collect();

        for r in 0..rows {
            for c in 0..cols {
                let cid = self.grid.cell_id(r, c);
                if !self.grid.cell_exists[cid] {
                    continue;
                }
                let cv = color[cid];
                for (dr, dc) in [(-1isize, 0isize), (1, 0), (0, -1), (0, 1)] {
                    let nr = (r as isize + 1 + dr) as usize;
                    let nc = (c as isize + 1 + dc) as usize;
                    let nidx = nr * pc + nc;
                    if outside[nidx] {
                        if !is_border[cid] {
                            is_border[cid] = true;
                            sat.solver.add_clause([cv]);
                        }
                    } else if hole_id[nidx] != usize::MAX {
                        let hv = hole_vars[hole_id[nidx]];
                        sat.solver.add_clause([-cv, hv]);
                        sat.solver.add_clause([cv, -hv]);
                    }
                }
            }
        }

        for &e in &sat.real {
            let (a, b) = self.grid.edge_cells(e);
            let (ca, cb) = (color[a], color[b]);
            let cut = sat.lit(e, true);
            sat.solver.add_clause([-cut, ca, cb]);
            sat.solver.add_clause([-cut, -ca, -cb]);
            sat.solver.add_clause([cut, -ca, cb]);
            sat.solver.add_clause([cut, ca, -cb]);
        }

        // If every piece has exact area `a` (< total_cells), total color-1 cells
        // (fixed border cells + free color-1 cells) must be a proper multiple of `a`.
        if self.eff_min_area == self.eff_max_area
            && self.eff_min_area >= 2
            && self.eff_min_area < self.total_cells
        {
            let a = self.eff_min_area;
            let fixed_ones = is_border.iter().filter(|&&b| b).count();
            let free_lits: Vec<i32> = (0..n)
                .filter(|&c| self.grid.cell_exists[c] && !is_border[c])
                .map(|c| color[c])
                .collect();
            let total = self.total_cells;
            let free_n = free_lits.len();
            let valid_free: Vec<usize> = (0..=free_n)
                .filter(|&f| {
                    let s = fixed_ones + f;
                    s >= a && s < total && s.is_multiple_of(a)
                })
                .collect();
            if valid_free.is_empty() {
                sat.solver.add_clause([]);
            } else if free_n > 0 {
                let out = sat.totalizer(&free_lits, free_n);
                let min_f = valid_free[0];
                let max_f = *valid_free.last().unwrap();
                if min_f >= 1 {
                    sat.solver.add_clause([out[min_f - 1]]);
                }
                if max_f < free_n {
                    sat.solver.add_clause([-out[max_f]]);
                }
                for f in 1..free_n {
                    if valid_free.binary_search(&f).is_err() {
                        sat.solver.add_clause([-out[f - 1], out[f]]);
                    }
                }
            }
        }
    }

    /// Bipartite 2-coloring when `size_separation` and `eff_max_area == eff_min_area + 1`:
    /// adjacent pieces alternate between `lo` and `hi = lo + 1`, so `cut[e] <=> hi[a] != hi[b]`.
    fn sat_bipartite_size_clauses(&self, sat: &mut Sat) {
        if !self.puzzle.rules.size_separation || self.eff_max_area != self.eff_min_area + 1 {
            return;
        }
        let lo = self.eff_min_area;
        let hi = self.eff_max_area;
        let n = self.grid.num_cells();
        let mut hi_var = vec![0i32; n];
        let mut hi_lits = Vec::with_capacity(self.total_cells);
        for c in 0..n {
            if self.grid.cell_exists[c] {
                let v = sat.new_var();
                hi_var[c] = v;
                hi_lits.push(v);
                if let Some(req) = self.required_area(c) {
                    if req == hi {
                        sat.solver.add_clause([v]);
                    } else if req == lo {
                        sat.solver.add_clause([-v]);
                    } else {
                        sat.solver.add_clause([]);
                    }
                }
            }
        }
        for &e in &sat.real {
            let (a, b) = self.grid.edge_cells(e);
            let (ha, hb) = (hi_var[a], hi_var[b]);
            let cut = sat.lit(e, true);
            sat.solver.add_clause([-cut, ha, hb]);
            sat.solver.add_clause([-cut, -ha, -hb]);
            sat.solver.add_clause([cut, -ha, hb]);
            sat.solver.add_clause([cut, ha, -hb]);
        }
        for &(a, b) in &self.bridges {
            sat.solver.add_clause([-hi_var[a], hi_var[b]]);
            sat.solver.add_clause([hi_var[a], -hi_var[b]]);
        }
        let total = hi_lits.len();
        let valid: Vec<usize> = (0..=total)
            .filter(|&s| s.is_multiple_of(hi) && (total - s).is_multiple_of(lo))
            .collect();
        if valid.is_empty() {
            sat.solver.add_clause([]);
            sat.bipartite_hi = hi_var;
            return;
        }
        let out = sat.totalizer(&hi_lits, total);
        let min_v = valid[0];
        let max_v = *valid.last().unwrap();
        if min_v >= 1 {
            sat.solver.add_clause([out[min_v - 1]]);
        }
        if max_v < total {
            sat.solver.add_clause([-out[max_v]]);
        }
        for x in 1..total {
            if valid.binary_search(&x).is_err() {
                sat.solver.add_clause([-out[x - 1], out[x]]);
            }
        }
        sat.bipartite_hi = hi_var;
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
                for &o in &self.bridge_adj[c] {
                    if of[o] == usize::MAX {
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
    /// Crossbridges are free steps.
    pub(super) fn sat_path(&self, cut: &[bool], from: CellId, to: CellId) -> Vec<EdgeId> {
        const BRIDGE: EdgeId = EdgeId::MAX;
        let n = self.grid.num_cells();
        let mut prev: Vec<Option<(CellId, EdgeId)>> = vec![None; n];
        let mut seen = vec![false; n];
        let mut queue = std::collections::VecDeque::from([from]);
        seen[from] = true;
        while let Some(c) = queue.pop_front() {
            if c == to {
                break;
            }
            for &o in &self.bridge_adj[c] {
                if !seen[o] {
                    seen[o] = true;
                    prev[o] = Some((c, BRIDGE));
                    queue.push_back(o);
                }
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
            if e != BRIDGE {
                path.push(e);
            }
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

    /// Boundary edges of piece `cells` (each must be Uncut for the piece to grow).
    pub(super) fn sat_boundary_uncut(&self, sat: &Sat, cells: &[CellId], of: &[usize]) -> Vec<i32> {
        let p = of[cells[0]];
        let mut lits = Vec::new();
        for &c in cells {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if sat.var[e] == 0 {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if of[o] != p {
                    lits.push(sat.lit(e, false));
                }
            }
        }
        lits.sort_unstable();
        lits.dedup();
        lits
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
            for &o in &self.bridge_adj[c] {
                if !seen[o] {
                    seen[o] = true;
                    stack.push(o);
                }
            }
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
        let bip_vals: Vec<bool> = if sat.bipartite_hi.is_empty() {
            Vec::new()
        } else {
            sat.bipartite_hi
                .iter()
                .map(|&v| v != 0 && sat.solver.value(v) == Some(true))
                .collect()
        };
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
            let (lo, hi) = if let Some((_, v)) = area {
                (v, v)
            } else if !bip_vals.is_empty() {
                let sz = if bip_vals[cells[0]] {
                    self.eff_max_area
                } else {
                    self.eff_min_area
                };
                (sz, sz)
            } else {
                (self.eff_min_area, self.eff_max_area)
            };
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
                let mut clause = self.sat_subtree_cut(sat, cut, start, hi + 1);
                if area.is_none() && !bip_vals.is_empty() && !bip_vals[start] {
                    // This piece was capped at eff_min_area only because start has hi_size=false.
                    clause.push(sat.bipartite_hi[start]);
                }
                sat.solver.add_clause(clause);
                added += 1;
            } else if size < lo || (solitude && clue_cell.is_none()) || rose_missing {
                // Too small or missing something: it must grow.
                let p = parts.of[cells[0]];
                let mut clause = Vec::new();
                if size < lo
                    && area.is_none()
                    && !bip_vals.is_empty()
                    && bip_vals[cells[0]]
                    && size >= self.eff_min_area
                {
                    // This piece only needed eff_max_area because cells[0] has hi_size=true.
                    clause.push(-sat.bipartite_hi[cells[0]]);
                }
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
            } else if let Some(clause) = self.sat_etch_clause(sat, cut, cells, &parts.of) {
                sat.solver.add_clause(clause);
                added += 1;
            } else if let Some(clause) = self.sat_section_clause(sat, cut, cells, &parts.of) {
                sat.solver.add_clause(clause);
                added += 1;
            } else if self.sat_anchor_missed(cells) {
                // Anchors only gain contacts as a piece grows.
                sat.solver
                    .add_clause(self.sat_boundary_uncut(sat, cells, &parts.of));
                added += 1;
            } else if !self.sat_piece_shape_ok(cells) {
                let clause = if size == self.eff_min_area || area.is_some() {
                    // Cannot shrink below `size`, so this invalid piece must grow.
                    self.sat_boundary_uncut(sat, cells, &parts.of)
                } else {
                    self.sat_not_piece(sat, cut, cells, &parts.of)
                };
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
        // Meticulous compares etching too: shape classes then (see
        // `shape_ids`); otherwise the canonical shapes directly.
        let ids = if rules.meticulous {
            self.shape_ids(&pieces)
        } else {
            Vec::new()
        };
        let same = |p: usize, q: usize| {
            if ids.is_empty() {
                pieces[p].canonical == pieces[q].canonical
            } else {
                ids[p] == ids[q]
            }
        };
        let mut bad: Vec<Vec<usize>> = Vec::new();
        if rules.size_separation || rules.mingle_shape {
            let mut pairs = std::collections::HashSet::new();
            for &e in &sat.real {
                let (a, b) = self.grid.edge_cells(e);
                let (p, q) = (parts.of[a], parts.of[b]);
                if cut[e] && p != q && pairs.insert((p.min(q), p.max(q))) {
                    let (x, y) = (&pieces[p], &pieces[q]);
                    if (rules.size_separation && x.area == y.area)
                        || (rules.mingle_shape && same(p, q))
                    {
                        bad.push(vec![p, q]);
                    }
                }
            }
        }
        let mut extra_clauses = 0usize;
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
            match clue.kind {
                EdgeClueKind::Delta => {
                    if same(p, q) {
                        bad.push(vec![p, q]);
                    }
                }
                EdgeClueKind::Gemini => {
                    if !same(p, q) {
                        if x.area > y.area {
                            let mut clause = self.sat_subtree_cut(sat, cut, a, y.area + 1);
                            clause.extend(self.sat_boundary_uncut(sat, &parts.cells[q], &parts.of));
                            clause.sort_unstable();
                            clause.dedup();
                            sat.solver.add_clause(clause);
                            extra_clauses += 1;
                        } else if y.area > x.area {
                            let mut clause = self.sat_subtree_cut(sat, cut, b, x.area + 1);
                            clause.extend(self.sat_boundary_uncut(sat, &parts.cells[p], &parts.of));
                            clause.sort_unstable();
                            clause.dedup();
                            sat.solver.add_clause(clause);
                            extra_clauses += 1;
                        } else {
                            bad.push(vec![p, q]);
                        }
                    }
                }
                EdgeClueKind::Inequality { smaller_first } => {
                    let (big_cell, big_area, small_p, small_area) = if smaller_first {
                        (a, x.area, q, y.area)
                    } else {
                        (b, y.area, p, x.area)
                    };
                    if big_area >= small_area {
                        let mut clause = self.sat_subtree_cut(sat, cut, big_cell, small_area);
                        clause.extend(self.sat_boundary_uncut(
                            sat,
                            &parts.cells[small_p],
                            &parts.of,
                        ));
                        clause.sort_unstable();
                        clause.dedup();
                        sat.solver.add_clause(clause);
                        extra_clauses += 1;
                    }
                }
                EdgeClueKind::Diff { value } => {
                    let diff = x.area.abs_diff(y.area);
                    if diff != value {
                        if x.area > y.area + value {
                            let mut clause = self.sat_subtree_cut(sat, cut, a, y.area + value + 1);
                            clause.extend(self.sat_boundary_uncut(sat, &parts.cells[q], &parts.of));
                            clause.sort_unstable();
                            clause.dedup();
                            sat.solver.add_clause(clause);
                            extra_clauses += 1;
                        } else if y.area > x.area + value {
                            let mut clause = self.sat_subtree_cut(sat, cut, b, x.area + value + 1);
                            clause.extend(self.sat_boundary_uncut(sat, &parts.cells[p], &parts.of));
                            clause.sort_unstable();
                            clause.dedup();
                            sat.solver.add_clause(clause);
                            extra_clauses += 1;
                        } else {
                            // |x - y| < value: if neither piece grows, to reach difference
                            // `value` either y shrinks to <= x - value (only possible if
                            // x >= eff_min + value) or x shrinks to <= y - value (only if
                            // y >= eff_min + value).
                            let mut clause =
                                self.sat_boundary_uncut(sat, &parts.cells[p], &parts.of);
                            clause.extend(self.sat_boundary_uncut(sat, &parts.cells[q], &parts.of));
                            if x.area >= self.eff_min_area + value {
                                clause.extend(self.sat_subtree_cut(
                                    sat,
                                    cut,
                                    b,
                                    x.area - value + 1,
                                ));
                            }
                            if y.area >= self.eff_min_area + value {
                                clause.extend(self.sat_subtree_cut(
                                    sat,
                                    cut,
                                    a,
                                    y.area - value + 1,
                                ));
                            }
                            clause.sort_unstable();
                            clause.dedup();
                            sat.solver.add_clause(clause);
                            extra_clauses += 1;
                        }
                    }
                }
            }
        }
        if rules.mismatch {
            let mut first = std::collections::HashMap::new();
            for (p, piece) in pieces.iter().enumerate() {
                let key = if ids.is_empty() {
                    (Some(&piece.canonical), 0)
                } else {
                    (None, ids[p])
                };
                if let Some(&q) = first.get(&key) {
                    bad.push(vec![q, p]);
                } else {
                    first.insert(key, p);
                }
            }
        }
        for (a, b) in self.replica_violations(&pieces, &parts.of) {
            bad.push(vec![parts.of[a], parts.of[b]]);
        }
        if rules.match_all {
            for p in 1..pieces.len() {
                if !same(0, p) {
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
        bad.len() + extra_clauses
    }

    /// Tree edges of a connected part of `k` cells grown from `start`,
    /// preferring already-decided Uncut edges (0-1 BFS) for shorter clauses.
    fn sat_subtree_cut(&self, sat: &Sat, cut: &[bool], start: CellId, k: usize) -> Vec<i32> {
        let n = self.grid.num_cells();
        let mut seen = vec![false; n];
        let mut queue = std::collections::VecDeque::from([start]);
        seen[start] = true;
        let mut count = 1;
        let mut lits = Vec::new();
        while let Some(c) = queue.pop_front() {
            if count >= k {
                break;
            }
            for &o in &self.bridge_adj[c] {
                if count >= k {
                    return lits;
                }
                if !seen[o] {
                    seen[o] = true;
                    count += 1;
                    queue.push_front(o);
                }
            }
            for want_uncut in [true, false] {
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if count >= k {
                        return lits;
                    }
                    let is_fixed_uncut = self.edges[e] == EdgeState::Uncut;
                    if is_fixed_uncut != want_uncut {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if self.grid.cell_exists[o] && !cut[e] && !seen[o] {
                        seen[o] = true;
                        count += 1;
                        if is_fixed_uncut {
                            queue.push_front(o);
                        } else {
                            lits.push(sat.lit(e, true));
                            queue.push_back(o);
                        }
                    }
                }
            }
        }
        lits
    }

    /// Rules a piece decides alone: shape bank, boxy, non-boxy, polyomino
    /// and compass clues.
    /// A clause against the piece `cells` breaking an etched/pristine rule,
    /// if it does:
    /// - too many cells of a kind: a connected part holding one too many
    ///   breaks (some edge of its spanning tree is Cut);
    /// - too few: the piece grows (a union of pieces has no more of them);
    /// - a section breaking boxy or non-boxy: it splits (a spanning-tree
    ///   edge is Cut) or grows (an edge to a cell of its kind is Uncut).
    fn sat_etch_clause(
        &self,
        sat: &Sat,
        cut: &[bool],
        cells: &[CellId],
        of: &[usize],
    ) -> Option<Vec<i32>> {
        let rules = &self.puzzle.rules;
        let kinds = [(true, &rules.etched_rules), (false, &rules.pristine_rules)];
        // Spanning tree from `start` over Uncut edges and bridges among the
        // cells `inside` admits, until `enough` says stop.
        let tree = |start: CellId,
                    inside: &dyn Fn(CellId) -> bool,
                    enough: &mut dyn FnMut(CellId) -> bool|
         -> Vec<i32> {
            let mut seen = std::collections::HashSet::from([start]);
            let mut queue = std::collections::VecDeque::from([start]);
            let mut lits = Vec::new();
            if enough(start) {
                return lits;
            }
            while let Some(c) = queue.pop_front() {
                let mut next: Vec<(CellId, Option<EdgeId>)> =
                    self.bridge_adj[c].iter().map(|&o| (o, None)).collect();
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if sat.var[e] != 0 && !cut[e] {
                        let (a, b) = self.grid.edge_cells(e);
                        next.push((if a == c { b } else { a }, Some(e)));
                    }
                }
                for (o, e) in next {
                    if inside(o) && seen.insert(o) {
                        if let Some(e) = e {
                            lits.push(sat.lit(e, true));
                        }
                        if enough(o) {
                            return lits;
                        }
                        queue.push_back(o);
                    }
                }
            }
            lits
        };
        let p = of[cells[0]];
        for &(etched, er) in &kinds {
            if !er.any() {
                continue;
            }
            let of_kind = |c: CellId| self.puzzle.is_etched(c) == etched;
            let n = cells.iter().filter(|&&c| of_kind(c)).count();
            if let Some(max) = er.maximum.filter(|&m| n > m) {
                let start = *cells.iter().find(|&&c| of_kind(c)).unwrap();
                let mut got = 0;
                let mut enough = |c: CellId| {
                    got += of_kind(c) as usize;
                    got > max
                };
                return Some(tree(start, &|c| of[c] == p, &mut enough));
            }
            if er.minimum.is_some_and(|m| n < m) {
                return Some(self.sat_boundary_uncut(sat, cells, of));
            }
        }
        if !kinds.iter().any(|(_, er)| er.boxy || er.non_boxy) {
            return None;
        }
        for section in self.sections(cells) {
            let etched = self.puzzle.is_etched(section[0]);
            let er = if etched {
                &rules.etched_rules
            } else {
                &rules.pristine_rules
            };
            let (h, w) = self.bbox_dims(&section);
            let rect = h * w == section.len();
            if !((er.boxy && !rect) || (er.non_boxy && rect)) {
                continue;
            }
            let mut clause = tree(section[0], &|c| section.contains(&c), &mut |_| false);
            for &c in &section {
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if sat.var[e] != 0
                        && !section.contains(&o)
                        && self.puzzle.is_etched(o) == etched
                    {
                        clause.push(sat.lit(e, false));
                    }
                }
            }
            clause.sort_unstable();
            clause.dedup();
            return Some(clause);
        }
        None
    }

    /// A clause against the piece `cells` breaking sectioned (too many
    /// sections) or submatch: some of its sections that already break the
    /// rule stay as they are only while the edges joining them stay Uncut
    /// and no edge from them to a cell of their kind turns Uncut.
    fn sat_section_clause(
        &self,
        sat: &Sat,
        cut: &[bool],
        cells: &[CellId],
        of: &[usize],
    ) -> Option<Vec<i32>> {
        let rules = &self.puzzle.rules;
        if !rules.submatch && rules.sectioned.is_none() {
            return None;
        }
        let sections = self.sections(cells);
        let p = of[cells[0]];
        // Breadth-first over the piece from section 0: parent links
        // (cell, edge) and the order sections are reached in.
        let n = self.grid.num_cells();
        let mut section_of = vec![usize::MAX; n];
        for (i, s) in sections.iter().enumerate() {
            for &c in s {
                section_of[c] = i;
            }
        }
        let mut parent: Vec<Option<(CellId, Option<EdgeId>)>> = vec![None; n];
        let mut seen = vec![false; n];
        let mut queue = std::collections::VecDeque::new();
        for &c in &sections[0] {
            seen[c] = true;
            queue.push_back(c);
        }
        let mut order = vec![0];
        while let Some(c) = queue.pop_front() {
            let mut next: Vec<(CellId, Option<EdgeId>)> =
                self.bridge_adj[c].iter().map(|&o| (o, None)).collect();
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if sat.var[e] != 0 && !cut[e] {
                    let (a, b) = self.grid.edge_cells(e);
                    next.push((if a == c { b } else { a }, Some(e)));
                }
            }
            for (o, e) in next {
                if of[o] == p && !seen[o] {
                    seen[o] = true;
                    parent[o] = Some((c, e));
                    if !order.contains(&section_of[o]) {
                        order.push(section_of[o]);
                    }
                    queue.push_back(o);
                }
            }
        }
        let chosen: Vec<usize> = match rules.sectioned {
            Some(k) if sections.len() > k => {
                return Some(self.sat_sections_apart(sat, cut, &sections, &section_of, k + 1, of))
            }
            _ if rules.submatch => {
                let first = self.submatch_key(&sections[0]);
                let j = *order[1..]
                    .iter()
                    .find(|&&j| self.submatch_key(&sections[j]) != first)?;
                vec![0, j]
            }
            _ => return None,
        };
        let mut clause = Vec::new();
        for &i in &chosen {
            let s = &sections[i];
            let etched = self.puzzle.is_etched(s[0]);
            // Path back to section 0.
            let mut c = s[0];
            while let Some((q, e)) = parent[c] {
                if let Some(e) = e {
                    clause.push(sat.lit(e, true));
                }
                c = q;
            }
            for &c in s {
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if sat.var[e] == 0 {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if section_of[o] == i && of[o] == p {
                        if cut[e] {
                            continue;
                        }
                        // Inside the section: keeps it whole.
                        clause.push(sat.lit(e, true));
                    } else if self.puzzle.is_etched(o) == etched {
                        clause.push(sat.lit(e, false));
                    }
                }
            }
        }
        clause.sort_unstable();
        clause.dedup();
        Some(clause)
    }

    /// Against a piece with more than `want - 1` sections: `want` of them,
    /// grown from the smallest by adding the smallest section linked to
    /// those chosen (by an uncut edge or a crossbridge between cells of
    /// different kinds), stay distinct sections of one piece while those
    /// links stay uncut, the spanning trees of the chosen sections uncut,
    /// and the edges from them to cells of their own kind outside them Cut.
    fn sat_sections_apart(
        &self,
        sat: &Sat,
        cut: &[bool],
        sections: &[Vec<CellId>],
        section_of: &[usize],
        want: usize,
        of: &[usize],
    ) -> Vec<i32> {
        let p = of[sections[0][0]];
        let mut chosen = vec![false; sections.len()];
        let start = (0..sections.len())
            .min_by_key(|&i| sections[i].len())
            .unwrap();
        chosen[start] = true;
        let mut clause = Vec::new();
        for _ in 1..want {
            // Smallest section linked to the chosen ones, by its link.
            let mut best: Option<(usize, usize, Option<EdgeId>)> = None;
            for (i, s) in sections.iter().enumerate() {
                if !chosen[i] {
                    continue;
                }
                for &c in s {
                    let mut next: Vec<(CellId, Option<EdgeId>)> =
                        self.bridge_adj[c].iter().map(|&o| (o, None)).collect();
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        if sat.var[e] != 0 && !cut[e] {
                            let (a, b) = self.grid.edge_cells(e);
                            next.push((if a == c { b } else { a }, Some(e)));
                        }
                    }
                    for (o, e) in next {
                        if of[o] != p || chosen[section_of[o]] {
                            continue;
                        }
                        let key = (sections[section_of[o]].len(), e.is_some() as usize);
                        if best
                            .is_none_or(|(j, _, f)| key < (sections[j].len(), f.is_some() as usize))
                        {
                            best = Some((section_of[o], c, e));
                        }
                    }
                }
            }
            let (j, _, e) = best.expect("a piece's sections are linked");
            chosen[j] = true;
            if let Some(e) = e {
                clause.push(sat.lit(e, true));
            }
        }
        let mut seen = vec![false; self.grid.num_cells()];
        for (i, s) in sections.iter().enumerate() {
            if !chosen[i] {
                continue;
            }
            let etched = self.puzzle.is_etched(s[0]);
            seen[s[0]] = true;
            let mut stack = vec![s[0]];
            while let Some(c) = stack.pop() {
                for &o in &self.bridge_adj[c] {
                    if section_of[o] == i && !seen[o] {
                        seen[o] = true;
                        stack.push(o);
                    }
                }
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if sat.var[e] == 0 {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if of[o] == p && section_of[o] == i {
                        if !cut[e] && !seen[o] {
                            seen[o] = true;
                            stack.push(o);
                            clause.push(sat.lit(e, true));
                        }
                    } else if self.puzzle.is_etched(o) == etched {
                        clause.push(sat.lit(e, false));
                    }
                }
            }
        }
        clause.sort_unstable();
        clause.dedup();
        clause
    }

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
        self.piece_ll_ok(cells)
    }

    /// Some anchor clue in the piece `cells` lacks its contact.
    fn sat_anchor_missed(&self, cells: &[CellId]) -> bool {
        cells.iter().any(|&c| {
            self.cell_clues_indexed[c].iter().any(|&i| {
                let clue = &self.puzzle.cell_clues[i];
                matches!(clue, CellClue::Anchor { .. }) && !self.ll_clue_holds(clue, cells)
            })
        })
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
