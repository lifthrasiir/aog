use super::Solver;
use crate::types::*;
use std::collections::{HashMap, HashSet, VecDeque};

/// State exclusive to the match-coupled solver (2-piece symmetric search).
#[derive(Clone)]
pub(crate) struct MatchCoupledState {
    /// Seen piece1 cell sets for deduplication of bipartite solutions.
    pub(crate) seen_partitions: HashSet<Vec<CellId>>,
}

impl MatchCoupledState {
    pub(crate) fn new() -> Self {
        Self {
            seen_partitions: HashSet::new(),
        }
    }
}

impl Solver {
    /// Build adjacency list from edges that are NOT Cut (Unknown or Uncut),
    /// only between existing cells.
    fn build_adjacency(&self) -> Vec<Vec<CellId>> {
        let n = self.grid.num_cells();
        let mut adj = vec![Vec::new(); n];
        for e in 0..self.grid.num_edges() {
            if self.edges[e] == EdgeState::Cut {
                continue;
            }
            let (c1, c2) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                continue;
            }
            adj[c1].push(c2);
            adj[c2].push(c1);
        }
        adj
    }

    fn record_bipartite_solution(&mut self, piece1: &[CellId], _piece2: &[CellId]) {
        let snap = self.snapshot();

        // Dedup: skip if this piece1 partition was already recorded
        let mut key: Vec<CellId> = piece1.to_vec();
        key.sort();
        if !self.match_coupled.seen_partitions.insert(key) {
            self.restore(snap);
            return;
        }

        let piece1_set: HashSet<CellId> = piece1.iter().copied().collect();

        for e in 0..self.grid.num_edges() {
            if self.edges[e] != EdgeState::Unknown {
                continue;
            }
            let (c1, c2) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                continue;
            }
            let same_piece = piece1_set.contains(&c1) == piece1_set.contains(&c2);
            let new_state = if same_piece {
                EdgeState::Uncut
            } else {
                EdgeState::Cut
            };
            self.edges[e] = new_state;
            self.changed.push((e, EdgeState::Unknown));
        }
        self.uncut_epoch += 1;

        let pieces = self.compute_pieces();
        if self.validate(&pieces) {
            self.save_solution(pieces);
        }

        self.restore(snap);
    }

    /// Apply rotation (0=R0,1=R90CW,2=R180,3=R270CW) then optional horizontal flip.
    pub(crate) fn apply_sigma(rot: usize, flip: bool, r: i32, c: i32) -> (i32, i32) {
        let (nr, nc) = match rot {
            0 => (r, c),
            1 => (c, -r),
            2 => (-r, -c),
            3 => (-c, r),
            _ => unreachable!(),
        };
        if flip {
            (nr, -nc)
        } else {
            (nr, nc)
        }
    }

    pub(crate) fn solve_match_2piece_coupled(&mut self) {
        const TRUE_LIT: i32 = i32::MAX;
        const FALSE_LIT: i32 = i32::MIN;
        #[inline]
        fn neg(l: i32) -> i32 {
            if l == TRUE_LIT {
                FALSE_LIT
            } else if l == FALSE_LIT {
                TRUE_LIT
            } else {
                -l
            }
        }
        fn add_clause(
            solver: &mut cadical::Solver<super::sat::StopFlag>,
            unsat: &mut bool,
            lits: &[i32],
        ) {
            if *unsat {
                return;
            }
            let mut out = Vec::with_capacity(lits.len());
            for &l in lits {
                if l == TRUE_LIT {
                    return;
                }
                if l != FALSE_LIT {
                    out.push(l);
                }
            }
            if out.is_empty() {
                *unsat = true;
            } else {
                solver.add_clause(out);
            }
        }

        if !self.total_cells.is_multiple_of(2) || self.total_cells < 2 {
            return;
        }
        let target = self.total_cells / 2;

        // Incompatible rules for 2 congruent pieces.
        if self.puzzle.rules.mismatch
            || self.puzzle.rules.size_separation
            || self.puzzle.rules.mingle_shape
            || self.puzzle.edge_clues.iter().any(|cl| match cl.kind {
                EdgeClueKind::Delta | EdgeClueKind::Inequality { .. } => true,
                EdgeClueKind::Diff { value } => value > 0,
                EdgeClueKind::Gemini => false,
            })
            || self.puzzle.vertex_clues.iter().any(|cl| cl.value > 2)
        {
            return;
        }

        let n = self.grid.num_cells();
        let existing_cells: Vec<CellId> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        if existing_cells
            .iter()
            .any(|&c| !self.cell_fits_area(c, target))
        {
            return;
        }

        // Rose symbol pairs: every symbol present must appear exactly twice.
        let mut rose_pairs: Vec<(CellId, CellId)> = Vec::new();
        for s in 0..8u8 {
            if self.rose_bits_all >> s & 1 == 0 {
                continue;
            }
            let cs: Vec<CellId> = existing_cells
                .iter()
                .copied()
                .filter(|&c| self.cell_rose_sym[c] == s)
                .collect();
            if cs.len() != 2 {
                return;
            }
            rose_pairs.push((cs[0], cs[1]));
        }

        // Solitude: exactly 2 clue cells, one in each piece.
        let solitude_pair = if self.puzzle.rules.solitude {
            let cs: Vec<CellId> = existing_cells
                .iter()
                .copied()
                .filter(|&c| self.has_any_clue[c])
                .collect();
            if cs.len() != 2 {
                return;
            }
            Some((cs[0], cs[1]))
        } else {
            None
        };

        // Pick anchor1 fixed to P1 (symmetry breaking between P1 and P2).
        let anchor1 = if let Some(&(r1, _)) = rose_pairs.first() {
            r1
        } else if let Some((c1, _)) = solitude_pair {
            c1
        } else {
            existing_cells[0]
        };

        let (a1r, a1c) = self.grid.cell_pos(anchor1);
        let (a1r, a1c) = (a1r as i32, a1c as i32);

        let mut pos_to_cell: HashMap<(i32, i32), CellId> =
            HashMap::with_capacity(existing_cells.len());
        for &cell in &existing_cells {
            let (r, c) = self.grid.cell_pos(cell);
            pos_to_cell.insert((r as i32, c as i32), cell);
        }

        let adj = self.build_adjacency();
        let ne = self.grid.num_edges();
        let real_edges: Vec<(EdgeId, CellId, CellId)> = (0..ne)
            .filter_map(|e| {
                let (a, b) = self.grid.edge_cells(e);
                (self.grid.cell_exists[a] && self.grid.cell_exists[b]).then_some((e, a, b))
            })
            .collect();
        let need_edge_vars = self.puzzle.rules.bricky
            || self.puzzle.rules.loopy
            || self
                .puzzle
                .cell_clues
                .iter()
                .any(|c| matches!(c, CellClue::Palisade { .. }));

        let mut transforms_solved = 0usize;

        for rot in 0..4usize {
            for flip in [false, true] {
                let (sa_r, sa_c) = Self::apply_sigma(rot, flip, a1r, a1c);

                for &dst in &existing_cells {
                    if self.halted() {
                        return;
                    }
                    if dst == anchor1 {
                        continue;
                    }
                    let (dr_, dc_) = self.grid.cell_pos(dst);
                    let (dr, dc) = (dr_ as i32 - sa_r, dc_ as i32 - sa_c);

                    let mut fwd: Vec<Option<CellId>> = vec![None; n];
                    let mut bwd: Vec<Option<CellId>> = vec![None; n];
                    let mut fixed_pt = false;
                    for &cell in &existing_cells {
                        let (r, c) = self.grid.cell_pos(cell);
                        let (nr, nc) = Self::apply_sigma(rot, flip, r as i32, c as i32);
                        if let Some(&mapped) = pos_to_cell.get(&(nr + dr, nc + dc)) {
                            if mapped == cell {
                                fixed_pt = true;
                                break;
                            }
                            fwd[cell] = Some(mapped);
                            bwd[mapped] = Some(cell);
                        }
                    }
                    if fixed_pt {
                        continue;
                    }

                    // Decompose functional graph c -> fwd[c] into paths and cycles.
                    // Every path and every cycle must have even length.
                    let mut cell_lit = vec![0i32; n];
                    let mut bad = false;
                    for &cell in &existing_cells {
                        if bwd[cell].is_none() {
                            if fwd[cell].is_none() {
                                bad = true;
                                break;
                            }
                            let mut cur = Some(cell);
                            let mut parity = 0usize;
                            while let Some(u) = cur {
                                cell_lit[u] = if parity.is_multiple_of(2) {
                                    TRUE_LIT
                                } else {
                                    FALSE_LIT
                                };
                                parity += 1;
                                cur = fwd[u];
                            }
                            if !parity.is_multiple_of(2) {
                                bad = true;
                                break;
                            }
                        }
                    }
                    if bad {
                        continue;
                    }

                    let mut num_cycles = 0i32;
                    for &cell in &existing_cells {
                        if cell_lit[cell] != 0 {
                            continue;
                        }
                        num_cycles += 1;
                        let v = num_cycles;
                        let mut cur = cell;
                        let mut parity = 0usize;
                        loop {
                            cell_lit[cur] = if parity.is_multiple_of(2) { v } else { -v };
                            parity += 1;
                            cur = fwd[cur].unwrap();
                            if cur == cell {
                                break;
                            }
                        }
                        if !parity.is_multiple_of(2) {
                            bad = true;
                            break;
                        }
                    }
                    if bad || cell_lit[anchor1] == FALSE_LIT {
                        continue;
                    }

                    // Quick static check on rose pairs, solitude, and decided edges.
                    if rose_pairs.iter().any(|&(a, b)| cell_lit[a] == cell_lit[b]) {
                        continue;
                    }
                    if let Some((a, b)) = solitude_pair {
                        if cell_lit[a] == cell_lit[b] {
                            continue;
                        }
                    }
                    let edge_bad = real_edges.iter().any(|&(e, a, b)| match self.edges[e] {
                        EdgeState::Cut => cell_lit[a] == cell_lit[b],
                        EdgeState::Uncut => cell_lit[a] == neg(cell_lit[b]),
                        EdgeState::Unknown => false,
                    });
                    if edge_bad {
                        continue;
                    }

                    if num_cycles == 0 {
                        let in_p1: Vec<bool> = (0..n)
                            .map(|c| self.grid.cell_exists[c] && cell_lit[c] == TRUE_LIT)
                            .collect();
                        let in_p2: Vec<bool> = (0..n)
                            .map(|c| self.grid.cell_exists[c] && cell_lit[c] == FALSE_LIT)
                            .collect();
                        if Self::is_connected_set(&adj, &in_p1, &existing_cells)
                            && Self::is_connected_set(&adj, &in_p2, &existing_cells)
                        {
                            let p1: Vec<CellId> = existing_cells
                                .iter()
                                .copied()
                                .filter(|&c| in_p1[c])
                                .collect();
                            let p2: Vec<CellId> = existing_cells
                                .iter()
                                .copied()
                                .filter(|&c| in_p2[c])
                                .collect();
                            self.record_bipartite_solution(&p1, &p2);
                        }
                        continue;
                    }

                    transforms_solved += 1;
                    let mut solver = cadical::Solver::<super::sat::StopFlag>::new();
                    solver.set_callbacks(Some(super::sat::StopFlag(self.stop.clone())));
                    let mut unsat = false;
                    let mut top = num_cycles;

                    // anchor1 in P1.
                    add_clause(&mut solver, &mut unsat, &[cell_lit[anchor1]]);

                    // Rose pairs and solitude pair must be in opposite pieces.
                    for &(a, b) in rose_pairs.iter().chain(solitude_pair.iter()) {
                        let (la, lb) = (cell_lit[a], cell_lit[b]);
                        add_clause(&mut solver, &mut unsat, &[la, lb]);
                        add_clause(&mut solver, &mut unsat, &[neg(la), neg(lb)]);
                    }

                    // Decided edges.
                    for &(e, a, b) in &real_edges {
                        let (la, lb) = (cell_lit[a], cell_lit[b]);
                        match self.edges[e] {
                            EdgeState::Cut => {
                                add_clause(&mut solver, &mut unsat, &[la, lb]);
                                add_clause(&mut solver, &mut unsat, &[neg(la), neg(lb)]);
                            }
                            EdgeState::Uncut => {
                                add_clause(&mut solver, &mut unsat, &[neg(la), lb]);
                                add_clause(&mut solver, &mut unsat, &[la, neg(lb)]);
                            }
                            EdgeState::Unknown => {}
                        }
                    }

                    // Watchtower clues (only values 1 and 2 possible for 2 pieces).
                    for clue in &self.puzzle.vertex_clues {
                        let (vi, vj) = self.grid.vertex_pos(clue.vertex);
                        let cs: Vec<CellId> = self
                            .grid
                            .vertex_cells(vi, vj)
                            .into_iter()
                            .flatten()
                            .filter(|&c| self.grid.cell_exists[c])
                            .collect();
                        if clue.value == 1 {
                            for w in cs.windows(2) {
                                let (la, lb) = (cell_lit[w[0]], cell_lit[w[1]]);
                                add_clause(&mut solver, &mut unsat, &[neg(la), lb]);
                                add_clause(&mut solver, &mut unsat, &[la, neg(lb)]);
                            }
                        } else if clue.value == 2 {
                            let lits_p1: Vec<i32> = cs.iter().map(|&c| cell_lit[c]).collect();
                            let lits_p2: Vec<i32> = cs.iter().map(|&c| neg(cell_lit[c])).collect();
                            add_clause(&mut solver, &mut unsat, &lits_p1);
                            add_clause(&mut solver, &mut unsat, &lits_p2);
                        }
                    }

                    // Edge cut variables for palisade / bricky / loopy.
                    if need_edge_vars && !unsat {
                        let mut edge_lit = vec![0i32; ne];
                        for &(e, a, b) in &real_edges {
                            let (la, lb) = (cell_lit[a], cell_lit[b]);
                            if la == lb {
                                edge_lit[e] = FALSE_LIT;
                            } else if la == neg(lb) {
                                edge_lit[e] = TRUE_LIT;
                            } else if la == TRUE_LIT {
                                edge_lit[e] = neg(lb);
                            } else if la == FALSE_LIT {
                                edge_lit[e] = lb;
                            } else if lb == TRUE_LIT {
                                edge_lit[e] = neg(la);
                            } else if lb == FALSE_LIT {
                                edge_lit[e] = la;
                            } else {
                                top += 1;
                                let ev = top;
                                edge_lit[e] = ev;
                                add_clause(&mut solver, &mut unsat, &[-ev, la, lb]);
                                add_clause(&mut solver, &mut unsat, &[-ev, neg(la), neg(lb)]);
                                add_clause(&mut solver, &mut unsat, &[ev, neg(la), lb]);
                                add_clause(&mut solver, &mut unsat, &[ev, la, neg(lb)]);
                            }
                        }

                        // Palisades.
                        for clue in &self.puzzle.cell_clues {
                            let CellClue::Palisade { cell, kind } = clue else {
                                continue;
                            };
                            let mut fixed = 0u8;
                            let mut vars: Vec<(usize, i32)> = Vec::new();
                            for (pos, e) in self
                                .grid
                                .cell_edges(*cell)
                                .into_array()
                                .into_iter()
                                .enumerate()
                            {
                                match e {
                                    Some(e) if edge_lit[e] != 0 => {
                                        if edge_lit[e] == TRUE_LIT {
                                            fixed |= 1 << pos;
                                        } else if edge_lit[e] != FALSE_LIT {
                                            vars.push((pos, edge_lit[e]));
                                        }
                                    }
                                    _ => fixed |= 1 << pos,
                                }
                            }
                            let kind = *kind;
                            for assign in 0u32..(1 << vars.len()) {
                                let mut mask = fixed;
                                for (i, &(pos, _)) in vars.iter().enumerate() {
                                    if assign >> i & 1 != 0 {
                                        mask |= 1 << pos;
                                    }
                                }
                                let ok = (0..4).any(|rot| {
                                    let (count, must) = kind.pattern_at_rotation(rot);
                                    mask.count_ones() as usize == count && mask & must == must
                                });
                                if !ok {
                                    let clause: Vec<i32> = vars
                                        .iter()
                                        .enumerate()
                                        .map(
                                            |(i, &(_, l))| {
                                                if assign >> i & 1 != 0 {
                                                    neg(l)
                                                } else {
                                                    l
                                                }
                                            },
                                        )
                                        .collect();
                                    add_clause(&mut solver, &mut unsat, &clause);
                                }
                            }
                        }

                        // Bricky and loopy at vertices.
                        if self.puzzle.rules.bricky || self.puzzle.rules.loopy {
                            let (bricky, loopy) =
                                (self.puzzle.rules.bricky, self.puzzle.rules.loopy);
                            let exists =
                                |c: Option<CellId>| c.is_some_and(|c| self.grid.cell_exists[c]);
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
                                                let e = self
                                                    .grid
                                                    .edge_between(a.unwrap(), b.unwrap())
                                                    .unwrap();
                                                if edge_lit[e] == TRUE_LIT {
                                                    fixed |= 1 << pos;
                                                } else if edge_lit[e] != FALSE_LIT {
                                                    vars.push((pos, edge_lit[e]));
                                                }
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
                                        let ok = cnt != 1
                                            && !(bricky && cnt == 4)
                                            && !(loopy && cnt == 3);
                                        if !ok {
                                            let clause: Vec<i32> =
                                                vars.iter()
                                                    .enumerate()
                                                    .map(|(k, &(_, l))| {
                                                        if assign >> k & 1 != 0 {
                                                            neg(l)
                                                        } else {
                                                            l
                                                        }
                                                    })
                                                    .collect();
                                            add_clause(&mut solver, &mut unsat, &clause);
                                        }
                                    }
                                }
                            }
                        }
                    }

                    if unsat {
                        continue;
                    }

                    // Lazy connectivity loop.
                    let mut in_p1 = vec![false; n];
                    let mut seen = vec![false; n];
                    loop {
                        if self.halted() {
                            return;
                        }
                        match solver.solve() {
                            Some(true) => {}
                            Some(false) | None => break,
                        }
                        let cycle_vals: Vec<bool> = (1..=num_cycles)
                            .map(|v| solver.value(v) == Some(true))
                            .collect();
                        for &c in &existing_cells {
                            let l = cell_lit[c];
                            in_p1[c] = if l == TRUE_LIT {
                                true
                            } else if l == FALSE_LIT {
                                false
                            } else if l > 0 {
                                cycle_vals[(l - 1) as usize]
                            } else {
                                !cycle_vals[(-l - 1) as usize]
                            };
                        }

                        // Check connectivity of P1 (side=true) and P2 (side=false).
                        let mut disconnected = false;
                        for side in [true, false] {
                            seen.fill(false);
                            let mut comps: Vec<Vec<CellId>> = Vec::new();
                            for &s in &existing_cells {
                                if in_p1[s] != side || seen[s] {
                                    continue;
                                }
                                seen[s] = true;
                                let mut list = vec![s];
                                let mut idx = 0;
                                while idx < list.len() {
                                    let u = list[idx];
                                    idx += 1;
                                    for &o in &adj[u] {
                                        if in_p1[o] == side && !seen[o] {
                                            seen[o] = true;
                                            list.push(o);
                                        }
                                    }
                                }
                                comps.push(list);
                            }
                            if comps.len() <= 1 {
                                continue;
                            }
                            disconnected = true;
                            let side_lit = |c: CellId| -> i32 {
                                if side {
                                    cell_lit[c]
                                } else {
                                    neg(cell_lit[c])
                                }
                            };
                            let rim = |cells: &[CellId]| -> Vec<i32> {
                                let mut lits: Vec<i32> = cells
                                    .iter()
                                    .flat_map(|&c| adj[c].iter().copied())
                                    .filter(|&o| in_p1[o] != side)
                                    .map(side_lit)
                                    .collect();
                                lits.sort_unstable();
                                lits.dedup();
                                lits
                            };
                            let home = &comps[0];
                            let u = home[0];
                            let home_rim = rim(home);
                            for comp in &comps[1..] {
                                let v = comp[0];
                                let own_rim = rim(comp);
                                for r in [&own_rim, &home_rim] {
                                    let mut clause = Vec::with_capacity(r.len() + 2);
                                    clause.push(neg(side_lit(u)));
                                    clause.push(neg(side_lit(v)));
                                    clause.extend_from_slice(r);
                                    add_clause(&mut solver, &mut unsat, &clause);
                                }
                            }
                        }
                        if unsat {
                            break;
                        }
                        if disconnected {
                            continue;
                        }

                        // Both pieces are connected! Validate and record.
                        let p1: Vec<CellId> = existing_cells
                            .iter()
                            .copied()
                            .filter(|&c| in_p1[c])
                            .collect();
                        let p2: Vec<CellId> = existing_cells
                            .iter()
                            .copied()
                            .filter(|&c| !in_p1[c])
                            .collect();
                        self.record_bipartite_solution(&p1, &p2);
                        if self.halted() {
                            return;
                        }

                        // Exclude this cycle assignment to look for another solution.
                        let block: Vec<i32> = (1..=num_cycles)
                            .map(|v| if cycle_vals[(v - 1) as usize] { -v } else { v })
                            .collect();
                        solver.add_clause(block);
                    }
                }
            }
        }
        tracing::info!(transforms_solved, "coupled: 2-piece solver complete");
    }

    pub(crate) fn is_connected_set(
        adj: &[Vec<CellId>],
        in_set: &[bool],
        existing_cells: &[CellId],
    ) -> bool {
        let start = match existing_cells.iter().find(|&&c| in_set[c]) {
            Some(&s) => s,
            None => return true,
        };
        let n = in_set.len();
        let mut vis = vec![false; n];
        let mut q = VecDeque::new();
        q.push_back(start);
        vis[start] = true;
        let mut cnt = 0usize;
        while let Some(c) = q.pop_front() {
            if !in_set[c] {
                continue;
            }
            cnt += 1;
            for &nb in &adj[c] {
                if !vis[nb] && in_set[nb] {
                    vis[nb] = true;
                    q.push_back(nb);
                }
            }
        }
        cnt == existing_cells.iter().filter(|&&c| in_set[c]).count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn apply_sigma_identity() {
        assert_eq!(Solver::apply_sigma(0, false, 3, 5), (3, 5));
    }

    #[test]
    fn apply_sigma_rotations() {
        let (r, c) = (2, 3);
        let mut p = (r, c);
        for _ in 0..4 {
            p = Solver::apply_sigma(1, false, p.0, p.1);
        }
        assert_eq!(p, (r, c), "4x R90 should return to original point");
    }

    #[test]
    fn apply_sigma_flip() {
        let result = Solver::apply_sigma(0, true, 3, 5);
        assert_eq!(result, (3, -5));
    }

    #[test]
    fn apply_sigma_all_symmetries() {
        // Verify R0 = identity
        assert_eq!(Solver::apply_sigma(0, false, 1, 0), (1, 0));
        // Verify R180 = (-r, -c)
        assert_eq!(Solver::apply_sigma(2, false, 3, 4), (-3, -4));
        // Verify R90 + flip of (1,0) → R90=(0,-1), flip=(0,1)
        assert_eq!(Solver::apply_sigma(1, true, 1, 0), (0, 1));
    }

    #[test]
    fn is_connected_set_connected() {
        // Simple graph: 0-1-2-3 all connected
        let adj = vec![
            vec![1],    // 0
            vec![0, 2], // 1
            vec![1, 3], // 2
            vec![2],    // 3
        ];
        let in_set = vec![true, true, true, true];
        let existing = vec![0, 1, 2, 3];
        assert!(Solver::is_connected_set(&adj, &in_set, &existing));
    }

    #[test]
    fn is_connected_set_disconnected() {
        // Graph: 0-1, 2-3 (two separate components)
        let adj = vec![
            vec![1], // 0
            vec![0], // 1
            vec![3], // 2
            vec![2], // 3
        ];
        let in_set = vec![true, true, true, true];
        let existing = vec![0, 1, 2, 3];
        assert!(!Solver::is_connected_set(&adj, &in_set, &existing));
    }

    #[test]
    fn is_connected_set_empty() {
        let adj: Vec<Vec<usize>> = vec![vec![], vec![]];
        let in_set = vec![false, false];
        let existing = vec![0, 1];
        // Empty set is trivially connected
        assert!(Solver::is_connected_set(&adj, &in_set, &existing));
    }
}
