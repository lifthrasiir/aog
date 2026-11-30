use super::super::Solver;
use crate::types::*;

impl Solver {
    /// Split segments around vertex `(i, j)`, counting a segment with exactly
    /// one existing neighbour cell (outer border, missing cell) as split.
    /// Returns the split count and the unknown edges between existing cells.
    fn vertex_split_state(&self, i: usize, j: usize) -> (usize, Vec<EdgeId>) {
        let [nw, ne, sw, se] = self.grid.vertex_cells(i, j);
        let ex = |c: Option<CellId>| c.is_some_and(|c| self.grid.cell_exists[c]);
        let mut cut = 0;
        let mut unknown = Vec::new();
        for (a, b) in [(nw, ne), (sw, se), (nw, sw), (ne, se)] {
            match (ex(a), ex(b)) {
                (true, true) => {
                    let e = self.grid.edge_between(a.unwrap(), b.unwrap()).unwrap();
                    match self.edges[e] {
                        EdgeState::Cut => cut += 1,
                        EdgeState::Unknown => unknown.push(e),
                        EdgeState::Uncut => {}
                    }
                }
                (false, false) => {}
                _ => cut += 1,
            }
        }
        (cut, unknown)
    }

    pub(crate) fn propagate_bricky_loopy(&mut self) -> Result<bool, ()> {
        let mut progress = false;
        let is_loopy = self.puzzle.rules.loopy;
        for i in 0..=self.grid.rows {
            for j in 0..=self.grid.cols {
                // The outer border and the boundary of missing cells count as
                // split, as in the game.
                let (cut_count, unk_edges) = self.vertex_split_state(i, j);

                if is_loopy {
                    // Loopy: exactly 3 cuts is forbidden (T-junctions).
                    if self.puzzle.rules.bricky {
                        // Bricky as well: only 0 or 2 splits.
                        if cut_count > 2 {
                            return Err(());
                        }
                        if cut_count == 2 {
                            for &e in &unk_edges {
                                if !self.set_edge(e, EdgeState::Uncut) {
                                    return Err(());
                                }
                                progress = true;
                            }
                            continue;
                        }
                    }
                    // With the border counted, a vertex has 0, 2 or 4 splits
                    // (1 would be a dangling cut inside a piece, 3 a T).
                    // Only the parity is decidable locally: with no unknowns
                    // an odd count is a contradiction, and a single unknown
                    // must make the count even (3 + 1 is an allowed cross).
                    match unk_edges.len() {
                        0 if cut_count % 2 == 1 => return Err(()),
                        1 => {
                            let s = if cut_count % 2 == 1 {
                                EdgeState::Cut
                            } else {
                                EdgeState::Uncut
                            };
                            if !self.set_edge(unk_edges[0], s) {
                                return Err(());
                            }
                            progress = true;
                        }
                        _ => {}
                    }
                }
                if self.puzzle.rules.bricky {
                    // Bricky: at most 3 cuts (no cross junctions). Recount, as
                    // loopy may have just decided some edges.
                    let (cut_count, unk_edges) = self.vertex_split_state(i, j);
                    if cut_count > 3 {
                        return Err(());
                    }
                    // Only a third Cut decides anything: any further Cut makes a cross.
                    if cut_count == 3 {
                        for &eid in &unk_edges {
                            if !self.set_edge(eid, EdgeState::Uncut) {
                                return Err(());
                            }
                            progress = true;
                        }
                    }
                }
            }
        }
        Ok(progress)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::test_helpers::make_solver;

    #[test]
    fn propagate_bricky_rejects_4_cut() {
        // Need a 3x3 grid so vertex (1,1) has 4 edges
        let mut s = make_solver(
            "\
+---+---+---+
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+---+---+---+
",
        );
        s.puzzle.rules.bricky = true;

        // Set all 4 edges around vertex (1,1) to Cut
        for eid in s.grid.vertex_edges(1, 1).into_iter().flatten() {
            let _ = s.set_edge(eid, EdgeState::Cut);
        }

        let result = s.propagate_bricky_loopy();
        assert!(
            result.is_err(),
            "bricky: 4 cut edges at vertex should be contradiction"
        );
    }

    fn bricky_solver_3x3() -> crate::solver::Solver {
        let mut s = make_solver(
            "\
+---+---+---+
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+---+---+---+
",
        );
        s.puzzle.rules.bricky = true;
        s
    }

    #[test]
    fn propagate_bricky_ignores_edges_between_missing_cells() {
        // b1 and c1 are missing, and the parser pre-cuts the edge between them.
        // At the vertex between b1, b2, c1, c2 only two edges are split, so
        // b2|c2 may still be Cut.
        let mut s = make_solver(
            "\
+---+---+
| _ . _ |
+---+ . +
    | _ |
    + . +
    | _ |
    +---+
",
        );
        s.puzzle.rules.bricky = true;
        let e = s.grid.h_edge(1, 1);

        assert_eq!(s.propagate_bricky_loopy(), Ok(false));
        assert_eq!(s.edges[e], EdgeState::Unknown);
    }

    #[test]
    fn propagate_bricky_two_cuts_force_nothing() {
        // 2 Cut + 2 Unknown: either unknown may still be Cut, so nothing is forced.
        let mut s = bricky_solver_3x3();
        let edges: Vec<_> = s.grid.vertex_edges(1, 1).into_iter().flatten().collect();
        let _ = s.set_edge(edges[2], EdgeState::Cut);
        let _ = s.set_edge(edges[3], EdgeState::Cut);

        assert_eq!(s.propagate_bricky_loopy(), Ok(false));
        assert_eq!(s.edges[edges[0]], EdgeState::Unknown);
        assert_eq!(s.edges[edges[1]], EdgeState::Unknown);
    }

    #[test]
    fn propagate_bricky_three_cuts_force_uncut() {
        let mut s = bricky_solver_3x3();
        let edges: Vec<_> = s.grid.vertex_edges(1, 1).into_iter().flatten().collect();
        for &e in &edges[1..] {
            let _ = s.set_edge(e, EdgeState::Cut);
        }

        assert_eq!(s.propagate_bricky_loopy(), Ok(true));
        assert_eq!(s.edges[edges[0]], EdgeState::Uncut);
    }

    #[test]
    fn propagate_bricky_and_loopy_reject_three_cuts() {
        // With both rules a third Cut can become neither a T nor a cross.
        // Vertex (2,2) of a 4x4 grid keeps every touched edge off the border.
        let mut s = make_solver(LOOPY_4X4);
        s.puzzle.rules.bricky = true;
        s.puzzle.rules.loopy = true;
        let edges: Vec<_> = s.grid.vertex_edges(2, 2).into_iter().flatten().collect();
        for &e in &edges[1..] {
            let _ = s.set_edge(e, EdgeState::Cut);
        }

        assert_eq!(s.propagate_bricky_loopy(), Err(()));
    }

    #[test]
    fn propagate_loopy_allows_4_cut() {
        // Loopy forbids exactly 3 cuts but allows 0, 1, 2, and 4. Two
        // diagonal monomino holes (b2, c3) meet in a cross at vertex (2,2);
        // a cut reaching the outer border would be a T-junction there.
        let mut s = make_solver(LOOPY_4X4);
        s.puzzle.rules.loopy = true;
        let holes = [s.grid.cell_id(1, 1), s.grid.cell_id(2, 2)];
        for e in 0..s.grid.num_edges() {
            let (a, b) = s.grid.edge_cells(e);
            let cut = holes.contains(&a) || holes.contains(&b);
            let _ = s.set_edge(
                e,
                if cut {
                    EdgeState::Cut
                } else {
                    EdgeState::Uncut
                },
            );
        }

        let result = s.propagate_bricky_loopy();
        assert!(
            result.is_ok(),
            "loopy: 4 cut edges at vertex should be allowed"
        );
        assert!(!result.unwrap(), "no progress expected (already decided)");
    }

    const LOOPY_4X4: &str = "\
+---+---+---+---+
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+---+---+---+---+
";

    #[test]
    fn propagate_loopy_forces_cut_when_3_known_and_1_unknown() {
        // Loopy: if 3 edges are Cut and 1 is Unknown, must force the unknown to Cut
        // (making a cross = 4 cuts, which is allowed). Returning Err would be wrong.
        let mut s = make_solver(LOOPY_4X4);
        s.puzzle.rules.loopy = true;
        let (b2, b3, c2, c3) = (
            s.grid.cell_id(1, 1),
            s.grid.cell_id(1, 2),
            s.grid.cell_id(2, 1),
            s.grid.cell_id(2, 2),
        );
        // Cut around b2, and the c3 edges at the centre vertex except b3-c3.
        for e in s.grid.cell_edges(b2).into_iter().flatten() {
            let _ = s.set_edge(e, EdgeState::Cut);
        }
        let _ = s.set_edge(s.grid.edge_between(c2, c3).unwrap(), EdgeState::Cut);
        let open = s.grid.edge_between(b3, c3).unwrap();

        let result = s.propagate_bricky_loopy();
        assert!(
            result.is_ok(),
            "loopy: 3 Cut + 1 Unknown should force Cut, not error"
        );
        assert!(
            result.unwrap(),
            "loopy: should have made progress (forced the 4th edge to Cut)"
        );
        assert_eq!(
            s.edges[open],
            EdgeState::Cut,
            "loopy: 4th edge should be forced to Cut to make cross junction"
        );
    }

    #[test]
    fn propagate_loopy_extends_dangling_cut() {
        // One Cut and one Unknown at a vertex: the Unknown must be Cut,
        // otherwise the cut would end inside a piece.
        let mut s = make_solver(LOOPY_4X4);
        s.puzzle.rules.loopy = true;
        let (b2, b3, c2, c3) = (
            s.grid.cell_id(1, 1),
            s.grid.cell_id(1, 2),
            s.grid.cell_id(2, 1),
            s.grid.cell_id(2, 2),
        );
        let _ = s.set_edge(s.grid.edge_between(b2, b3).unwrap(), EdgeState::Cut);
        let _ = s.set_edge(s.grid.edge_between(b2, c2).unwrap(), EdgeState::Uncut);
        let _ = s.set_edge(s.grid.edge_between(c2, c3).unwrap(), EdgeState::Uncut);
        let open = s.grid.edge_between(b3, c3).unwrap();

        assert!(s.propagate_bricky_loopy().is_ok());
        assert_eq!(s.edges[open], EdgeState::Cut);
    }

    #[test]
    fn propagate_loopy_rejects_3_cut_confirmed() {
        // Loopy forbids exactly 3 cuts with no unknowns (T-junction confirmed).
        let mut s = make_solver(
            "\
+---+---+---+
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+---+---+---+
",
        );
        s.puzzle.rules.loopy = true;

        // Set 3 of 4 edges around vertex (1,1) to Cut, set 4th to Uncut
        let edges: Vec<_> = s.grid.vertex_edges(1, 1).into_iter().flatten().collect();
        let _ = s.set_edge(edges[0], EdgeState::Cut);
        let _ = s.set_edge(edges[1], EdgeState::Cut);
        let _ = s.set_edge(edges[2], EdgeState::Cut);
        let _ = s.set_edge(edges[3], EdgeState::Uncut);

        let result = s.propagate_bricky_loopy();
        assert!(
            result.is_err(),
            "loopy: exactly 3 Cut + 1 Uncut (T-junction confirmed) should be contradiction"
        );
    }
}
