use super::super::Solver;
use crate::types::*;

impl Solver {
    /// Two edge clues in line, meeting at a vertex: if both edges across
    /// them at that vertex were Uncut, both clues would hold between the
    /// same two pieces (the first cells of the two clue edges, by row or
    /// column, in one piece and the second in the other). When the two
    /// clues cannot hold together, the two edges across are not both
    /// Uncut, and under bricky not both Cut either (the clue edges are Cut,
    /// that would make a cross).
    pub(crate) fn propagate_delta_gemini_interaction(&mut self) -> Result<bool, ()> {
        let mut progress = false;
        let mut edge_kinds = vec![None; self.grid.num_edges()];
        for clue in &self.puzzle.edge_clues {
            edge_kinds[clue.edge] = Some(clue.kind);
        }

        for r in 0..=self.grid.rows {
            for c in 0..=self.grid.cols {
                let ve = self.grid.vertex_edges(r, c);
                let (h_west, h_east) = ve.horiz;
                let (v_north, v_south) = ve.vert;
                // Clues on h_west and h_east (a horizontal line through the
                // vertex) are crossed by v_north and v_south, and the other
                // way round.
                for ((e1, e2), (t1, t2)) in [
                    ((h_west, h_east), (v_north, v_south)),
                    ((v_north, v_south), (h_west, h_east)),
                ] {
                    if let (Some(e1), Some(e2), Some(t1), Some(t2)) = (e1, e2, t1, t2) {
                        if let (Some(k1), Some(k2)) = (edge_kinds[e1], edge_kinds[e2]) {
                            if clues_conflict(k1, k2) {
                                progress |= self.propagate_transverse_pair(t1, t2)?;
                            }
                        }
                    }
                }
            }
        }

        Ok(progress)
    }

    fn propagate_transverse_pair(&mut self, e1: EdgeId, e2: EdgeId) -> Result<bool, ()> {
        let mut progress = false;
        let s1 = self.edges[e1];
        let s2 = self.edges[e2];

        // 1. Cannot both be Uncut
        if s1 == EdgeState::Uncut && s2 == EdgeState::Uncut {
            return Err(());
        }
        if s1 == EdgeState::Uncut && s2 == EdgeState::Unknown && self.set_edge(e2, EdgeState::Cut) {
            progress = true;
        }
        if s2 == EdgeState::Uncut && s1 == EdgeState::Unknown && self.set_edge(e1, EdgeState::Cut) {
            progress = true;
        }

        // 2. If Bricky, cannot both be Cut
        if self.puzzle.rules.bricky {
            if s1 == EdgeState::Cut && s2 == EdgeState::Cut {
                return Err(());
            }
            if s1 == EdgeState::Cut
                && s2 == EdgeState::Unknown
                && self.set_edge(e2, EdgeState::Uncut)
            {
                progress = true;
            }
            if s2 == EdgeState::Cut
                && s1 == EdgeState::Unknown
                && self.set_edge(e1, EdgeState::Uncut)
            {
                progress = true;
            }
        }

        Ok(progress)
    }
}

/// Whether edge clues `a` and `b` cannot hold between the same two
/// pieces, with the first cell of each edge (by row or column) in one piece.
fn clues_conflict(a: EdgeClueKind, b: EdgeClueKind) -> bool {
    use EdgeClueKind::*;
    match (a, b) {
        // Same shape: same area, so no inequality and no difference.
        (Gemini, Delta) | (Delta, Gemini) => true,
        (Gemini, Inequality { .. }) | (Inequality { .. }, Gemini) => true,
        (Gemini, Diff { value }) | (Diff { value }, Gemini) => value > 0,
        (Inequality { smaller_first: x }, Inequality { smaller_first: y }) => x != y,
        (Inequality { .. }, Diff { value }) | (Diff { value }, Inequality { .. }) => value == 0,
        (Diff { value: x }, Diff { value: y }) => x != y,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::test_helpers::{brute_count, make_solver};

    #[test]
    fn propagate_delta_gemini_h_pair_forces_cut() {
        // 3x3 grid. Interior vertex (1,1) has all 4 edges.
        // h_west=H(0,0) and h_east=H(0,1) form a collinear h_edge pair at vertex(1,1).
        // With Gemini on h_west and Delta on h_east, transverse (v_north, v_south)
        // cannot both be Uncut. If v_north=Uncut → v_south must be Cut.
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
        let h_west = s.grid.h_edge(0, 0); // west h_edge at vertex(1,1)
        let h_east = s.grid.h_edge(0, 1); // east h_edge at vertex(1,1)
        s.puzzle.edge_clues.push(EdgeClue {
            edge: h_west,
            kind: EdgeClueKind::Gemini,
        });
        s.puzzle.edge_clues.push(EdgeClue {
            edge: h_east,
            kind: EdgeClueKind::Delta,
        });
        s.edges[h_west] = EdgeState::Cut;
        s.edges[h_east] = EdgeState::Cut;

        let v_north = s.grid.v_edge(0, 0); // north v_edge at vertex(1,1)
        let v_south = s.grid.v_edge(1, 0); // south v_edge at vertex(1,1)
        let _ = s.set_edge(v_north, EdgeState::Uncut);

        let result = s.propagate_delta_gemini_interaction();
        assert!(result.is_ok());
        assert!(result.unwrap());
        assert_eq!(s.edges[v_south], EdgeState::Cut);
    }

    #[test]
    fn propagate_delta_gemini_h_pair_bricky_forces_uncut() {
        // Same setup but with bricky rule: if v_north=Cut → v_south must be Uncut.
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
        let h_west = s.grid.h_edge(0, 0);
        let h_east = s.grid.h_edge(0, 1);
        s.puzzle.edge_clues.push(EdgeClue {
            edge: h_west,
            kind: EdgeClueKind::Gemini,
        });
        s.puzzle.edge_clues.push(EdgeClue {
            edge: h_east,
            kind: EdgeClueKind::Delta,
        });
        s.edges[h_west] = EdgeState::Cut;
        s.edges[h_east] = EdgeState::Cut;

        let v_north = s.grid.v_edge(0, 0);
        let v_south = s.grid.v_edge(1, 0);
        let _ = s.set_edge(v_north, EdgeState::Cut);

        let result = s.propagate_delta_gemini_interaction();
        assert!(result.is_ok());
        assert!(result.unwrap());
        assert_eq!(s.edges[v_south], EdgeState::Uncut);
    }

    #[test]
    fn propagate_delta_gemini_v_pair_forces_cut() {
        // 3x3 grid. v_north=V(0,0) and v_south=V(1,0) form a collinear v_edge pair
        // at vertex(1,1). Gemini on v_north, Delta on v_south → transverse
        // (h_west, h_east) cannot both be Uncut. If h_west=Uncut → h_east must be Cut.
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
        let v_north = s.grid.v_edge(0, 0); // north v_edge at vertex(1,1)
        let v_south = s.grid.v_edge(1, 0); // south v_edge at vertex(1,1)
        s.puzzle.edge_clues.push(EdgeClue {
            edge: v_north,
            kind: EdgeClueKind::Gemini,
        });
        s.puzzle.edge_clues.push(EdgeClue {
            edge: v_south,
            kind: EdgeClueKind::Delta,
        });
        s.edges[v_north] = EdgeState::Cut;
        s.edges[v_south] = EdgeState::Cut;

        let h_west = s.grid.h_edge(0, 0); // west h_edge at vertex(1,1)
        let h_east = s.grid.h_edge(0, 1); // east h_edge at vertex(1,1)
        let _ = s.set_edge(h_west, EdgeState::Uncut);

        let result = s.propagate_delta_gemini_interaction();
        assert!(result.is_ok());
        assert!(result.unwrap());
        assert_eq!(s.edges[h_east], EdgeState::Cut);
    }

    /// Pairs of edge clues in line, across a horizontal and a vertical line.
    #[test]
    fn clue_pairs_keep_every_solution() {
        let clues = [
            ("g", "d"),
            ("g", "v"),
            ("^", "g"),
            ("g", "<1>"),
            ("g", "<0>"),
            ("^", "v"),
            ("^", "^"),
            ("v", "<0>"),
            ("<1>", "^"),
            ("<1>", "<2>"),
            ("<1>", "<1>"),
            ("d", "<0>"),
        ];
        let vert = |c: &str| match c {
            "^" => "<".to_string(),
            "v" => ">".to_string(),
            c => c.to_string(),
        };
        let mut seen = [0usize; 3];
        for (a, b) in clues {
            for rule in ["", "bricky", "maximum 3"] {
                for cells in [["_", "_", "_"], ["2", "_", "_"], ["_", "3", "1"]] {
                    // a and b in line between rows 1 and 2, then between
                    // columns 2 and 3 (rotating the inequality signs).
                    let pad = |c: &str| format!("{c:^3}");
                    let h = format!(
                        "{rule}\n+---+---+---+\n| {} . _ . _ |\n+{}+{}+ . +\n| _ . {} . _ |\n\
                         + . + . + . +\n| _ . _ . {} |\n+---+---+---+\n",
                        cells[0],
                        pad(a),
                        pad(b),
                        cells[1],
                        cells[2]
                    );
                    let v = format!(
                        "{rule}\n+---+---+---+\n| {} . _ {} _ |\n+ . + . + . +\n| _ . {} {} _ |\n\
                         + . + . + . +\n| _ . _ . {} |\n+---+---+---+\n",
                        cells[0],
                        vert(a),
                        cells[1],
                        vert(b),
                        cells[2]
                    );
                    for input in [h, v] {
                        let expect = brute_count(&input);
                        seen[expect] += 1;
                        let mut s = make_solver(&input);
                        s.no_sat = true;
                        assert_eq!(s.solve(), expect, "{input}");
                    }
                }
            }
        }
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
        // Unique solutions with both edges across Uncut: the clues agree.
        for (a, b, c) in [
            ("^", "^", "3,3,_,_,4,4,4,1,1"),
            ("^", "^", "_,2,4,4,_,4,_,3,_"),
            ("<1>", "<1>", "4,_,_,5,_,4,5,_,_"),
            ("v", "<1>", "_,_,4,3,_,_,1,_,_"),
            ("d", "<0>", "3,_,3,_,_,2,1,3,2"),
            ("g", "<0>", "2,_,1,2,_,1,_,3,3"),
        ] {
            let c: Vec<&str> = c.split(',').collect();
            let input = format!(
                "+---+---+---+\n| {} . {} . {} |\n+{a:^3}+{b:^3}+ . +\n| {} . {} . {} |\n\
                 + . + . + . +\n| {} . {} . {} |\n+---+---+---+\n",
                c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8]
            );
            assert_eq!(brute_count(&input), 1, "{input}");
            let mut s = make_solver(&input);
            s.no_sat = true;
            assert_eq!(s.solve(), 1, "{input}");
        }
    }
}
