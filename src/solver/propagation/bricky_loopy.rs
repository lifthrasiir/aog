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

    /// Two pieces that differ in size (shape) touch whenever they are
    /// adjacent, so with only two sizes (shapes) allowed under size
    /// separation (mingle shape) the pieces can be coloured in two colours.
    /// Three splits at a vertex between four existing cells make a T,
    /// where three pieces touch each other: the T is forbidden there, as
    /// under loopy. (Meticulous counts etchings in shapes: not then.)
    /// Returns whether this call turned it on.
    pub(crate) fn set_inner_loopy(&mut self) -> bool {
        let rules = &self.puzzle.rules;
        // Under solitude every piece holds one clue cell: with area or
        // polyomino clues alone, their areas are all the pieces have.
        let clue_areas: Option<Vec<usize>> = rules
            .solitude
            .then(|| {
                let mut a = self
                    .puzzle
                    .cell_clues
                    .iter()
                    .map(|c| match c {
                        CellClue::Area { value, .. } => Some(*value),
                        CellClue::Polyomino { shape, .. } => Some(shape.cells.len()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                a.sort_unstable();
                a.dedup();
                Some(a)
            })
            .flatten()
            .filter(|a| !a.is_empty() && a.len() <= 2);
        let two_sizes = rules.size_separation
            && (self.eff_max_area <= self.eff_min_area + 1 || clue_areas.is_some());
        let two_shapes = rules.mingle_shape && !rules.shape_bank.is_empty() && {
            let mut keys: Vec<_> = rules
                .shape_bank
                .iter()
                .map(crate::polyomino::canonical)
                .collect();
            keys.sort_by(|a, b| a.cells.cmp(&b.cells));
            keys.dedup_by(|a, b| a.cells == b.cells);
            keys.len() <= 2
        };
        if self.inner_loopy || rules.meticulous || !(two_sizes || two_shapes) {
            return false;
        }
        tracing::info!(two_sizes, two_shapes, "no T junction between four cells");
        self.inner_loopy = true;
        // The two colours by area, when the areas tell them apart.
        let areas: Vec<usize> = if let Some(a) = clue_areas.filter(|_| two_sizes) {
            a
        } else if two_sizes {
            vec![self.eff_min_area, self.eff_max_area]
        } else {
            let mut a: Vec<usize> = rules.shape_bank.iter().map(|s| s.cells.len()).collect();
            a.sort_unstable();
            a.dedup();
            a
        };
        self.two_color_areas = match areas[..] {
            [lo, hi] if lo < hi => Some((lo, hi)),
            _ => None,
        };
        true
    }

    /// Under `inner_loopy` the pieces take two colours (sizes or shapes)
    /// and adjacent pieces differ: over components, an Uncut edge keeps the
    /// colour and a Cut edge switches it. A parity union-find over the Cut
    /// edges between components (and their areas, when the colours are
    /// two areas) finds odd cycles, and decides an Unknown edge between
    /// components already related: Uncut for the same colour, else Cut.
    pub(crate) fn propagate_two_colors(&mut self, num_comp: usize) -> Result<bool, ()> {
        // Node num_comp is the colour of the smaller area.
        let mut parent: Vec<usize> = (0..=num_comp).collect();
        let mut parity = vec![0u8; num_comp + 1];
        fn find(parent: &mut [usize], parity: &mut [u8], x: usize) -> (usize, u8) {
            let mut root = x;
            let mut p = 0;
            while parent[root] != root {
                p ^= parity[root];
                root = parent[root];
            }
            // Compress the path.
            let mut cur = x;
            let mut cp = p;
            while parent[cur] != cur {
                let next = parent[cur];
                let np = cp ^ parity[cur];
                parent[cur] = root;
                parity[cur] = cp;
                cur = next;
                cp = np;
            }
            (root, p)
        }
        let union = |parent: &mut Vec<usize>, parity: &mut Vec<u8>, a: usize, b: usize, d: u8| {
            let (ra, pa) = find(parent, parity, a);
            let (rb, pb) = find(parent, parity, b);
            if ra == rb {
                return pa ^ pb == d;
            }
            parent[ra] = rb;
            parity[ra] = pa ^ pb ^ d;
            true
        };
        if let Some((lo, hi)) = self.two_color_areas {
            for ci in 0..num_comp {
                let sz = self.curr_comp_sz[ci];
                if sz == 0 {
                    continue;
                }
                let (amin, amax) = (
                    self.prop.curr_min_area[ci].max(sz),
                    self.prop.curr_max_area[ci],
                );
                let color = if amax <= lo {
                    Some(0)
                } else if amin >= hi {
                    Some(1)
                } else {
                    None
                };
                if let Some(c) = color {
                    if !union(&mut parent, &mut parity, ci, num_comp, c) {
                        return Err(());
                    }
                }
            }
        }
        let mut unknown = Vec::new();
        for e in 0..self.grid.num_edges() {
            let (a, b) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            let (ca, cb) = (self.curr_comp_id[a], self.curr_comp_id[b]);
            if ca == cb {
                continue;
            }
            match self.edges[e] {
                EdgeState::Cut => {
                    if !union(&mut parent, &mut parity, ca, cb, 1) {
                        return Err(());
                    }
                }
                EdgeState::Unknown => unknown.push((e, ca, cb)),
                EdgeState::Uncut => {}
            }
        }
        let mut progress = false;
        for (e, ca, cb) in unknown {
            let (ra, pa) = find(&mut parent, &mut parity, ca);
            let (rb, pb) = find(&mut parent, &mut parity, cb);
            if ra != rb || self.edges[e] != EdgeState::Unknown {
                continue;
            }
            let s = if pa == pb {
                EdgeState::Uncut
            } else {
                EdgeState::Cut
            };
            if !self.set_edge(e, s) {
                return Err(());
            }
            progress = true;
        }
        Ok(progress)
    }

    /// Cut patterns allowed at interior vertices (four existing cells) under
    /// the boxy rule, as masks over the 16 patterns of the edges north,
    /// south, west and east of the vertex (bits 0 to 3 of a pattern).
    ///
    /// A single Cut never parts anything; an L of two Cuts leaves three
    /// cells of one piece around a fourth of another, no rectangle. A
    /// rectangle touches a vertex from one side only, so the pieces there
    /// are exactly the cells joined around it: a watchtower fixes the
    /// number of Cuts (straight for 2). Bricky drops the cross, loopy (or
    /// inner loopy) the T. Empty without boxy, or with crossbridges.
    pub(crate) fn boxy_vertex_masks(&self) -> Vec<(usize, usize, u16)> {
        if !self.puzzle.rules.boxy || !self.bridges.is_empty() {
            return Vec::new();
        }
        let rules = &self.puzzle.rules;
        let mut watch = vec![0usize; (self.grid.rows + 1) * (self.grid.cols + 1)];
        for clue in &self.puzzle.vertex_clues {
            watch[clue.vertex] = clue.value;
        }
        // Pieces around the vertex for a pattern, 0 if not allowed.
        let pieces = |p: u16| -> usize {
            let (n, s) = (p & 1, p >> 1 & 1);
            match p.count_ones() {
                0 => 1,
                // Straight if N and S are both Cut (or W and E), else an L.
                2 if n == s => 2,
                3 => 3,
                4 => 4,
                _ => 0,
            }
        };
        let mut out = Vec::new();
        for i in 1..self.grid.rows {
            for j in 1..self.grid.cols {
                let inner = self
                    .grid
                    .vertex_cells(i, j)
                    .iter()
                    .all(|c| c.is_some_and(|c| self.grid.cell_exists[c]));
                if !inner {
                    continue;
                }
                let v = watch[self.grid.vertex(i, j)];
                let mut mask = 0u16;
                for p in 0u16..16 {
                    let k = pieces(p);
                    let ok = k > 0
                        && !(rules.bricky && k == 4)
                        && !((rules.loopy || self.inner_loopy) && k == 3)
                        && (v == 0 || v == k);
                    if ok {
                        mask |= 1 << p;
                    }
                }
                out.push((i, j, mask));
            }
        }
        out
    }

    /// Keeps the edges around each vertex of `boxy_vertex_masks` to its
    /// allowed patterns: an edge that has one state in all the patterns
    /// still possible gets it.
    pub(crate) fn propagate_boxy_vertices(&mut self) -> Result<bool, ()> {
        let mut progress = false;
        for k in 0..self.prop.boxy_vertex_masks.len() {
            let (i, j, mask) = self.prop.boxy_vertex_masks[k];
            let [nw, ne, sw, se] = self.grid.vertex_cells(i, j);
            let (nw, ne, sw, se) = (nw.unwrap(), ne.unwrap(), sw.unwrap(), se.unwrap());
            let es = [
                self.grid.edge_between(nw, ne).unwrap(),
                self.grid.edge_between(sw, se).unwrap(),
                self.grid.edge_between(nw, sw).unwrap(),
                self.grid.edge_between(ne, se).unwrap(),
            ];
            let mut live = 0u16;
            for p in 0u16..16 {
                if mask >> p & 1 == 0 {
                    continue;
                }
                let fits = es.iter().enumerate().all(|(b, &e)| match self.edges[e] {
                    EdgeState::Cut => p >> b & 1 == 1,
                    EdgeState::Uncut => p >> b & 1 == 0,
                    EdgeState::Unknown => true,
                });
                if fits {
                    live |= 1 << p;
                }
            }
            if live == 0 {
                return Err(());
            }
            for (b, &e) in es.iter().enumerate() {
                if self.edges[e] != EdgeState::Unknown {
                    continue;
                }
                let (mut cut, mut uncut) = (false, false);
                for p in 0u16..16 {
                    if live >> p & 1 == 1 {
                        if p >> b & 1 == 1 {
                            cut = true;
                        } else {
                            uncut = true;
                        }
                    }
                }
                let s = match (cut, uncut) {
                    (true, false) => EdgeState::Cut,
                    (false, true) => EdgeState::Uncut,
                    _ => continue,
                };
                if !self.set_edge(e, s) {
                    return Err(());
                }
                progress = true;
            }
        }
        Ok(progress)
    }

    pub(crate) fn propagate_bricky_loopy(&mut self) -> Result<bool, ()> {
        let mut progress = false;
        for i in 0..=self.grid.rows {
            for j in 0..=self.grid.cols {
                // The outer border and the boundary of missing cells count as
                // split, as in the game.
                let (cut_count, unk_edges) = self.vertex_split_state(i, j);
                let inner = self
                    .grid
                    .vertex_cells(i, j)
                    .iter()
                    .all(|c| c.is_some_and(|c| self.grid.cell_exists[c]));
                let is_loopy = self.puzzle.rules.loopy || (self.inner_loopy && inner);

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
    use crate::solver::test_helpers::{brute_count, make_solver};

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

    /// Two sizes under size separation, or two shapes under mingle shape:
    /// no T between four cells, but on the border and missing cells still.
    #[test]
    fn inner_loopy_keeps_every_solution() {
        // Two sizes leave few partitions: strips, rings, and none at all.
        let grids = [
            "\
+---+---+---+---+---+---+---+
| _ . 2 . _ . _ . _ . _ . _ |
+---+---+---+---+---+---+---+
",
            "\
+---+---+---+---+
| _ . _ . _ . _ |
+ . +---+---+ . +
| _ |       | 1 |
+ . +       + . +
| _ |       | _ |
+ . +---+---+ . +
| _ . _ . _ . _ |
+---+---+---+---+
",
            "\
+---+---+---+---+---+
| _ . _ . _ . 3 . _ |
+ . +---+---+---+ . +
| _ . _ . _ . _ . _ |
+---+---+---+---+---+
",
            "\
+---+---+---+---+
| _ . _ . _ . _ |
+---+---+---+---+
",
            "\
+---+---+---+---+
| _ . _ . _ . _ |
+ . +---+---+ . +
| _ |       | _ |
+ . +---+---+ . +
| _ . _ . _ . _ |
+---+---+---+---+
",
            "\
+---+---+---+---+
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+---+---+---+---+
",
            "\
+---+---+---+---+
| _ . 2 . _ . _ |
+ . + . + . + . +
| _ . _ . _ . _ |
+ . + . + . + . +
| _ . _ . 3 . _ |
+---+---+---+---+
",
        ];
        let rules = [
            ("size separation\nminimum 2\nmaximum 3", true),
            ("size separation\nminimum 1\nmaximum 2", true),
            ("size separation\nminimum 2\nmaximum 4", false),
            ("mingle shape\nshape bank\n  ##\n\n  ###", true),
            ("mingle shape\nshape bank\n  ##\n\n  ##\n  #.", true),
            ("mingle shape\nshape bank\n  ###\n\n  ##\n  #.", true),
            (
                "mingle shape\nshape bank\n  ##\n\n  ###\n\n  ##\n  #.",
                false,
            ),
        ];
        for grid in grids {
            for (rule, inner) in rules {
                let input = format!("{rule}\n{grid}");
                let expect = brute_count(&input);
                for no_sat in [true, false] {
                    let mut s = make_solver(&input);
                    s.no_sat = no_sat;
                    assert_eq!(s.solve(), expect, "{input}");
                    // A contradiction may stop the solver before.
                    assert!(expect == 0 || s.inner_loopy == inner, "{input}");
                }
            }
        }
    }

    /// Boxy with watchtowers at interior vertices, with bricky and loopy.
    #[test]
    fn boxy_vertices_keep_every_solution() {
        // Watchtowers at the six interior vertices of a 3x4 grid.
        let towers = [
            ("boxy", "!##@$@"),
            ("boxy", "!+@!#$"),
            ("boxy\nbricky", "!@@!@@"),
            ("boxy\nbricky", "@!##!#"),
            ("boxy", "#!+$#@"),
            ("boxy", "$#!#@!"),
            ("boxy", "@$$!+@"),
            ("boxy\nbricky", "!+##+!"),
            ("boxy", "@+++++"),
            ("boxy\nbricky", "+$++++"),
            ("boxy\nloopy", "++#+++"),
            ("boxy\nloopy", "++++++"),
            ("boxy\nminimum 2", "+@++#+"),
            ("boxy", "@++++@"),
        ];
        let mut seen = [0usize; 3];
        for (rule, v) in towers {
            let v: Vec<char> = v.chars().collect();
            let input = format!(
                "{rule}\n+---+---+---+---+\n| _ . _ . _ . _ |\n+ . {} . {} . {} . +\n\
                 | _ . _ . _ . _ |\n+ . {} . {} . {} . +\n| _ . _ . _ . _ |\n+---+---+---+---+\n",
                v[0], v[1], v[2], v[3], v[4], v[5]
            );
            let expect = brute_count(&input);
            seen[expect] += 1;
            let mut s = make_solver(&input);
            s.no_sat = true;
            assert_eq!(s.solve(), expect, "{input}");
        }
        // Cases of every count.
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
    }

    /// Two colours over components: a1 alone and a2-b2 differ, as do a1 and
    /// b1, so b1 and a2-b2 have one colour: b1|b2 is Uncut; were it Cut, the
    /// three would make an odd cycle.
    #[test]
    fn two_colors_follow_parity() {
        let input = "mingle shape\nshape bank\n  ###\n\n  ##\n  #.\n\
                     +---+---+---+\n| _ . _ . _ |\n+ . + . + . +\n| _ . _ . _ |\n\
                     + . + . + . +\n| _ . _ . _ |\n+---+---+---+\n";
        for b1b2 in [EdgeState::Unknown, EdgeState::Cut] {
            let mut s = make_solver(input);
            s.inner_loopy = true;
            let (a1, a2, b1, b2) = (0, 1, 3, 4);
            let e = |s: &Solver, x, y| s.grid.edge_between(x, y).unwrap();
            for (x, y, st) in [
                (a1, a2, EdgeState::Cut),
                (a1, b1, EdgeState::Cut),
                (a2, b2, EdgeState::Uncut),
                (b1, b2, b1b2),
            ] {
                let eid = e(&s, x, y);
                s.edges[eid] = st;
            }
            let num_comp = s.build_components_for_test();
            let r = s.propagate_two_colors(num_comp);
            if b1b2 == EdgeState::Cut {
                assert!(r.is_err());
            } else {
                assert!(r.is_ok());
                assert_eq!(s.edges[e(&s, b1, b2)], EdgeState::Uncut);
            }
        }
    }

    /// Solitude with area clues of two values and size separation: two
    /// sizes, so two colours.
    #[test]
    fn solitude_two_sizes_keep_every_solution() {
        for (grid, unique) in [
            ("| 1 . _ . 3 . _ . 1 . _ . _ . 3 |", true),
            ("| 1 . _ . 3 . _ . _ . 1 . _ . 3 |", false),
            ("| _ . 3 . _ . 1 . _ . 3 . _ . 1 |", true),
            ("| 2 . _ . 2 . _ . 4 . _ . _ . _ |", false),
        ] {
            let input = format!(
                "solitude\nsize separation\n+{}\n{grid}\n+{}\n",
                "---+".repeat(8),
                "---+".repeat(8)
            );
            let expect = brute_count(&input);
            assert!(!unique || expect == 1, "{input}");
            for no_sat in [true, false] {
                let mut s = make_solver(&input);
                s.no_sat = no_sat;
                assert_eq!(s.solve(), expect, "{input}");
                assert!(expect == 0 || s.inner_loopy, "{input}");
            }
        }
    }
}
