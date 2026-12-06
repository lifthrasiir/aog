//! Gemini classes: cells joined by gemini edges lie in congruent pieces.
//!
//! Once one piece of a class is sealed its shape is known, and every other
//! seed's component must grow into a placement of exactly that shape. The
//! placements consistent with the current edges are enumerated: none means
//! a contradiction, and edges inside (or on the boundary of) all of them are
//! forced Uncut (or Cut). This turns a closed gemini piece into the
//! equivalent of a polyomino clue on its partners.

use super::super::Solver;
use crate::polyomino;
use crate::types::*;

/// Shapes larger than this are not placed (each check costs 8 x area
/// placements of area cells).
const MAX_PLACED_AREA: usize = 400;

impl Solver {
    /// Classes of at least two cells joined by gemini edges between existing
    /// cells, each sorted, in order of their smallest cell.
    pub(crate) fn gemini_classes(&self) -> Vec<Vec<CellId>> {
        let n = self.grid.num_cells();
        let mut root: Vec<usize> = (0..n).collect();
        fn find(root: &mut [usize], mut c: usize) -> usize {
            while root[c] != c {
                root[c] = root[root[c]];
                c = root[c];
            }
            c
        }
        let mut seeded = vec![false; n];
        for clue in &self.puzzle.edge_clues {
            if !matches!(clue.kind, EdgeClueKind::Gemini) {
                continue;
            }
            let (a, b) = self.grid.edge_cells(clue.edge);
            if self.grid.cell_exists[a] && self.grid.cell_exists[b] {
                let (ra, rb) = (find(&mut root, a), find(&mut root, b));
                root[ra] = rb;
                seeded[a] = true;
                seeded[b] = true;
            }
        }
        let mut classes: std::collections::BTreeMap<usize, Vec<usize>> = Default::default();
        for c in (0..n).filter(|&c| seeded[c]) {
            classes.entry(find(&mut root, c)).or_default().push(c);
        }
        let mut out: Vec<Vec<CellId>> = classes.into_values().collect();
        out.sort();
        out
    }

    /// See the module documentation. Requires fresh components.
    pub(crate) fn propagate_gemini_shapes(&mut self) -> Result<bool, ()> {
        let mut forced: Vec<(EdgeId, EdgeState)> = Vec::new();
        for k in 0..self.prop.gemini_classes.len() {
            let seeds = std::mem::take(&mut self.prop.gemini_classes[k]);
            let r = self.gemini_class_forced(&seeds, &mut forced);
            self.prop.gemini_classes[k] = seeds;
            r?;
        }
        let mut progress = false;
        for (e, s) in forced {
            if self.edges[e] == s {
                continue;
            }
            if !self.set_edge(e, s) {
                return Err(());
            }
            tracing::debug!(edge = e, state = ?s, "gemini_shapes forced");
            progress = true;
        }
        Ok(progress)
    }

    fn gemini_class_forced(
        &self,
        seeds: &[CellId],
        forced: &mut Vec<(EdgeId, EdgeState)>,
    ) -> Result<(), ()> {
        let comps: Vec<usize> = seeds.iter().map(|&s| self.curr_comp_id[s]).collect();
        let Some(&template) = comps.iter().find(|&&ci| self.is_sealed(ci)) else {
            return Ok(());
        };
        let tsz = self.curr_comp_sz[template];
        if tsz > MAX_PLACED_AREA {
            return Ok(());
        }
        let pos = |c: CellId| {
            let (r, col) = self.grid.cell_pos(c);
            (r as i32, col as i32)
        };
        let tcells: Vec<(i32, i32)> = self.comp_cells[template].iter().map(|&c| pos(c)).collect();
        let orients = polyomino::orientations(&tcells);
        let canon = polyomino::canonical(&polyomino::make_shape(&tcells));

        let mut done: Vec<usize> = vec![template];
        for &ci in &comps {
            if done.contains(&ci) {
                continue;
            }
            done.push(ci);
            if self.is_sealed(ci) {
                let cells: Vec<(i32, i32)> = self.comp_cells[ci].iter().map(|&c| pos(c)).collect();
                if polyomino::canonical(&polyomino::make_shape(&cells)) != canon {
                    return Err(());
                }
                continue;
            }
            if self.curr_comp_sz[ci] > tsz || self.curr_target_area[ci].is_some_and(|t| t != tsz) {
                return Err(());
            }
            self.gemini_place(ci, &orients, forced)?;
        }
        Ok(())
    }

    /// Placements of the shape (`orients`) holding growing component `ci`:
    /// none is a contradiction; edges every placement agrees on are pushed.
    fn gemini_place(
        &self,
        ci: usize,
        orients: &[Vec<(i32, i32)>],
        forced: &mut Vec<(EdgeId, EdgeState)>,
    ) -> Result<(), ()> {
        let (rows, cols) = (self.grid.rows as i32, self.grid.cols as i32);
        let n = self.grid.num_cells();
        let ne = self.grid.num_edges();
        let anchor = self.comp_cells[ci][0];
        let (ar, ac) = {
            let (r, c) = self.grid.cell_pos(anchor);
            (r as i32, c as i32)
        };
        let mut in_p = vec![false; n];
        let mut comp_count: Vec<usize> = vec![0; self.curr_comp_sz.len()];
        let mut inside = vec![0u32; ne];
        let mut boundary = vec![0u32; ne];
        let mut count = 0u32;
        let mut seen: Vec<Vec<CellId>> = Vec::new();
        let mut cells: Vec<CellId> = Vec::new();
        for o in orients {
            'place: for &(pr, pc) in o {
                // Map cell (pr, pc) of the orientation onto the anchor.
                let (dr, dc) = (ar - pr, ac - pc);
                cells.clear();
                for &(r, c) in o {
                    let (r, c) = (r + dr, c + dc);
                    if r < 0 || c < 0 || r >= rows || c >= cols {
                        continue 'place;
                    }
                    let id = self.grid.cell_id(r as usize, c as usize);
                    if !self.grid.cell_exists[id] {
                        continue 'place;
                    }
                    cells.push(id);
                }
                cells.sort_unstable();
                if seen.contains(&cells) {
                    continue;
                }
                seen.push(cells.clone());
                for &c in &cells {
                    in_p[c] = true;
                }
                let ok = self.gemini_placement_ok(&cells, &in_p, &mut comp_count);
                if ok {
                    count += 1;
                    for &c in &cells {
                        for e in self.grid.cell_edges(c).into_iter().flatten() {
                            let (a, b) = self.grid.edge_cells(e);
                            let o = if a == c { b } else { a };
                            if !self.grid.cell_exists[o] {
                                continue;
                            }
                            if !in_p[o] {
                                boundary[e] += 1;
                            } else if c < o {
                                inside[e] += 1;
                            }
                        }
                    }
                }
                for &c in &cells {
                    in_p[c] = false;
                }
            }
        }
        if count == 0 {
            return Err(());
        }
        for e in 0..ne {
            if self.edges[e] != EdgeState::Unknown {
                continue;
            }
            if inside[e] == count {
                forced.push((e, EdgeState::Uncut));
            } else if boundary[e] == count {
                forced.push((e, EdgeState::Cut));
            }
        }
        Ok(())
    }

    /// Whether the cell set (`cells`, marked in `in_p`) can be a final piece
    /// under the current edges: no Cut edge inside, no Uncut edge leaving,
    /// whole components only, and the area and solitude clues of those
    /// components agree. `comp_count` is a zeroed scratch buffer, left zeroed.
    fn gemini_placement_ok(
        &self,
        cells: &[CellId],
        in_p: &[bool],
        comp_count: &mut [usize],
    ) -> bool {
        let area = cells.len();
        let mut ok = true;
        'cells: for &c in cells {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if !self.grid.cell_exists[o] {
                    continue;
                }
                let bad = if in_p[o] {
                    self.edges[e] == EdgeState::Cut
                } else {
                    self.edges[e] == EdgeState::Uncut
                };
                if bad {
                    ok = false;
                    break 'cells;
                }
            }
        }
        let mut clue_cells = 0usize;
        for &c in cells {
            let k = self.curr_comp_id[c];
            comp_count[k] += 1;
            if comp_count[k] == 1 {
                if self.curr_target_area[k].is_some_and(|t| t != area) {
                    ok = false;
                }
                if self.puzzle.rules.solitude {
                    clue_cells += self.prop.comp_clue_cells[k];
                }
            }
        }
        for &c in cells {
            let k = self.curr_comp_id[c];
            if comp_count[k] != 0 {
                // Uncut edges leaving the set are rejected above, so every
                // component met lies wholly inside; checked anyway for
                // components whose cells are joined through other means.
                if comp_count[k] != self.curr_comp_sz[k] {
                    ok = false;
                }
                comp_count[k] = 0;
            }
        }
        if self.puzzle.rules.solitude && clue_cells != 1 {
            ok = false;
        }
        ok
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::test_helpers::make_solver;
    use crate::types::*;

    #[test]
    fn sealed_gemini_piece_places_its_partner() {
        // {a1, a2, b1} is an L tromino; a3's piece must be one too, and the
        // only L holding a3 is {a3, a4, b3}, not the straight {a3, a4, a5}.
        let mut s = make_solver(
            "\
+---+---+---+---+---+
| 3 . _ g _ . _ . _ |
+ . +---+ . +---+---+
| _ |   | _ |
+---+   +---+
",
        );
        s.total_cells = s.grid.total_existing_cells();
        s.compute_area_bounds();
        // Close the L, and propagate without probing (which finds this by
        // trying both shapes).
        assert!(s.set_edge(s.grid.v_edge(0, 0), EdgeState::Uncut));
        assert!(s.set_edge(s.grid.h_edge(0, 0), EdgeState::Uncut));
        s.in_probing = true;
        assert!(s.propagate().is_ok());
        assert_eq!(s.edges[s.grid.v_edge(0, 2)], EdgeState::Uncut);
        assert_eq!(s.edges[s.grid.h_edge(0, 2)], EdgeState::Uncut);
        assert_eq!(s.edges[s.grid.v_edge(0, 3)], EdgeState::Cut);
    }
}
