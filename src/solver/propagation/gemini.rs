//! Gemini classes: cells joined by gemini edges lie in congruent pieces.
//!
//! Once one piece of a class is sealed its shape is known, and every other
//! seed's component must grow into a placement of exactly that shape. The
//! placements consistent with the current edges are enumerated: none means
//! a contradiction, and edges inside (or on the boundary of) all of them are
//! forced Uncut (or Cut). This turns a closed gemini piece into the
//! equivalent of a polyomino clue on its partners.
//!
//! Replica clues of one letter form such a class too, with translations
//! only, and their placements may not hold a replica clue of another letter.
//! While no piece of a replica class is sealed but its area is small, every
//! fixed polyomino of that area is tried as the common shape: one that some
//! seed cannot be placed with is out, and edges all placements of the
//! remaining shapes agree on are forced.

use super::super::Solver;
use crate::polyomino;
use crate::types::*;

/// Shapes larger than this are not placed (each check costs 8 x area
/// placements of area cells).
const MAX_PLACED_AREA: usize = 400;

/// Unsealed replica classes try every fixed polyomino up to this area.
const MAX_FIXED_AREA: usize = 6;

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

    /// The replica letter of cell `c`, if it holds one.
    pub(crate) fn replica_letter(&self, c: CellId) -> Option<u8> {
        self.cell_clues_indexed[c]
            .iter()
            .find_map(|&i| match self.puzzle.cell_clues[i] {
                CellClue::Replica { letter, .. } => Some(letter),
                _ => None,
            })
    }

    /// Cells holding replica clues, by letter, for letters on two or more.
    pub(crate) fn replica_classes(&self) -> Vec<(u8, Vec<CellId>)> {
        let mut classes: std::collections::BTreeMap<u8, Vec<CellId>> = Default::default();
        for c in 0..self.grid.num_cells() {
            if let Some(l) = self.replica_letter(c) {
                classes.entry(l).or_default().push(c);
            }
        }
        classes.into_iter().filter(|(_, v)| v.len() >= 2).collect()
    }

    /// See the module documentation. Requires fresh components.
    pub(crate) fn propagate_gemini_shapes(&mut self) -> Result<bool, ()> {
        let mut forced: Vec<(EdgeId, EdgeState)> = Vec::new();
        for k in 0..self.prop.gemini_classes.len() {
            let seeds = std::mem::take(&mut self.prop.gemini_classes[k]);
            let r = self.gemini_class_forced(&seeds, None, &mut forced);
            self.prop.gemini_classes[k] = seeds;
            r?;
        }
        for k in 0..self.prop.replica_classes.len() {
            let (letter, seeds) = std::mem::take(&mut self.prop.replica_classes[k]);
            let r = if seeds.iter().any(|&c| self.is_sealed(self.curr_comp_id[c])) {
                self.gemini_class_forced(&seeds, Some(letter), &mut forced)
            } else {
                self.replica_shapes_forced(letter, &seeds, &mut forced)
            };
            self.prop.replica_classes[k] = (letter, seeds);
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

    /// `replica`: the class of that replica letter (translations only).
    fn gemini_class_forced(
        &self,
        seeds: &[CellId],
        replica: Option<u8>,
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
        // Shapes compare up to rotation and reflection, or up to translation.
        let key = |cells: &[(i32, i32)]| {
            let shape = polyomino::make_shape(cells);
            if replica.is_some() {
                let mut v = shape.cells.clone();
                v.sort_unstable();
                v
            } else {
                polyomino::canonical(&shape).cells
            }
        };
        let orients = if replica.is_some() {
            vec![tcells.clone()]
        } else {
            polyomino::orientations(&tcells)
        };
        let canon = key(&tcells);

        let mut done: Vec<usize> = vec![template];
        for &ci in &comps {
            if done.contains(&ci) {
                continue;
            }
            done.push(ci);
            if self.is_sealed(ci) {
                let cells: Vec<(i32, i32)> = self.comp_cells[ci].iter().map(|&c| pos(c)).collect();
                if key(&cells) != canon {
                    return Err(());
                }
                continue;
            }
            if self.curr_comp_sz[ci] > tsz || self.curr_target_area[ci].is_some_and(|t| t != tsz) {
                return Err(());
            }
            self.gemini_place(ci, &orients, replica, forced)?;
        }
        Ok(())
    }

    /// The unsealed replica class `letter` (see the module documentation).
    fn replica_shapes_forced(
        &mut self,
        letter: u8,
        seeds: &[CellId],
        forced: &mut Vec<(EdgeId, EdgeState)>,
    ) -> Result<(), ()> {
        // Areas every seed's piece allows.
        let (mut lo, mut hi) = (self.eff_min_area, self.eff_max_area);
        for &s in seeds {
            let ci = self.curr_comp_id[s];
            lo = lo
                .max(self.curr_comp_sz[ci])
                .max(self.prop.curr_min_area[ci]);
            hi = hi.min(self.prop.curr_max_area[ci]);
            if let Some(t) = self.curr_target_area[ci] {
                (lo, hi) = (lo.max(t), hi.min(t));
            }
        }
        if lo > hi {
            return Err(());
        }
        if hi > MAX_FIXED_AREA {
            return Ok(());
        }
        while self.prop.fixed_polyominoes.len() <= hi {
            let a = self.prop.fixed_polyominoes.len();
            let fixed = polyomino::enumerate_free_polyominoes(a)
                .iter()
                .flat_map(|sh| polyomino::orientations(&sh.cells))
                .collect();
            self.prop.fixed_polyominoes.push(fixed);
        }
        let n = self.grid.num_cells();
        let ne = self.grid.num_edges();
        let (rows, cols) = (self.grid.rows as i32, self.grid.cols as i32);
        let mut in_p = vec![false; n];
        let mut comp_count: Vec<usize> = vec![0; self.curr_comp_sz.len()];
        // Per seed: placements of surviving shapes, and how many of them
        // have each edge inside or on the boundary.
        let mut count = vec![0u32; seeds.len()];
        let mut inside = vec![vec![0u32; ne]; seeds.len()];
        let mut boundary = vec![vec![0u32; ne]; seeds.len()];
        let mut placements: Vec<Vec<Vec<CellId>>> = vec![Vec::new(); seeds.len()];
        let mut cells: Vec<CellId> = Vec::new();
        for area in lo..=hi {
            for shape in &self.prop.fixed_polyominoes[area] {
                for p in placements.iter_mut() {
                    p.clear();
                }
                let mut alive = true;
                for (k, &seed) in seeds.iter().enumerate() {
                    let (sr, sc) = {
                        let (r, c) = self.grid.cell_pos(seed);
                        (r as i32, c as i32)
                    };
                    'place: for &(pr, pc) in shape {
                        let (dr, dc) = (sr - pr, sc - pc);
                        cells.clear();
                        for &(r, c) in shape {
                            let (r, c) = (r + dr, c + dc);
                            if r < 0 || c < 0 || r >= rows || c >= cols {
                                continue 'place;
                            }
                            let id = self.grid.cell_id(r as usize, c as usize);
                            if !self.grid.cell_exists[id]
                                || self.replica_letter(id).is_some_and(|l| l != letter)
                            {
                                continue 'place;
                            }
                            cells.push(id);
                        }
                        for &c in &cells {
                            in_p[c] = true;
                        }
                        let ok = self.gemini_placement_ok(&cells, &in_p, &mut comp_count);
                        for &c in &cells {
                            in_p[c] = false;
                        }
                        if ok {
                            placements[k].push(cells.clone());
                        }
                    }
                    if placements[k].is_empty() {
                        alive = false;
                        break;
                    }
                }
                if !alive {
                    continue;
                }
                for (k, ps) in placements.iter().enumerate() {
                    for cells in ps {
                        count[k] += 1;
                        for &c in cells {
                            in_p[c] = true;
                        }
                        for &c in cells {
                            for e in self.grid.cell_edges(c).into_iter().flatten() {
                                let (a, b) = self.grid.edge_cells(e);
                                let o = if a == c { b } else { a };
                                if !self.grid.cell_exists[o] {
                                    continue;
                                }
                                if !in_p[o] {
                                    boundary[k][e] += 1;
                                } else if c < o {
                                    inside[k][e] += 1;
                                }
                            }
                        }
                        for &c in cells {
                            in_p[c] = false;
                        }
                    }
                }
            }
        }
        for k in 0..seeds.len() {
            if count[k] == 0 {
                return Err(());
            }
            for e in 0..ne {
                if self.edges[e] != EdgeState::Unknown {
                    continue;
                }
                if inside[k][e] == count[k] {
                    forced.push((e, EdgeState::Uncut));
                } else if boundary[k][e] == count[k] {
                    forced.push((e, EdgeState::Cut));
                }
            }
        }
        Ok(())
    }

    /// Placements of the shape (`orients`) holding growing component `ci`:
    /// none is a contradiction; edges every placement agrees on are pushed.
    fn gemini_place(
        &self,
        ci: usize,
        orients: &[Vec<(i32, i32)>],
        replica: Option<u8>,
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
                    if replica.is_some()
                        && self.replica_letter(id).is_some_and(|l| Some(l) != replica)
                    {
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

    #[test]
    fn replica_class_tries_every_fixed_shape() {
        // The column a1-c1 admits only a vertical I tromino as the A shape,
        // so a4's piece is {a4, b4, c4}; nothing is sealed yet.
        let mut s = make_solver(
            "\
precision 3

+---+---+---+---+
|[A]| _ . _ .[A]|
+ . + . + . + . +
| _ | _ . _ . _ |
+ . + . + . + . +
| _ | _ . _ . _ |
+---+---+---+---+
",
        );
        s.total_cells = s.grid.total_existing_cells();
        s.compute_area_bounds();
        s.in_probing = true;
        assert!(s.propagate().is_ok());
        assert_eq!(s.edges[s.grid.h_edge(0, 3)], EdgeState::Uncut);
        assert_eq!(s.edges[s.grid.h_edge(1, 3)], EdgeState::Uncut);
        for r in 0..3 {
            assert_eq!(s.edges[s.grid.v_edge(r, 2)], EdgeState::Cut);
        }
    }
}
