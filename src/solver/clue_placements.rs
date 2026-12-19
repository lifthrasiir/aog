use super::Solver;
use crate::polyomino::{self, canonical, Rotation};
use crate::types::*;
use std::collections::HashSet;

/// Placements of the pieces containing individual cell clues.
pub(crate) struct CluePlacements {
    /// `(clue index, piece)`; the piece always contains the clue cell.
    pub placements: Vec<(usize, Piece)>,
    /// `enumerated[i]` is true if every possible piece containing clue `i` is
    /// listed in `placements`.
    pub enumerated: Vec<bool>,
}

/// Counts of piece cells strictly north, south, east and west of `center`.
fn compass_counts(
    pos: impl Fn(CellId) -> (usize, usize),
    cells: &[CellId],
    center: CellId,
) -> [usize; 4] {
    let (cr, cc) = pos(center);
    let mut counts = [0usize; 4];
    for &c in cells {
        let (r, col) = pos(c);
        counts[0] += (r < cr) as usize;
        counts[1] += (r > cr) as usize;
        counts[2] += (col > cc) as usize;
        counts[3] += (col < cc) as usize;
    }
    counts
}

fn compass_spec(compass: &CompassData) -> [Option<usize>; 4] {
    [compass.n, compass.s, compass.e, compass.w]
}

impl Solver {
    const MAX_COMPASS_PLACEMENTS: usize = 2000;
    /// Area clues with more placements than this are left to edge search;
    /// a large area in open space has exponentially many.
    const MAX_AREA_PLACEMENTS: usize = 20_000;

    /// Adjacency over existing cells that does not cross pre-cut edges.
    pub(crate) fn placement_adjacency(&self) -> Vec<Vec<CellId>> {
        let n = self.grid.num_cells();
        let mut adj = vec![Vec::new(); n];
        for (c, list) in adj.iter_mut().enumerate() {
            if !self.grid.cell_exists[c] {
                continue;
            }
            for eid in self.grid.cell_edges(c).into_iter().flatten() {
                if self.is_pre_cut[eid] {
                    continue;
                }
                let (c1, c2) = self.grid.edge_cells(eid);
                let other = if c1 == c { c2 } else { c1 };
                if self.grid.cell_exists[other] {
                    list.push(other);
                }
            }
        }
        adj
    }

    /// Redelmeier enumeration of connected cell sets containing `start` and
    /// avoiding `blocked`; each set is visited exactly once. `visit` receives
    /// the current cells and returns `(record, extend)`.
    pub(crate) fn enumerate_connected(
        adj: &[Vec<CellId>],
        start: CellId,
        blocked: &[bool],
        visit: &mut dyn FnMut(&[CellId]) -> (bool, bool),
        results: &mut Vec<Vec<CellId>>,
    ) {
        fn rec(
            adj: &[Vec<CellId>],
            blocked: &[bool],
            seen: &mut [bool],
            cur: &mut Vec<CellId>,
            mut untried: Vec<CellId>,
            visit: &mut dyn FnMut(&[CellId]) -> (bool, bool),
            results: &mut Vec<Vec<CellId>>,
        ) {
            let (record, extend) = visit(cur);
            if record {
                let mut r = cur.clone();
                r.sort_unstable();
                results.push(r);
            }
            if !extend {
                return;
            }
            let mut added = Vec::new();
            while let Some(v) = untried.pop() {
                cur.push(v);
                let mut next = untried.clone();
                added.clear();
                for &nb in &adj[v] {
                    if !seen[nb] && !blocked[nb] {
                        seen[nb] = true;
                        next.push(nb);
                        added.push(nb);
                    }
                }
                let mine = std::mem::take(&mut added);
                rec(adj, blocked, seen, cur, next, visit, results);
                for &a in &mine {
                    seen[a] = false;
                }
                added = mine;
                cur.pop();
            }
        }

        let mut seen = vec![false; adj.len()];
        seen[start] = true;
        let mut untried = Vec::new();
        for &nb in &adj[start] {
            if !blocked[nb] && !seen[nb] {
                seen[nb] = true;
                untried.push(nb);
            }
        }
        let mut cur = vec![start];
        rec(adj, blocked, &mut seen, &mut cur, untried, visit, results);
    }

    pub(crate) fn shape_of(&self, cells: &[CellId]) -> Shape {
        let sc: Vec<(i32, i32)> = cells
            .iter()
            .map(|&c| {
                let (r, col) = self.grid.cell_pos(c);
                (r as i32, col as i32)
            })
            .collect();
        canonical(&polyomino::make_shape(&sc))
    }

    /// Whether a piece with `cells` (containing clue `own`) is consistent with
    /// every cell clue inside it, as far as the piece alone decides.
    fn piece_consistent_with_clues(
        &self,
        cells: &[CellId],
        shape: &Shape,
        own: usize,
        clue_at: &[Option<usize>],
    ) -> bool {
        // Global per-piece rules decided by the piece alone.
        if cells.len() < self.eff_min_area || cells.len() > self.eff_max_area {
            return false;
        }
        let rules = &self.puzzle.rules;
        if rules.boxy || rules.non_boxy {
            let rect = polyomino::is_rectangular_shape(shape);
            if (rules.boxy && !rect) || (rules.non_boxy && rect) {
                return false;
            }
        }
        let mut rose_seen = 0u64;
        for &c in cells {
            let Some(j) = clue_at[c] else { continue };
            if j != own && self.puzzle.rules.solitude {
                return false;
            }
            match &self.puzzle.cell_clues[j] {
                CellClue::Area { value, .. } => {
                    if *value != cells.len() {
                        return false;
                    }
                }
                CellClue::Polyomino { shape: s, .. } => {
                    if j != own && canonical(s) != *shape {
                        return false;
                    }
                }
                CellClue::Compass { cell, compass } => {
                    let counts = compass_counts(|x| self.grid.cell_pos(x), cells, *cell);
                    if compass_spec(compass)
                        .iter()
                        .zip(counts)
                        .any(|(spec, got)| spec.is_some_and(|v| v != got))
                    {
                        return false;
                    }
                }
                CellClue::Rose { symbol, .. } => {
                    let bit = 1u64 << (*symbol % 64);
                    if rose_seen & bit != 0 {
                        return false;
                    }
                    rose_seen |= bit;
                }
                CellClue::Palisade { .. } | CellClue::Replica { .. } => {}
                CellClue::Balance { .. }
                | CellClue::Anchor { .. }
                | CellClue::Calipers { .. }
                | CellClue::AreaAffinity { .. }
                | CellClue::PolyAffinity { .. }
                | CellClue::Balloon { .. } => {}
            }
        }
        if !self.piece_ll_ok(cells) {
            return false;
        }
        // Rose window: every piece holds exactly one cell of each symbol.
        rose_seen == u64::from(self.rose_bits_all)
    }

    /// Enumerate the pieces containing each area, polyomino and (sufficiently
    /// constrained) compass clue.
    ///
    /// A piece may contain other clue cells as long as it is consistent with
    /// them (and the puzzle is not solitude).
    pub(crate) fn generate_clue_placements(&self) -> CluePlacements {
        self.generate_clue_placements_with(None)
    }

    /// Like `generate_clue_placements`; with `compass_cap`, every compass
    /// clue is enumerated (however loose) unless it exceeds the cap.
    pub(crate) fn generate_clue_placements_with(
        &self,
        compass_cap: Option<usize>,
    ) -> CluePlacements {
        let cap = compass_cap.unwrap_or(Self::MAX_COMPASS_PLACEMENTS);
        let mut placements = Vec::new();
        let n = self.grid.num_cells();
        let num_clues = self.puzzle.cell_clues.len();
        let mut enumerated = vec![false; num_clues];
        let mut clue_at = vec![None; n];
        for (i, clue) in self.puzzle.cell_clues.iter().enumerate() {
            clue_at[clue.cell()] = Some(i);
        }
        let adj = self.placement_adjacency();
        let max_sz = self.eff_max_area.min(self.total_cells);

        // Cells that a piece for clue `own` of known `area` (if any) can never contain.
        let blocked_for = |own: usize, area: Option<usize>| -> Vec<bool> {
            (0..n)
                .map(|c| match clue_at[c] {
                    None => false,
                    Some(j) if j == own => false,
                    Some(_) if self.puzzle.rules.solitude => true,
                    Some(j) => match (&self.puzzle.cell_clues[j], area) {
                        (CellClue::Area { value, .. }, Some(a)) => *value != a,
                        (CellClue::Polyomino { shape, .. }, Some(a)) => shape.cells.len() != a,
                        _ => false,
                    },
                })
                .collect()
        };

        for (clue_idx, clue) in self.puzzle.cell_clues.iter().enumerate() {
            let start_cell = clue.cell();
            match clue {
                CellClue::Area { value, .. } => {
                    let value = *value;
                    let blocked = blocked_for(clue_idx, Some(value));
                    let mut results = Vec::new();
                    let mut found = 0usize;
                    let mut visits = 0usize;
                    let mut truncated = false;
                    let visit_budget = Self::MAX_AREA_PLACEMENTS.saturating_mul(20);
                    Self::enumerate_connected(
                        &adj,
                        start_cell,
                        &blocked,
                        &mut |cur| {
                            visits += 1;
                            if visits > visit_budget || (visits & 0x3ff == 0 && self.halted()) {
                                truncated = true;
                            }
                            if truncated {
                                return (false, false);
                            }
                            let record = cur.len() == value;
                            found += record as usize;
                            if found > Self::MAX_AREA_PLACEMENTS {
                                truncated = true;
                                return (false, false);
                            }
                            (record, cur.len() < value)
                        },
                        &mut results,
                    );
                    if truncated {
                        continue;
                    }
                    enumerated[clue_idx] = true;
                    for cells in results {
                        let shape = self.shape_of(&cells);
                        if self.piece_consistent_with_clues(&cells, &shape, clue_idx, &clue_at) {
                            placements.push((
                                clue_idx,
                                Piece {
                                    cells,
                                    area: value,
                                    canonical: shape,
                                },
                            ));
                        }
                    }
                }
                CellClue::Polyomino { shape, .. } => {
                    enumerated[clue_idx] = true;
                    let blocked = blocked_for(clue_idx, Some(shape.cells.len()));
                    let (cr, cc) = self.grid.cell_pos(start_cell);
                    let canon = canonical(shape);
                    let mut transforms = Vec::new();
                    let mut seen = HashSet::new();
                    for rot in Rotation::all() {
                        for flip in [false, true] {
                            let mut t: Vec<(isize, isize)> = shape
                                .cells
                                .iter()
                                .map(|&(r, c)| {
                                    let (nr, nc) = rot.transform(r, c);
                                    if flip {
                                        (nr as isize, -nc as isize)
                                    } else {
                                        (nr as isize, nc as isize)
                                    }
                                })
                                .collect();
                            let minr = t.iter().map(|&(r, _)| r).min().unwrap();
                            let minc = t.iter().map(|&(_, c)| c).min().unwrap();
                            for p in &mut t {
                                p.0 -= minr;
                                p.1 -= minc;
                            }
                            t.sort();
                            if seen.insert(t.clone()) {
                                transforms.push(t);
                            }
                        }
                    }
                    for transform in transforms {
                        for &(tdr, tdc) in &transform {
                            let sr = cr as isize - tdr;
                            let sc = cc as isize - tdc;
                            let mut cells = Vec::new();
                            let mut ok = true;
                            for &(dr, dc) in &transform {
                                let nr = sr + dr;
                                let nc = sc + dc;
                                if nr < 0
                                    || nr >= self.grid.rows as isize
                                    || nc < 0
                                    || nc >= self.grid.cols as isize
                                {
                                    ok = false;
                                    break;
                                }
                                let cid = self.grid.cell_id(nr as usize, nc as usize);
                                if !self.grid.cell_exists[cid] || blocked[cid] {
                                    ok = false;
                                    break;
                                }
                                cells.push(cid);
                            }
                            if !ok {
                                continue;
                            }
                            cells.sort();
                            if self.piece_consistent_with_clues(&cells, &canon, clue_idx, &clue_at)
                            {
                                placements.push((
                                    clue_idx,
                                    Piece {
                                        cells,
                                        area: shape.cells.len(),
                                        canonical: canon.clone(),
                                    },
                                ));
                            }
                        }
                    }
                }
                CellClue::Compass { compass, .. } => {
                    // Only include compass clues that are constraining enough
                    // for placement enumeration. Loosely constrained clues
                    // (1-2 specified directions without forcing a line shape)
                    // generate too many placements and are better handled
                    // by the edge-based search with propagation.
                    let spec = compass_spec(compass);
                    let spec_count = spec.iter().filter(|x| x.is_some()).count();
                    let forces_strip = (compass.e == Some(0) && compass.w == Some(0))
                        || (compass.n == Some(0) && compass.s == Some(0));
                    if compass_cap.is_none() && spec_count < 3 && !forces_strip {
                        continue;
                    }
                    let blocked = blocked_for(clue_idx, None);
                    let mut results = Vec::new();
                    let mut truncated = false;
                    let mut found = 0usize;
                    // Loose compasses can visit far more sets than they match.
                    let mut visits = 0usize;
                    let visit_budget = cap.saturating_mul(50);
                    Self::enumerate_connected(
                        &adj,
                        start_cell,
                        &blocked,
                        &mut |cur| {
                            visits += 1;
                            if visits > visit_budget {
                                truncated = true;
                            }
                            if truncated {
                                return (false, false);
                            }
                            // Counts only grow, so an exceeded direction is final.
                            let counts = compass_counts(|x| self.grid.cell_pos(x), cur, start_cell);
                            let mut exact = true;
                            for (s, got) in spec.iter().zip(counts) {
                                if let Some(v) = *s {
                                    if got > v {
                                        return (false, false);
                                    }
                                    exact &= got == v;
                                }
                            }
                            if exact {
                                found += 1;
                                if found > cap {
                                    truncated = true;
                                    return (false, false);
                                }
                            }
                            (exact, cur.len() < max_sz)
                        },
                        &mut results,
                    );
                    if truncated {
                        tracing::info!(
                            cell = ?self.grid.cell_pos(start_cell),
                            placements = results.len(),
                            "compass clue: too many placements, skipping"
                        );
                        if compass_cap.is_some() {
                            // The caller needs every clue enumerated.
                            break;
                        }
                        continue;
                    }
                    enumerated[clue_idx] = true;
                    for cells in results {
                        let shape = self.shape_of(&cells);
                        if self.piece_consistent_with_clues(&cells, &shape, clue_idx, &clue_at) {
                            placements.push((
                                clue_idx,
                                Piece {
                                    area: cells.len(),
                                    cells,
                                    canonical: shape,
                                },
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
        CluePlacements {
            placements,
            enumerated,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::test_helpers::make_solver;

    #[test]
    fn area_placements_are_capped() {
        // A 13-cell piece through the corner of an empty 6x6 grid has far
        // more placements than the cap; the clue is left to edge search.
        let mut s = make_solver(
            "\
+---+---+---+---+---+---+
|13 . _ . _ . _ . _ . _ |
+ . + . + . + . + . + . +
| _ . _ . _ . _ . _ . _ |
+ . + . + . + . + . + . +
| _ . _ . _ . _ . _ . _ |
+ . + . + . + . + . + . +
| _ . _ . _ . _ . _ . _ |
+ . + . + . + . + . + . +
| _ . _ . _ . _ . _ . _ |
+ . + . + . + . + . + . +
| _ . _ . _ . _ . _ . _ |
+---+---+---+---+---+---+
",
        );
        s.total_cells = s.grid.total_existing_cells();
        s.compute_area_bounds();
        let cp = s.generate_clue_placements();

        assert!(!cp.enumerated[0]);
        assert!(cp.placements.is_empty());
    }
}
