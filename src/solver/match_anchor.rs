//! Match (all pieces congruent) by anchored enumeration.
//!
//! Every partition has exactly one piece containing the first existing cell.
//! Enumerate that piece (Redelmeier, pruned by clues inside it), then tile the
//! remaining cells with congruent copies, always covering the first free cell.
//! Each partition is generated exactly once, so solution counts are exact.

use super::Solver;
use crate::polyomino::{self, Rotation};
use crate::types::*;

/// Enumeration nodes allowed before giving up (only while nothing is found).
const VISIT_BUDGET: usize = 5_000_000;

struct Tiler {
    /// Placements of the shape as offsets from its first cell in reading order.
    transforms: Vec<Vec<(i32, i32)>>,
    free: Vec<bool>,
    owner: Vec<usize>,
    pieces: Vec<Vec<CellId>>,
}

impl Solver {
    /// Search all partitions into congruent pieces of `area` cells. Returns
    /// false when the search gave up before finding anything (the caller
    /// should fall back to another method), true when it was exhaustive or
    /// found solutions.
    pub(crate) fn solve_match_anchored(&mut self, area: usize) -> bool {
        let n = self.grid.num_cells();
        let Some(first) = (0..n).find(|&c| self.grid.cell_exists[c]) else {
            return true;
        };
        let adj = self.placement_adjacency();
        let blocked: Vec<bool> = (0..n)
            .map(|c| !self.grid.cell_exists[c] || !self.cell_fits_area(c, area))
            .collect();
        if blocked[first] {
            return true;
        }
        let mut visits = 0usize;
        let mut gave_up = false;
        let mut results = Vec::new();
        Self::enumerate_connected(
            &adj,
            first,
            &blocked,
            &mut |cur| {
                visits += 1;
                if visits > VISIT_BUDGET && self.solution_count == 0 {
                    gave_up = true;
                }
                if gave_up || self.solution_count >= 2 || !self.rose_cells_distinct(cur) {
                    return (false, false);
                }
                if cur.len() == area {
                    self.tile_with_copies_of(cur);
                    return (false, false);
                }
                (false, true)
            },
            &mut results,
        );
        tracing::info!(area, visits, gave_up, "match: anchored enumeration");
        !gave_up
    }

    /// Whether cell `c` may lie in a piece of `area` cells (area clues).
    pub(crate) fn cell_fits_area(&self, c: CellId, area: usize) -> bool {
        self.cell_clues_indexed[c]
            .iter()
            .all(|&i| match &self.puzzle.cell_clues[i] {
                CellClue::Area { value, .. } => *value == area,
                CellClue::Polyomino { shape, .. } => shape.cells.len() == area,
                _ => true,
            })
    }

    /// No rose symbol appears twice among `cells`.
    pub(crate) fn rose_cells_distinct(&self, cells: &[CellId]) -> bool {
        let mut seen = 0u8;
        for &c in cells {
            let s = self.cell_rose_sym[c];
            if s != u8::MAX {
                if seen & (1 << s) != 0 {
                    return false;
                }
                seen |= 1 << s;
            }
        }
        true
    }

    /// Whether `cells` can be one piece given the decided edges: no Cut edge
    /// inside it and no Uncut edge leaving it.
    pub(crate) fn piece_fits_edges(
        &self,
        cells: &[CellId],
        inside: &dyn Fn(CellId) -> bool,
    ) -> bool {
        for &c in cells {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                let o_in = self.grid.cell_exists[o] && inside(o);
                match self.edges[e] {
                    EdgeState::Cut if o_in => return false,
                    EdgeState::Uncut if !o_in => return false,
                    _ => {}
                }
            }
        }
        true
    }

    fn tile_with_copies_of(&mut self, first_piece: &[CellId]) {
        let n = self.grid.num_cells();
        let mut owner = vec![usize::MAX; n];
        for &c in first_piece {
            owner[c] = 0;
        }
        if !self.piece_fits_edges(first_piece, &|c| owner[c] == 0) {
            return;
        }
        let pos: Vec<(i32, i32)> = first_piece
            .iter()
            .map(|&c| {
                let (r, col) = self.grid.cell_pos(c);
                (r as i32, col as i32)
            })
            .collect();
        let base = polyomino::make_shape(&pos);
        let mut transforms: Vec<Vec<(i32, i32)>> = Vec::new();
        for rot in Rotation::all() {
            for flip in [false, true] {
                let mut t: Vec<(i32, i32)> = base
                    .cells
                    .iter()
                    .map(|&(r, c)| {
                        let (r, c) = rot.transform(r, c);
                        (r, if flip { -c } else { c })
                    })
                    .collect();
                // Offsets from the first cell in reading order.
                t.sort_unstable();
                let (r0, c0) = t[0];
                for p in &mut t {
                    *p = (p.0 - r0, p.1 - c0);
                }
                if !transforms.contains(&t) {
                    transforms.push(t);
                }
            }
        }
        let free: Vec<bool> = (0..n)
            .map(|c| self.grid.cell_exists[c] && owner[c] == usize::MAX)
            .collect();
        let mut tiler = Tiler {
            transforms,
            free,
            owner,
            pieces: vec![first_piece.to_vec()],
        };
        self.tile_rest(&mut tiler, 0);
    }

    fn tile_rest(&mut self, t: &mut Tiler, from: CellId) {
        if self.solution_count >= 2 {
            return;
        }
        let n = self.grid.num_cells();
        let Some(g) = (from..n).find(|&c| t.free[c]) else {
            self.record_partition(&t.pieces);
            return;
        };
        let (gr, gc) = self.grid.cell_pos(g);
        let k = t.pieces.len();
        for ti in 0..t.transforms.len() {
            let mut cells = Vec::with_capacity(t.transforms[ti].len());
            for &(dr, dc) in &t.transforms[ti] {
                let (r, c) = (gr as i32 + dr, gc as i32 + dc);
                if r < 0 || c < 0 || r as usize >= self.grid.rows || c as usize >= self.grid.cols {
                    break;
                }
                let cid = self.grid.cell_id(r as usize, c as usize);
                if !t.free[cid] || !self.cell_fits_area(cid, t.transforms[ti].len()) {
                    break;
                }
                cells.push(cid);
            }
            if cells.len() != t.transforms[ti].len() || !self.rose_cells_distinct(&cells) {
                continue;
            }
            for &c in &cells {
                t.owner[c] = k;
            }
            let owner = &t.owner;
            if self.piece_fits_edges(&cells, &|c| owner[c] == k) {
                for &c in &cells {
                    t.free[c] = false;
                }
                t.pieces.push(cells.clone());
                self.tile_rest(t, g + 1);
                t.pieces.pop();
                for &c in &cells {
                    t.free[c] = true;
                }
            }
            for &c in &cells {
                t.owner[c] = usize::MAX;
            }
            if self.solution_count >= 2 {
                return;
            }
        }
    }

    pub(crate) fn record_partition(&mut self, parts: &[Vec<CellId>]) {
        let n = self.grid.num_cells();
        let mut cell_to_piece = vec![usize::MAX; n];
        let pieces: Vec<Piece> = parts
            .iter()
            .enumerate()
            .map(|(pi, cells)| {
                for &c in cells {
                    cell_to_piece[c] = pi;
                }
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
            .collect();
        let snap = self.snapshot();
        self.set_edges_from_pieces(&pieces, &cell_to_piece);
        if self.validate(&pieces) {
            self.save_solution(pieces);
        }
        self.restore(snap);
    }
}
