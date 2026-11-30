//! Exactly two pieces: enumerate one piece, the other is its complement.
//!
//! The enumerated piece contains an area clue (of that area), or the first
//! cell when every piece has the same size. Each partition is generated once.

use super::Solver;
use crate::types::*;

/// Enumeration nodes allowed before giving up (only while nothing is found).
const VISIT_BUDGET: usize = 5_000_000;

impl Solver {
    /// Search all two-piece partitions. Returns false when this does not
    /// apply or gave up before finding anything (the caller should use
    /// another method), true when it was exhaustive or found solutions.
    pub(crate) fn solve_two_pieces(&mut self) -> bool {
        let n = self.grid.num_cells();
        let area_clue = self.puzzle.cell_clues.iter().find_map(|cl| match cl {
            CellClue::Area { cell, value } => Some((*cell, *value)),
            _ => None,
        });
        let (anchor, area) = match area_clue {
            Some(a) => a,
            None if self.eff_min_area == self.eff_max_area => {
                let Some(first) = (0..n).find(|&c| self.grid.cell_exists[c]) else {
                    return false;
                };
                (first, self.eff_min_area)
            }
            None => return false,
        };
        if area == 0 || area >= self.total_cells {
            return false;
        }
        let other = self.total_cells - area;
        if other < self.eff_min_area || other > self.eff_max_area {
            return true; // no two-piece split fits the area bounds
        }
        let adj = self.placement_adjacency();
        let solitude = self.puzzle.rules.solitude;
        let blocked: Vec<bool> = (0..n)
            .map(|c| {
                !self.grid.cell_exists[c]
                    || !self.cell_fits_area(c, area)
                    || (solitude && c != anchor && !self.cell_clues_indexed[c].is_empty())
            })
            .collect();
        let mut visits = 0usize;
        let mut gave_up = false;
        let mut results = Vec::new();
        Self::enumerate_connected(
            &adj,
            anchor,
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
                    self.try_complement(cur, &adj);
                    return (false, false);
                }
                (false, self.complement_can_stay_whole(cur, area, &adj))
            },
            &mut results,
        );
        tracing::info!(area, visits, gave_up, "two pieces: anchored enumeration");
        !gave_up
    }

    /// The cells outside the growing piece `cur` must end up as one piece, so
    /// every part except the largest must still fit into the piece.
    fn complement_can_stay_whole(&self, cur: &[CellId], area: usize, adj: &[Vec<CellId>]) -> bool {
        let n = self.grid.num_cells();
        let mut mark = vec![false; n];
        for &c in cur {
            mark[c] = true;
        }
        let mut parts = Vec::new();
        let mut stack = Vec::new();
        for c in 0..n {
            if !self.grid.cell_exists[c] || mark[c] {
                continue;
            }
            mark[c] = true;
            stack.push(c);
            let mut size = 0;
            while let Some(v) = stack.pop() {
                size += 1;
                for &o in &adj[v] {
                    if !mark[o] {
                        mark[o] = true;
                        stack.push(o);
                    }
                }
            }
            parts.push(size);
        }
        let largest = parts.iter().copied().max().unwrap_or(0);
        parts.iter().sum::<usize>() - largest <= area - cur.len()
    }

    /// Record `piece` and its complement if the complement is one piece.
    fn try_complement(&mut self, piece: &[CellId], adj: &[Vec<CellId>]) {
        let n = self.grid.num_cells();
        let mut in_piece = vec![false; n];
        for &c in piece {
            in_piece[c] = true;
        }
        if !self.piece_fits_edges(piece, &|c| in_piece[c]) {
            return;
        }
        let rest: Vec<CellId> = (0..n)
            .filter(|&c| self.grid.cell_exists[c] && !in_piece[c])
            .collect();
        // The complement must be connected through non-pre-cut edges.
        let mut seen = vec![false; n];
        let mut stack = vec![rest[0]];
        seen[rest[0]] = true;
        let mut reached = 1;
        while let Some(c) = stack.pop() {
            for &o in &adj[c] {
                if !in_piece[o] && !seen[o] {
                    seen[o] = true;
                    reached += 1;
                    stack.push(o);
                }
            }
        }
        if reached != rest.len() {
            return;
        }
        if !self.piece_fits_edges(&rest, &|c| !in_piece[c]) {
            return;
        }
        self.record_partition(&[piece.to_vec(), rest]);
    }
}
