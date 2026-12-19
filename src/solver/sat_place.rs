//! Mismatch with a fixed small area for the SAT backend, encoded up front.
//!
//! Every piece is one of the connected cell sets of that area (few when the
//! area is small): one variable per placement, every cell covered exactly
//! once, and a placement in use fixes the edges inside it Uncut and those
//! around it Cut. Mismatch then allows at most one placement of each shape
//! class (under meticulous, with its etching).

use super::sat::Sat;
use super::Solver;
use std::collections::{HashMap, HashSet};

/// Larger areas have too many placements.
const MAX_AREA: usize = 5;

/// More placements than this make the encoding too large to pay off.
const MAX_PLACEMENTS: usize = 50_000;

impl Solver {
    pub(super) fn sat_placement_clauses(&self, sat: &mut Sat) {
        let rules = &self.puzzle.rules;
        let area = self.eff_min_area;
        if !rules.mismatch
            || area != self.eff_max_area
            || !(2..=MAX_AREA).contains(&area)
            || !self.bridges.is_empty()
        {
            return;
        }
        let Some(placements) = self.connected_sets(area, MAX_PLACEMENTS) else {
            return;
        };
        let n = self.grid.num_cells();
        let mut covering: Vec<Vec<i32>> = vec![Vec::new(); n];
        let mut classes: HashMap<_, Vec<i32>> = HashMap::new();
        for cells in &placements {
            let y = sat.new_var();
            for &c in cells {
                covering[c].push(y);
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if sat.var[e] == 0 {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    let inside = cells.binary_search(&o).is_ok();
                    sat.solver.add_clause([-y, sat.lit(e, !inside)]);
                }
            }
            let key = if rules.meticulous {
                (None, Some(self.etch_key(cells, true)))
            } else {
                (
                    Some(crate::polyomino::canonical(&self.raw_shape_of(cells))),
                    None,
                )
            };
            classes.entry(key).or_default().push(y);
        }
        for ys in covering.iter().filter(|ys| !ys.is_empty()) {
            sat.cardinality(ys, 1, 1, false);
        }
        for c in (0..n).filter(|&c| self.grid.cell_exists[c]) {
            if covering[c].is_empty() {
                sat.solver.add_clause([]);
            }
        }
        for ys in classes.values().filter(|ys| ys.len() > 1) {
            sat.cardinality(ys, 0, 1, false);
        }
        tracing::info!(
            placements = placements.len(),
            classes = classes.len(),
            "sat mismatch: placement encoding"
        );
    }

    /// The connected sets of `size` existing cells (sorted), across edges
    /// that are not Cut; `None` past `limit` of them.
    fn connected_sets(&self, size: usize, limit: usize) -> Option<Vec<Vec<usize>>> {
        use crate::types::EdgeState;
        let n = self.grid.num_cells();
        let mut adj = vec![Vec::new(); n];
        for e in 0..self.grid.num_edges() {
            let (a, b) = self.grid.edge_cells(e);
            if self.grid.cell_exists[a]
                && self.grid.cell_exists[b]
                && self.edges[e] != EdgeState::Cut
            {
                adj[a].push(b);
                adj[b].push(a);
            }
        }
        let mut seen: HashSet<Vec<usize>> = HashSet::new();
        let mut layer: Vec<Vec<usize>> = (0..n)
            .filter(|&c| self.grid.cell_exists[c])
            .map(|c| vec![c])
            .collect();
        for _ in 1..size {
            let mut next = Vec::new();
            for set in &layer {
                for &c in set {
                    for &o in &adj[c] {
                        if set.binary_search(&o).is_err() {
                            let mut grown = set.clone();
                            let at = grown.binary_search(&o).unwrap_err();
                            grown.insert(at, o);
                            if seen.insert(grown.clone()) {
                                next.push(grown);
                                if next.len() > limit {
                                    return None;
                                }
                            }
                        }
                    }
                }
            }
            layer = next;
        }
        Some(layer)
    }
}
