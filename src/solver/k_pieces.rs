//! Partition by pieces in reading order: the piece holding the first free
//! cell is enumerated (Redelmeier within the free cells), then the next, and
//! so on. Each partition is generated exactly once. After every placed piece
//! the free cells must still split into pieces within the area bounds.

use super::Solver;
use crate::types::*;

/// Time allowed before giving up (only while nothing is found). Node costs
/// vary too much with the grid for a node budget to bound the time.
const TIME_BUDGET: std::time::Duration = std::time::Duration::from_secs(1);

struct KState {
    free: Vec<bool>,
    pieces: Vec<Vec<CellId>>,
    lo: usize,
    hi: usize,
    max_pieces: usize,
    visits: usize,
    gave_up: bool,
    started: std::time::Instant,
}

impl Solver {
    /// Search all partitions piece by piece. Returns false when it gave up
    /// before finding anything (the caller should use another method), true
    /// when it was exhaustive or found solutions.
    pub(crate) fn solve_k_pieces(&mut self) -> bool {
        let n = self.grid.num_cells();
        let lo = self.eff_min_area.max(1);
        let hi = self.eff_max_area.min(self.total_cells);
        if lo > hi {
            return true;
        }
        let max_pieces = self.prop.exact_piece_count.unwrap_or(self.total_cells / lo);
        let adj = self.placement_adjacency();
        let mut st = KState {
            free: (0..n).map(|c| self.grid.cell_exists[c]).collect(),
            pieces: Vec::new(),
            lo,
            hi,
            max_pieces,
            visits: 0,
            gave_up: false,
            started: std::time::Instant::now(),
        };
        self.place_next_piece(&adj, &mut st);
        tracing::info!(
            visits = st.visits,
            gave_up = st.gave_up,
            "k pieces: enumeration"
        );
        !st.gave_up
    }

    /// Size an area or polyomino clue in `c` demands of its piece.
    pub(crate) fn required_area(&self, c: CellId) -> Option<usize> {
        self.cell_clues_indexed[c]
            .iter()
            .find_map(|&i| match &self.puzzle.cell_clues[i] {
                CellClue::Area { value, .. } => Some(*value),
                CellClue::Polyomino { shape, .. } => Some(shape.cells.len()),
                _ => None,
            })
    }

    fn place_next_piece(&mut self, adj: &[Vec<CellId>], st: &mut KState) {
        if self.solution_count >= 2 || st.gave_up {
            return;
        }
        let n = self.grid.num_cells();
        let Some(g) = (0..n).find(|&c| st.free[c]) else {
            if self
                .prop
                .exact_piece_count
                .is_none_or(|k| k == st.pieces.len())
            {
                self.record_partition(&st.pieces);
            }
            return;
        };
        if st.pieces.len() >= st.max_pieces {
            return;
        }
        let solitude = self.puzzle.rules.solitude;
        let blocked: Vec<bool> = (0..n).map(|c| !st.free[c]).collect();
        let mut results = Vec::new();
        Self::enumerate_connected(
            adj,
            g,
            &blocked,
            &mut |cur| {
                st.visits += 1;
                if st.visits % 1024 == 0
                    && self.solution_count == 0
                    && st.started.elapsed() > TIME_BUDGET
                {
                    st.gave_up = true;
                }
                if st.gave_up || self.solution_count >= 2 || !self.rose_cells_distinct(cur) {
                    return (false, false);
                }
                let mut need: Option<usize> = None;
                let mut clues = 0;
                for &c in cur {
                    if !self.cell_clues_indexed[c].is_empty() {
                        clues += 1;
                    }
                    if let Some(v) = self.required_area(c) {
                        if need.is_some_and(|w| w != v) {
                            return (false, false);
                        }
                        need = Some(v);
                    }
                }
                if solitude && clues > 1 {
                    return (false, false);
                }
                let cap = need.unwrap_or(st.hi);
                if cur.len() > cap {
                    return (false, false);
                }
                if cur.len() >= st.lo
                    && need.is_none_or(|v| v == cur.len())
                    && (!solitude || clues == 1)
                {
                    self.try_piece(adj, st, cur);
                }
                (false, cur.len() < cap)
            },
            &mut results,
        );
    }

    /// Place `piece`, recurse if the rest can still be split, then undo.
    fn try_piece(&mut self, adj: &[Vec<CellId>], st: &mut KState, piece: &[CellId]) {
        for &c in piece {
            st.free[c] = false;
        }
        if self.piece_fits_edges(piece, &|c| piece.contains(&c)) && self.free_regions_fit(adj, st) {
            st.pieces.push(piece.to_vec());
            self.place_next_piece(adj, st);
            st.pieces.pop();
        }
        for &c in piece {
            st.free[c] = true;
        }
    }

    /// Every connected region of free cells must split into pieces within the
    /// area bounds, and all of them together within the piece count.
    fn free_regions_fit(&self, adj: &[Vec<CellId>], st: &KState) -> bool {
        let n = self.grid.num_cells();
        let mut seen = vec![false; n];
        let mut stack = Vec::new();
        let mut fewest_total = 0usize;
        for c in 0..n {
            if !st.free[c] || seen[c] {
                continue;
            }
            seen[c] = true;
            stack.push(c);
            let mut size = 0usize;
            while let Some(v) = stack.pop() {
                size += 1;
                for &o in &adj[v] {
                    if st.free[o] && !seen[o] {
                        seen[o] = true;
                        stack.push(o);
                    }
                }
            }
            // Some count m with m*lo <= size <= m*hi must exist.
            let fewest = size.div_ceil(st.hi);
            if fewest * st.lo > size {
                return false;
            }
            fewest_total += fewest;
        }
        st.pieces.len() + fewest_total <= st.max_pieces
    }
}
