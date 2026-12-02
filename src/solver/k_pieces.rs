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
    /// Canonical shape of each placed piece.
    shapes: Vec<Shape>,
    /// Placed piece of each cell (usize::MAX: none yet).
    owner: Vec<usize>,
    /// Edge clue indices on each edge.
    edge_clues: Vec<Vec<usize>>,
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
            shapes: Vec::new(),
            owner: vec![usize::MAX; n],
            edge_clues: {
                let mut v = vec![Vec::new(); self.grid.num_edges()];
                for (i, cl) in self.puzzle.edge_clues.iter().enumerate() {
                    v[cl.edge].push(i);
                }
                v
            },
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
        if self.halted() || st.gave_up {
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
                if st.visits.is_multiple_of(1024)
                    && self.solution_count == 0
                    && st.started.elapsed() > TIME_BUDGET
                {
                    st.gave_up = true;
                }
                if st.gave_up || self.halted() || !self.rose_cells_distinct(cur) {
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
        if !self.piece_fits_edges(piece, &|c| piece.contains(&c)) {
            return;
        }
        let shape = self.shape_of(piece);
        if !self.piece_alone_ok(piece, &shape, &|c| piece.contains(&c))
            || !self.piece_fits_placed(st, piece, &shape)
        {
            return;
        }
        for &c in piece {
            st.free[c] = false;
        }
        if self.free_regions_fit(adj, st) {
            let id = st.pieces.len();
            for &c in piece {
                st.owner[c] = id;
            }
            st.pieces.push(piece.to_vec());
            st.shapes.push(shape);
            self.place_next_piece(adj, st);
            st.shapes.pop();
            st.pieces.pop();
            for &c in piece {
                st.owner[c] = usize::MAX;
            }
        }
        for &c in piece {
            st.free[c] = true;
        }
    }

    /// Rules between `piece` and the pieces already placed: mismatch, and
    /// across their common edges size separation, mingle shape and edge clues.
    fn piece_fits_placed(&self, st: &KState, piece: &[CellId], shape: &Shape) -> bool {
        let rules = &self.puzzle.rules;
        if rules.mismatch && st.shapes.iter().any(|s| s == shape) {
            return false;
        }
        let area = piece.len();
        for &c in piece {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if !self.grid.cell_exists[o] {
                    continue;
                }
                let q = st.owner[o];
                if q == usize::MAX {
                    continue;
                }
                let (qa, qs) = (st.pieces[q].len(), &st.shapes[q]);
                if (rules.size_separation && qa == area) || (rules.mingle_shape && qs == shape) {
                    return false;
                }
                for &i in &st.edge_clues[e] {
                    let clue = &self.puzzle.edge_clues[i];
                    // Areas on the clue's first and second side.
                    let (x, y) = if a == c { (area, qa) } else { (qa, area) };
                    let ok = match clue.kind {
                        EdgeClueKind::Delta => qs != shape,
                        EdgeClueKind::Gemini => qs == shape,
                        EdgeClueKind::Inequality { smaller_first } => {
                            if smaller_first {
                                x < y
                            } else {
                                y < x
                            }
                        }
                        EdgeClueKind::Diff { value } => x.abs_diff(y) == value,
                    };
                    if !ok {
                        return false;
                    }
                }
            }
        }
        true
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
