use super::Solver;
use crate::polyomino::{self, canonical};
use crate::types::*;
use std::collections::HashMap;

impl Solver {
    const MAX_ENUM_SIZE: usize = 8;

    pub(crate) fn solve_normal(&mut self) {
        if self.prop.exact_piece_count == Some(2) && self.solve_two_pieces() {
            return;
        }
        // When distinct area sum = total cells, use grouped area search
        if self.prop.same_area_groups {
            self.solve_grouped_areas();
            return;
        }

        let total_clue_area: usize = self
            .puzzle
            .cell_clues
            .iter()
            .map(|cl| match cl {
                CellClue::Area { value, .. } => *value,
                CellClue::Polyomino { shape, .. } => shape.cells.len(),
                _ => 0,
            })
            .sum();

        if self.puzzle.rules.solitude && self.solve_solitude_cover() {
            return;
        }
        if !self.puzzle.rules.shape_bank.is_empty() {
            self.prepare_transforms();
            self.shape_search.canonicals =
                self.puzzle.rules.shape_bank.iter().map(canonical).collect();
            self.backtrack_pieces();
        } else if total_clue_area == self.total_cells
            || (total_clue_area > self.total_cells && self.rose_bits_all == 0)
        {
            // Clue pieces may share clues, leaving cells for unclued pieces,
            // so this is not a pure exact cover; the hybrid search handles it.
            // A sum above the total means some clues must share a piece; with
            // rose windows, edge search propagates the roses far better.
            self.solve_hybrid();
        } else if total_clue_area > 0
            && self.has_compass_clue
            && total_clue_area < self.total_cells
            && self
                .puzzle
                .cell_clues
                .iter()
                .filter(|cl| matches!(cl, CellClue::Compass { .. }))
                .count()
                <= 8
        {
            // Hybrid with compass area targets: only when there are actual area
            // clues (total_clue_area > 0). Compass-only puzzles (no area clues)
            // are better solved by edge search with compass flat branching,
            // since compass clues constrain geometry, not piece boundaries.
            self.solve_hybrid();
        } else if total_clue_area > 0 && self.should_try_hybrid(total_clue_area) {
            self.solve_hybrid();
        } else {
            if self.solve_labeling() {
                return;
            }
            if self.should_try_k_pieces() && self.solve_k_pieces() {
                return;
            }
            self.backtrack_edges();
        }
    }

    /// Piece-by-piece enumeration pays off with small pieces or few of them.
    fn should_try_k_pieces(&self) -> bool {
        let most_pieces = self
            .prop
            .exact_piece_count
            .unwrap_or(self.total_cells / self.eff_min_area.max(1));
        !self.has_compass_clue && (self.eff_max_area <= 12 || most_pieces <= 4)
    }

    /// Check if hybrid (piece placements + edge search) is appropriate:
    /// area clues cover a significant fraction of cells and there are multiple
    /// area clues of the same value (suggesting piece-based enumeration helps).
    fn should_try_hybrid(&self, total_clue_area: usize) -> bool {
        if total_clue_area == 0 || total_clue_area >= self.total_cells {
            return false;
        }
        if self.puzzle.rules.size_separation {
            return true;
        }
        total_clue_area > self.total_cells * 2 / 3
    }

    pub(crate) fn solve_match(&mut self) {
        let rules = &self.puzzle.rules;

        // Contradiction checks
        if rules.match_all && rules.mismatch && self.total_cells > 1 {
            return;
        }
        if rules.match_all && rules.size_separation && self.total_cells > 1 {
            return;
        }

        let total = self.total_cells;
        let rose_count = self.count_rose_symbols();

        if !self.puzzle.rules.shape_bank.is_empty() {
            // match + shape bank: try each bank shape whose area divides total
            let bank_shapes: Vec<Shape> = self.puzzle.rules.shape_bank.clone();
            for shape in &bank_shapes {
                if self.halted() {
                    return;
                }
                let area = shape.cells.len();
                if !total.is_multiple_of(area) || area >= total {
                    continue;
                }
                if area < self.eff_min_area || area > self.eff_max_area {
                    continue;
                }
                let num_pieces = total / area;
                if rose_count > 0 && num_pieces != rose_count {
                    continue;
                }
                tracing::info!(area, "match+bank: trying shape");
                self.try_single_shape(shape);
            }
        } else {
            // match without shape bank: enumerate free polyominoes
            let candidates = Self::divisors_in_range(total, self.eff_min_area, self.eff_max_area);

            for area in candidates {
                if self.halted() {
                    return;
                }
                let num_pieces = total / area;
                if rose_count > 0 && num_pieces != rose_count {
                    continue;
                }
                if self.prop.exact_piece_count.is_some_and(|p| p != num_pieces) {
                    continue;
                }

                if area <= Self::MAX_ENUM_SIZE {
                    let shapes = polyomino::enumerate_free_polyominoes(area);
                    tracing::info!(
                        area,
                        pieces = num_pieces,
                        polyominoes = shapes.len(),
                        "match: enumerating free polyominoes"
                    );
                    for shape in &shapes {
                        if self.halted() {
                            return;
                        }
                        self.try_single_shape(shape);
                    }
                } else {
                    // Coupled rigid-motion SAT solver for any 2-piece match puzzle.
                    if num_pieces == 2 {
                        tracing::info!(area, "match: coupled rigid-motion solver (2 pieces)");
                        self.solve_match_2piece_coupled();
                        continue;
                    }
                    if self.solve_match_anchored(area) {
                        continue;
                    }
                    // Anchored enumeration hit budget: solve this fixed area with SAT.
                    tracing::info!(
                        area,
                        pieces = num_pieces,
                        "match: SAT fallback for fixed area"
                    );
                    let mut sub = self.clone();
                    sub.eff_min_area = area;
                    sub.eff_max_area = area;
                    sub.prop.exact_piece_count = Some(num_pieces);
                    sub.sat_plain = false;
                    sub.solution_count = 0;
                    sub.first_pieces.clear();
                    sub.first_edges.clear();
                    sub.best_pieces.clear();
                    sub.best_edges.clear();
                    if sub.propagate().is_ok() {
                        let finished = sub.solve_sat();
                        if !finished {
                            return;
                        }
                        let mut add_if_new = |edges: Vec<EdgeState>, pieces: Vec<Piece>| {
                            if self.halted() {
                                return;
                            }
                            if self.solution_count >= 1 && self.first_edges == edges {
                                return;
                            }
                            let snap = self.snapshot();
                            self.edges = edges;
                            self.save_solution(pieces);
                            self.restore(snap);
                        };
                        if sub.solution_count >= 1 {
                            add_if_new(sub.first_edges, sub.first_pieces);
                        }
                        if sub.solution_count >= 2 {
                            add_if_new(sub.best_edges, sub.best_pieces);
                        }
                    }
                    continue;
                }
            }
        }

        // If no enumeration path found a solution, fall back to edge search
        if self.solution_count == 0 {
            tracing::info!("match: edge search fallback");
            self.backtrack_edges();
        }
    }

    pub(crate) fn count_rose_symbols(&self) -> usize {
        let mut counts: HashMap<u8, usize> = HashMap::new();
        for clue in &self.puzzle.cell_clues {
            if let CellClue::Rose { symbol, .. } = clue {
                *counts.entry(*symbol).or_insert(0) += 1;
            }
        }
        counts.into_values().next().unwrap_or(0)
    }

    pub(crate) fn divisors_in_range(n: usize, lo: usize, hi: usize) -> Vec<usize> {
        let mut result = Vec::new();
        let mut d = 1usize;
        while d * d <= n {
            if n.is_multiple_of(d) {
                if d >= lo && d <= hi && d < n {
                    result.push(d);
                }
                let q = n / d;
                if q != d && q >= lo && q <= hi && q < n {
                    result.push(q);
                }
            }
            d += 1;
        }
        result.sort();
        result
    }

    pub(crate) fn try_single_shape(&mut self, shape: &Shape) {
        let saved_bank = std::mem::take(&mut self.puzzle.rules.shape_bank);
        let saved_transforms = std::mem::take(&mut self.shape_search.transforms);
        let saved_canonicals = std::mem::take(&mut self.shape_search.canonicals);

        self.puzzle.rules.shape_bank = vec![shape.clone()];
        self.prepare_transforms();
        self.shape_search.canonicals = vec![canonical(shape)];

        self.backtrack_pieces();

        self.puzzle.rules.shape_bank = saved_bank;
        self.shape_search.transforms = saved_transforms;
        self.shape_search.canonicals = saved_canonicals;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn divisors_in_range_basic() {
        assert_eq!(Solver::divisors_in_range(12, 2, 6), vec![2, 3, 4, 6]);
    }

    #[test]
    fn divisors_in_range_narrow() {
        assert_eq!(Solver::divisors_in_range(12, 3, 4), vec![3, 4]);
    }

    #[test]
    fn divisors_in_range_no_match() {
        assert_eq!(Solver::divisors_in_range(7, 2, 3), Vec::<usize>::new());
    }

    #[test]
    fn divisors_in_range_excludes_self() {
        // 4's divisors: 1,2,4 but 4==n so excluded. lo=2 excludes 1.
        assert_eq!(Solver::divisors_in_range(4, 2, 10), vec![2]);
    }

    #[test]
    fn divisors_in_range_prime() {
        // 7 is prime, only divisor is 1 (included if lo<=1). lo=2 excludes it.
        assert_eq!(Solver::divisors_in_range(7, 2, 10), Vec::<usize>::new());
    }

    #[test]
    fn count_rose_symbols_basic() {
        use crate::solver::test_helpers::make_solver;

        let mut s = make_solver(
            "\
+---+---+---+
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+---+---+---+
",
        );
        // Directly set rose clues on the puzzle
        let cell0 = s.grid.cell_id(0, 0);
        let cell1 = s.grid.cell_id(1, 1);
        s.puzzle.cell_clues.push(CellClue::Rose {
            cell: cell0,
            symbol: 1,
        });
        s.puzzle.cell_clues.push(CellClue::Rose {
            cell: cell1,
            symbol: 1,
        });
        assert_eq!(s.count_rose_symbols(), 2);
    }

    #[test]
    fn count_rose_symbols_none() {
        use crate::solver::test_helpers::make_solver;

        let s = make_solver(
            "\
+---+---+
| _ . _ |
+---+---+
",
        );
        assert_eq!(s.count_rose_symbols(), 0);
    }
}
