//! Clues and rules of the first DLC (LL): etched cells (balance,
//! submatch, sectioned), anchors, calipers, replicas and crossbridges.
//!
//! Interpretations (see CLAUDE.md), confirmed unless noted:
//! - a crossbridge vertex is a cross-shaped junction for bricky;
//! - shape comparisons see only the cell set: not the etching, nor the
//!   bridges (unconfirmed);
//! - anchors need at least one contact;
//! - replica pieces of one letter are identical up to translation (shape
//!   and orientation, as the DLC describes it); pieces of different
//!   letters differ up to translation (a rotated copy counts as different;
//!   unconfirmed);
//! - etched cells are not clue cells for solitude;
//! - see the constants below for the rest.

use super::Solver;
use crate::grid::Grid;
use crate::polyomino;
use crate::types::*;

/// Sections connect through crossbridges (confirmed).
pub(crate) const SECTIONS_THROUGH_BRIDGES: bool = true;
/// Submatch compares sections up to reflection, not only rotation.
pub(crate) const SUBMATCH_REFLECT: bool = true;

/// Cell pairs joined by the crossbridges (both cells existing).
pub(crate) fn bridge_pairs(grid: &Grid, bridges: &[Crossbridge]) -> Vec<(CellId, CellId)> {
    let mut out = Vec::new();
    for b in bridges {
        let (i, j) = grid.vertex_pos(b.vertex);
        let [nw, ne, sw, se] = grid.vertex_cells(i, j);
        let mut pairs = Vec::new();
        if matches!(b.kind, BridgeKind::Backslash | BridgeKind::Both) {
            pairs.push((nw, se));
        }
        if matches!(b.kind, BridgeKind::Slash | BridgeKind::Both) {
            pairs.push((ne, sw));
        }
        for (a, c) in pairs {
            if let (Some(a), Some(c)) = (a, c) {
                if grid.cell_exists[a] && grid.cell_exists[c] {
                    out.push((a.min(c), a.max(c)));
                }
            }
        }
    }
    out
}

/// Canonical form under rotation only.
pub(crate) fn canonical_rot(s: &Shape) -> Shape {
    polyomino::canonical_rotation_only(s)
}

impl Solver {
    pub(crate) fn raw_shape_of(&self, cells: &[CellId]) -> Shape {
        let pos: Vec<(i32, i32)> = cells
            .iter()
            .map(|&c| {
                let (r, col) = self.grid.cell_pos(c);
                (r as i32, col as i32)
            })
            .collect();
        polyomino::make_shape(&pos)
    }

    /// Whether the piece `cells` satisfies the LL rules and LL cell clues
    /// it decides alone: submatch, sectioned, balance, anchor and calipers.
    pub(crate) fn piece_ll_ok(&self, cells: &[CellId]) -> bool {
        if !self.has_ll_piece_rules {
            return true;
        }
        for &c in cells {
            for &i in &self.cell_clues_indexed[c] {
                if !self.ll_clue_holds(&self.puzzle.cell_clues[i], cells) {
                    return false;
                }
            }
        }
        let rules = &self.puzzle.rules;
        if rules.submatch || rules.sectioned.is_some() {
            let sections = self.sections(cells);
            if rules.sectioned.is_some_and(|n| sections.len() != n) {
                return false;
            }
            if rules.submatch && sections.len() > 1 {
                let canon = |s: &[CellId]| {
                    let sh = self.raw_shape_of(s);
                    if SUBMATCH_REFLECT {
                        polyomino::canonical(&sh)
                    } else {
                        canonical_rot(&sh)
                    }
                };
                let first = canon(&sections[0]);
                if sections[1..].iter().any(|s| canon(s) != first) {
                    return false;
                }
            }
        }
        true
    }

    /// Balance, anchor and calipers clues against the piece `cells`; other
    /// clues pass.
    pub(crate) fn ll_clue_holds(&self, clue: &CellClue, cells: &[CellId]) -> bool {
        match clue {
            CellClue::Balance { kind, .. } => {
                let etched = cells.iter().filter(|&&c| self.puzzle.is_etched(c)).count();
                kind.holds(etched, cells.len())
            }
            CellClue::Anchor { dir, .. } => cells.iter().any(|&c| self.touches_glass(c, *dir)),
            CellClue::Calipers { kind, .. } => {
                let (h, w) = self.bbox_dims(cells);
                kind.holds(h, w)
            }
            _ => true,
        }
    }

    /// The neighbour of `c` towards `dir` does not exist.
    pub(crate) fn touches_glass(&self, c: CellId, dir: Direction) -> bool {
        let (r, col) = self.grid.cell_pos(c);
        let (nr, nc) = match dir {
            Direction::North => (r.wrapping_sub(1), col),
            Direction::South => (r + 1, col),
            Direction::West => (r, col.wrapping_sub(1)),
            Direction::East => (r, col + 1),
        };
        nr >= self.grid.rows
            || nc >= self.grid.cols
            || !self.grid.cell_exists[self.grid.cell_id(nr, nc)]
    }

    pub(crate) fn bbox_dims(&self, cells: &[CellId]) -> (usize, usize) {
        let (mut r0, mut r1, mut c0, mut c1) = (usize::MAX, 0, usize::MAX, 0);
        for &c in cells {
            let (r, col) = self.grid.cell_pos(c);
            r0 = r0.min(r);
            r1 = r1.max(r);
            c0 = c0.min(col);
            c1 = c1.max(col);
        }
        (r1 + 1 - r0, c1 + 1 - c0)
    }

    /// Sections of a piece: maximal connected groups of etched cells, or
    /// of pristine cells.
    pub(crate) fn sections(&self, cells: &[CellId]) -> Vec<Vec<CellId>> {
        let mut sorted = cells.to_vec();
        sorted.sort_unstable();
        let idx = |c: CellId| sorted.binary_search(&c).ok();
        let mut seen = vec![false; sorted.len()];
        let mut out = Vec::new();
        for s in 0..sorted.len() {
            if seen[s] {
                continue;
            }
            seen[s] = true;
            let etched = self.puzzle.is_etched(sorted[s]);
            let mut list = vec![sorted[s]];
            let mut k = 0;
            while k < list.len() {
                let c = list[k];
                k += 1;
                let mut nbrs: Vec<CellId> = self
                    .grid
                    .cell_edges(c)
                    .into_iter()
                    .flatten()
                    .map(|e| {
                        let (a, b) = self.grid.edge_cells(e);
                        if a == c {
                            b
                        } else {
                            a
                        }
                    })
                    .collect();
                if SECTIONS_THROUGH_BRIDGES {
                    nbrs.extend(self.bridge_adj[c].iter().copied());
                }
                for o in nbrs {
                    if let Some(j) = idx(o) {
                        if !seen[j] && self.puzzle.is_etched(o) == etched {
                            seen[j] = true;
                            list.push(o);
                        }
                    }
                }
            }
            out.push(list);
        }
        out
    }

    /// Pairs of replica clue cells that violate the replica rule. Pieces with
    /// tags of the same letter are identical in shape and orientation (equal
    /// up to translation), and pieces with different letters differ that way,
    /// so they never share a piece; one piece may hold several tags of one
    /// letter.
    pub(crate) fn replica_violations(
        &self,
        pieces: &[Piece],
        cell_piece: &[usize],
    ) -> Vec<(CellId, CellId)> {
        let clues: Vec<(u8, CellId)> = self
            .puzzle
            .cell_clues
            .iter()
            .filter_map(|cl| match cl {
                CellClue::Replica { cell, letter } => Some((*letter, *cell)),
                _ => None,
            })
            .collect();
        let mut bad = Vec::new();
        for i in 0..clues.len() {
            for j in i + 1..clues.len() {
                let ((la, a), (lb, b)) = (clues[i], clues[j]);
                let (pa, pb) = (cell_piece[a], cell_piece[b]);
                if pa == usize::MAX || pb == usize::MAX {
                    continue;
                }
                if la == lb && pa == pb {
                    continue;
                }
                // `raw_shape_of` normalizes the translation only.
                let same = pa == pb
                    || self.raw_shape_of(&pieces[pa].cells) == self.raw_shape_of(&pieces[pb].cells);
                if same != (la == lb) {
                    bad.push((a, b));
                }
            }
        }
        bad
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::test_helpers::make_solver;
    use crate::types::EdgeState;

    /// Validate `input` with every Unknown edge set to `fill`.
    fn valid(input: &str, fill: EdgeState) -> bool {
        let mut s = make_solver(input);
        for e in 0..s.grid.num_edges() {
            if s.edges[e] == EdgeState::Unknown {
                s.edges[e] = fill;
            }
        }
        let pieces = s.compute_pieces();
        s.validate(&pieces)
    }

    fn count(input: &str) -> usize {
        make_solver(input).solve()
    }

    #[test]
    fn anchor_needs_contact_on_its_side() {
        let g = "+---+---+---+\n| _ . < . _ |\n+---+---+---+\n";
        assert!(valid(g, EdgeState::Uncut));
        assert!(!valid(g, EdgeState::Cut));
        // North and south are glass for every cell, but west is a1.
        assert_eq!(count(g), 2); // {a1, a2} or all three
    }

    #[test]
    fn calipers_compare_bbox_sides() {
        let g = |clue: &str| format!("+---+---+\n|{clue}. _ |\n+ . + . +\n| _ . _ |\n+---+---+\n");
        assert!(valid(&g("<#>"), EdgeState::Uncut));
        assert!(!valid(&g("<->"), EdgeState::Uncut));
        assert!(!valid(&g("<!>"), EdgeState::Uncut));
    }

    #[test]
    fn balance_counts_etched_cells() {
        let g = |clue: &str| format!("+---+---+\n|{clue:^3}.%_%|\n+---+---+\n");
        assert!(valid(&g("()"), EdgeState::Uncut));
        assert!(!valid(&g("("), EdgeState::Uncut));
        assert!(!valid(&g(")"), EdgeState::Uncut));
        assert!(valid(&g(")"), EdgeState::Cut));
    }

    #[test]
    fn replicas_allow_translation_only() {
        let same = "\
+---+---+---+---+
|[A]. _ |[A]. _ |
+ . +---+ . +---+
| _ | _ | _ | _ |
+---+---+---+---+
";
        let mirror = "\
+---+---+---+---+
|[A]. _ |[A]. _ |
+ . +---+---+ . +
| _ | _ | _ | _ |
+---+---+---+---+
";
        assert!(valid(same, EdgeState::Uncut));
        assert!(!valid(mirror, EdgeState::Uncut));
        // Tags of one letter may share a piece.
        assert!(valid("+---+---+\n|[A].[A]|\n+---+---+\n", EdgeState::Uncut));
        // Tags of different letters need different shapes up to translation
        // (hence never share a piece); a rotated copy is different.
        assert!(!valid(
            "+---+---+\n|[A].[B]|\n+---+---+\n",
            EdgeState::Uncut
        ));
        assert!(!valid(
            "+---+---+\n|[A]|[B]|\n+---+---+\n",
            EdgeState::Uncut
        ));
        let turned = "\
+---+---+---+
|[A]|[B]. _ |
+ . +---+---+
| _ | _ | _ |
+---+---+---+
";
        assert!(valid(turned, EdgeState::Uncut));
    }

    #[test]
    fn crossbridges_join_diagonal_cells() {
        let g = "\
+---+---+
| _ | _ |
+---X---+
| _ | _ |
+---+---+
";
        let s = make_solver(g);
        let pieces = s.compute_pieces();
        assert_eq!(pieces.len(), 2);
        assert!(pieces.iter().all(|p| p.area == 2));
        assert!(valid(g, EdgeState::Cut));
        // A crossbridge vertex is a cross-shaped junction all the same.
        assert!(!valid(&format!("bricky\n{g}"), EdgeState::Cut));
        assert_eq!(count(&format!("bricky\n{g}")), 0);
        assert_eq!(count(g), 1);
        assert_eq!(count(&format!("precision 1\n{g}")), 0);
        // Bridged diagonal pairs are no rectangles.
        assert_eq!(count(&format!("non-boxy\n{g}")), 1);
    }

    #[test]
    fn sections_split_etched_from_pristine() {
        let alt = "+---+---+---+---+\n|%_%. _ .%_%. _ |\n+---+---+---+---+\n";
        assert!(valid(&format!("sectioned 4\n{alt}"), EdgeState::Uncut));
        assert!(!valid(&format!("sectioned 3\n{alt}"), EdgeState::Uncut));
        assert!(valid(&format!("submatch\n{alt}"), EdgeState::Uncut));
        let uneven = "+---+---+---+\n|%_%.%_%. _ |\n+---+---+---+\n";
        assert!(!valid(&format!("submatch\n{uneven}"), EdgeState::Uncut));
        assert!(valid(&format!("submatch\n{uneven}"), EdgeState::Cut));
    }
}
