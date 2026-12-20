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

/// Cells with their etching, normalized: see `Solver::etch_key`.
pub(crate) type EtchKey = Vec<(i32, i32, bool)>;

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
    /// it decides alone: submatch, sectioned, the etched/pristine rules and
    /// the clues of `ll_clue_holds`.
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
        let etch_rules = [(true, &rules.etched_rules), (false, &rules.pristine_rules)];
        for &(etched, er) in &etch_rules {
            if er.minimum.is_some() || er.maximum.is_some() {
                let n = cells
                    .iter()
                    .filter(|&&c| self.puzzle.is_etched(c) == etched)
                    .count();
                if er.minimum.is_some_and(|m| n < m) || er.maximum.is_some_and(|m| n > m) {
                    return false;
                }
            }
        }
        let shaped = etch_rules.iter().any(|(_, er)| er.boxy || er.non_boxy);
        if rules.submatch || rules.sectioned.is_some() || shaped {
            let sections = self.sections(cells);
            if shaped {
                for s in &sections {
                    let er = if self.puzzle.is_etched(s[0]) {
                        &rules.etched_rules
                    } else {
                        &rules.pristine_rules
                    };
                    let (h, w) = self.bbox_dims(s);
                    let rect = h * w == s.len();
                    if (er.boxy && !rect) || (er.non_boxy && rect) {
                        return false;
                    }
                }
            }
            if rules.sectioned.is_some_and(|n| sections.len() != n) {
                return false;
            }
            if rules.submatch && sections.len() > 1 {
                let first = self.submatch_key(&sections[0]);
                if sections[1..].iter().any(|s| self.submatch_key(s) != first) {
                    return false;
                }
            }
        }
        true
    }

    /// The shape of a section as submatch compares it.
    pub(crate) fn submatch_key(&self, section: &[CellId]) -> Shape {
        let sh = self.raw_shape_of(section);
        if SUBMATCH_REFLECT {
            polyomino::canonical(&sh)
        } else {
            canonical_rot(&sh)
        }
    }

    /// Balance, anchor, calipers, affinity and balloon clues against the
    /// piece `cells`; other clues pass.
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
            CellClue::AreaAffinity { etched, value, .. } => {
                let n = cells
                    .iter()
                    .filter(|&&c| self.puzzle.is_etched(c) == *etched)
                    .count();
                n == *value
            }
            CellClue::PolyAffinity { etched, shape, .. } => {
                let sub: Vec<CellId> = cells
                    .iter()
                    .copied()
                    .filter(|&c| self.puzzle.is_etched(c) == *etched)
                    .collect();
                sub.len() == shape.cells.len()
                    && polyomino::canonical(&self.raw_shape_of(&sub)) == polyomino::canonical(shape)
            }
            CellClue::Balloon { dir, .. } => !cells.iter().any(|&c| self.touches_glass(c, *dir)),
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

    /// The cells with their etching up to translation (and, if `turn`,
    /// rotation and reflection): the least of the normalized orientations.
    pub(crate) fn etch_key(&self, cells: &[CellId], turn: bool) -> EtchKey {
        let pts: Vec<(i32, i32, bool)> = cells
            .iter()
            .map(|&c| {
                let (r, col) = self.grid.cell_pos(c);
                (r as i32, col as i32, self.puzzle.is_etched(c))
            })
            .collect();
        let mut best: Option<EtchKey> = None;
        for t in 0..if turn { 8 } else { 1 } {
            let mut v: EtchKey = pts
                .iter()
                .map(|&(r, c, e)| {
                    let (r, c) = if t & 4 != 0 { (c, r) } else { (r, c) };
                    (
                        if t & 1 != 0 { -r } else { r },
                        if t & 2 != 0 { -c } else { c },
                        e,
                    )
                })
                .collect();
            let r0 = v.iter().map(|p| p.0).min().unwrap_or(0);
            let c0 = v.iter().map(|p| p.1).min().unwrap_or(0);
            for p in &mut v {
                p.0 -= r0;
                p.1 -= c0;
            }
            v.sort_unstable();
            if best.as_ref().is_none_or(|b| v < *b) {
                best = Some(v);
            }
        }
        best.unwrap_or_default()
    }

    /// Shape class of each piece for the comparisons between pieces (match,
    /// mismatch, mingle shape, delta, gemini): equal ids mean congruent
    /// pieces, under meticulous also in their etching.
    pub(crate) fn shape_ids(&self, pieces: &[Piece]) -> Vec<usize> {
        if self.puzzle.rules.meticulous {
            let mut m = std::collections::HashMap::new();
            pieces
                .iter()
                .map(|p| {
                    let n = m.len();
                    *m.entry(self.etch_key(&p.cells, true)).or_insert(n)
                })
                .collect()
        } else {
            let mut m = std::collections::HashMap::new();
            pieces
                .iter()
                .map(|p| {
                    let n = m.len();
                    *m.entry(&p.canonical).or_insert(n)
                })
                .collect()
        }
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
                let (ca, cb) = (&pieces[pa].cells, &pieces[pb].cells);
                let same = pa == pb
                    || if self.puzzle.rules.meticulous {
                        self.etch_key(ca, false) == self.etch_key(cb, false)
                    } else {
                        self.raw_shape_of(ca) == self.raw_shape_of(cb)
                    };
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
    use crate::solver::test_helpers::{brute_count, brute_solutions, make_solver};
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
    fn area_affinity_counts_the_whole_piece() {
        let g = |clue: &str| format!("+---+---+---+\n|{clue:^3}.%_%.%_%|\n+---+---+---+\n");
        assert!(valid(&g("2)"), EdgeState::Uncut));
        assert!(valid(&g("(1"), EdgeState::Uncut));
        assert!(!valid(&g("1)"), EdgeState::Uncut));
        assert!(valid(&g("0)"), EdgeState::Cut));
        assert!(!valid(&g("(0"), EdgeState::Cut));
    }

    #[test]
    fn polyomino_affinity_keeps_gaps() {
        let g = |clue: &str| format!("+---+---+---+\n|%_%.{clue:^3}.%_%|\n+---+---+---+\n");
        let gap = format!("{}cell a2 poly)\n#.#\n", g("_"));
        assert!(valid(&gap, EdgeState::Uncut));
        assert!(!valid(&g("oo)"), EdgeState::Uncut));
        assert!(valid(&g("(o"), EdgeState::Uncut));
        // No etched cell at all fails any etched shape.
        assert!(!valid(&g("o)"), EdgeState::Cut));
        let wide = format!("{}cell a2 poly)\n#..#\n", g("_"));
        assert!(!valid(&wide, EdgeState::Uncut));
    }

    #[test]
    fn balloon_keeps_off_its_side() {
        let g = "+---+---+---+\n| _ .!< . _ |\n+---+---+---+\n";
        assert!(!valid(g, EdgeState::Uncut));
        assert!(valid(g, EdgeState::Cut));
        // A missing cell is glass as well.
        let hole = "+---+   +---+\n| _ |   |!< |\n+---+   +---+\n";
        assert!(!valid(hole, EdgeState::Cut));
    }

    #[test]
    fn etched_rules_check_sections_and_totals() {
        let row = "+---+---+---+\n|%_%.%_%. _ |\n+---+---+---+\n";
        assert!(!valid(
            &format!("etched maximum 1\n{row}"),
            EdgeState::Uncut
        ));
        assert!(valid(&format!("etched maximum 1\n{row}"), EdgeState::Cut));
        // The pristine piece a3 has no etched cell.
        assert!(!valid(
            &format!("etched precision 1\n{row}"),
            EdgeState::Cut
        ));
        assert!(valid(
            &format!("pristine maximum 1\n{row}"),
            EdgeState::Uncut
        ));
        assert!(!valid(
            &format!("pristine minimum 1\n{row}"),
            EdgeState::Cut
        ));
        let ell = "+---+---+\n|%_%.%_%|\n+ . + . +\n|%_%. _ |\n+---+---+\n";
        assert!(!valid(&format!("etched boxy\n{ell}"), EdgeState::Uncut));
        assert!(valid(&format!("etched non-boxy\n{ell}"), EdgeState::Uncut));
        assert!(valid(&format!("pristine boxy\n{ell}"), EdgeState::Uncut));
        assert!(!valid(
            &format!("pristine non-boxy\n{ell}"),
            EdgeState::Uncut
        ));
    }

    #[test]
    fn sat_etched_rules_keep_every_solution() {
        let g = "+---+---+---+\n\
                 |%_%. _ .%_%|\n\
                 + . + . + . +\n\
                 |%_%.%_%. _ |\n\
                 + . + . + . +\n\
                 | _ .%_%.%_%|\n\
                 +---+---+---+\n";
        for rules in [
            "etched maximum 2\nprecision 3",
            "etched minimum 2\nprecision 3",
            "pristine maximum 1\nminimum 3",
            "pristine minimum 2\nboxy",
            "etched boxy\npristine boxy\nprecision 3",
            "etched non-boxy\nmaximum 5",
            "pristine non-boxy\netched maximum 3",
            "etched precision 2\npristine precision 1",
            "etched boxy",
            "pristine boxy",
            "etched boxy\nmaximum 4",
            "pristine boxy\nminimum 4",
        ] {
            let input = format!("{rules}\n{g}");
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{rules}");
        }
        // Etched top row: a broken section may have to grow.
        let top = "+---+---+---+\n\
                   |%_%.%_%.%_%|\n\
                   + . + . + . +\n\
                   | _ . _ . _ |\n\
                   + . + . + . +\n\
                   | _ . _ . _ |\n\
                   +---+---+---+\n";
        for rules in [
            "pristine non-boxy",
            "pristine boxy\nloopy",
            "pristine boxy",
            "etched boxy\nmaximum 5",
        ] {
            let input = format!("{rules}\n{top}");
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{rules}");
        }
    }

    #[test]
    fn sat_submatch_keeps_every_solution() {
        // Sections of one and two cells, alone and in pairs.
        let grids: [&[&[&str]]; 3] = [
            &[
                &["*_", "_", "*_", "*_"],
                &["_", "*_", "_", "_"],
                &["*_", "*_", "_", "*_"],
            ],
            &[
                &["*_", "*_", "_", "_"],
                &["_", "*_", "*_", "_"],
                &["_", "_", "*_", "*_"],
            ],
            &[
                &["_", "*_", "_", "*_"],
                &["*_", "_", "*_", "_"],
                &["*_", "*_", "_", "_"],
            ],
        ];
        for lines in grids {
            for rules in ["submatch", "submatch\nmaximum 4", "submatch\nminimum 4"] {
                let input = ll_grid(rules, lines);
                let mut s = make_solver(&input);
                s.only_sat = true;
                assert_eq!(s.solve(), brute_count(&input).min(2), "{input}");
            }
        }
    }

    #[test]
    fn sat_calipers_keep_every_solution() {
        for (rule, a, b) in [
            ("minimum 2", "<!>", "<->"),
            ("minimum 2", "<#>", "<!>"),
            ("minimum 2", "<#>", "<#>"),
            ("minimum 2", "<->", "<#>"),
            ("precision 3", "<!>", "<->"),
            ("precision 3", "<!>", "<!>"),
            ("maximum 4", "<#>", "<->"),
            ("maximum 2", "<!>", "<->"),
        ] {
            let input = format!(
                "{rule}\n\
                 +---+---+---+\n\
                 |{a}. _ . _ |\n\
                 + . + . + . +\n\
                 | _ . _ . _ |\n\
                 + . + . + . +\n\
                 | _ . _ .{b}|\n\
                 +---+---+---+\n"
            );
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{rule} {a} {b}");
        }
    }

    /// Native search under submatch and sectioned n: areas n times the
    /// biggest group of one kind.
    #[test]
    fn submatch_sectioned_areas_keep_every_solution() {
        let mut seen = [0usize; 3];
        for (rules, cells, unique) in [
            (
                "submatch\nsectioned 3\nmaximum 6",
                "*_,_,_,*6,*_,*_,*_,*_,*_,_,_,*_",
                true,
            ),
            (
                "submatch\nsectioned 2\nmaximum 4",
                "_,_,*_,*_,_,*_,*_,*_,4,_,_,*_",
                true,
            ),
            (
                "submatch\nsectioned 2\nmaximum 4",
                "*_,_,_,*_,*4,*_,*_,_,_,*_,_,_",
                true,
            ),
            (
                "submatch\nsectioned 3\nmaximum 6",
                "_,*_,_,6,_,_,*_,*_,*_,_,_,_",
                true,
            ),
            ("submatch\nsectioned 3", "_,*3,_,_,_,_,_,*_,_,*_,*_,_", true),
            (
                "submatch\nsectioned 2\nmaximum 4",
                "*_,*_,_,*_,*_,2,_,_,*_,_,_,*_",
                true,
            ),
            (
                "submatch\nsectioned 3\nmaximum 6",
                "_,_,*_,*_,*_,*_,_,*_,*_,*3,_,*_",
                true,
            ),
            (
                "submatch\nsectioned 2",
                "*_,_,*_,_,_,*_,_,*_,*_,_,*_,_",
                false,
            ),
            (
                "submatch\nsectioned 3",
                "*_,*_,_,_,*_,_,_,*_,_,_,*_,*_",
                false,
            ),
            (
                "submatch\nsectioned 2\nmaximum 6",
                "*_,*_,_,_,*_,*_,_,_,*_,*_,_,_",
                false,
            ),
        ] {
            let cells: Vec<&str> = cells.split(',').collect();
            let lines: Vec<&[&str]> = cells.chunks(4).collect();
            let input = ll_grid(rules, &lines);
            let expect = brute_count(&input);
            seen[expect] += 1;
            assert!(!unique || expect == 1, "{input}");
            let mut s = make_solver(&input);
            s.no_sat = true;
            assert_eq!(s.solve(), expect, "{input}");
        }
        assert!(seen[0] + seen[2] > 0, "{seen:?}");
    }

    /// Native search with the least areas that balance and affinity clues
    /// give their pieces.
    #[test]
    fn count_clue_areas_keep_every_solution() {
        let grids: [&[&[&str]]; 4] = [
            &[
                &["*(", "_", "*_", "_"],
                &["_", "*_", "_", ")"],
                &["*_", "_", "*_", "*_"],
            ],
            &[
                &["()", "*_", "_", "_"],
                &["*_", "*_", "_", "*()"],
                &["_", "*_", "*_", "_"],
            ],
            &[
                &["(2", "*_", "_", "*_"],
                &["_", "*_", "*2)", "_"],
                &["*_", "_", "_", "*_"],
            ],
            &[
                &["*_", "(I", "*_", "_"],
                &["_", "*_", "_", "*_"],
                &["*_", "1)", "*_", "_"],
            ],
        ];
        let mut seen = [0usize; 3];
        for lines in grids {
            for rules in [
                "maximum 3",
                "maximum 4",
                "precision 3",
                "minimum 2\nmaximum 4",
                "solitude",
            ] {
                let input = ll_grid(rules, lines);
                let expect = brute_count(&input);
                seen[expect] += 1;
                let mut s = make_solver(&input);
                s.no_sat = true;
                assert_eq!(s.solve(), expect, "{input}");
            }
        }
        // Unique solutions (etched cells marked *).
        for (rules, cells) in [
            ("precision 3", "*_,(,_,_,*_,_,*_,*_,_,_,*1),*(1"),
            ("precision 3", "*_,*_,*_,_,),*_,_,*_,2),*_,*_,*_"),
            ("minimum 2\nmaximum 4", "2),_,(),*_,_,*_,*_,*_,_,_,*_,*(1"),
            ("precision 3", "),*_,*_,_,_,_,*_,*_,*_,_,*1),("),
            ("precision 3", "_,*_,_,_,*(1,*_,*_,1),*_,*(1,*_,_"),
            ("precision 2", "*_,_,*_,*_,_,*_,*(),_,*(),*_,(),_"),
            ("precision 4", "_,(L,_,_,_,*_,*_,*_,*_,(),(),_"),
            ("solitude", "(L,*_,_,_,_,(),(L,*_,_,_,_,*_"),
            ("precision 4", "*_,*_,*_,*(),(),*_,*(),_,_,_,_,_"),
            ("solitude", "*_,*_,_,_,_,*(),*_,_,*_,*_,*_,(L"),
        ] {
            let cells: Vec<&str> = cells.split(',').collect();
            let lines: Vec<&[&str]> = cells.chunks(4).collect();
            let input = ll_grid(rules, &lines);
            assert_eq!(brute_count(&input), 1, "{input}");
            let mut s = make_solver(&input);
            s.no_sat = true;
            assert_eq!(s.solve(), 1, "{input}");
        }
        assert!(seen[0] > 0 && seen[2] > 0, "{seen:?}");
    }

    /// Native search with anchors kept from balloons on their side.
    #[test]
    fn anchors_balloons_keep_every_solution() {
        // Balloons away from their side, which they would touch at once.
        let grids: [&[&[&str]]; 6] = [
            &[
                &["_", "_", "_", "_"],
                &["_", "!^", "_", "_"],
                &["_", "^", "_", "_"],
            ],
            &[
                &["_", "_", "_", "_"],
                &["!>", "!^", "!^", "!^"],
                &["^", "_", "_", "_"],
            ],
            &[
                &["_", "_", "_", "_"],
                &["_", "!<", "<", "_"],
                &["_", "_", "_", "_"],
            ],
            &[
                &["_", "_", "_", "_"],
                &["_", "!v", "!v", "_"],
                &["_", "^", "_", "v"],
            ],
            &[
                &["_", "_", "_", "_"],
                &["!>", "!>", "!>", "_"],
                &["_", ">", "_", "_"],
            ],
            &[
                &["_", "v", "_", "_"],
                &["!v", "_", "!^", "_"],
                &["_", "_", "^", "_"],
            ],
        ];
        let mut seen = [0usize; 3];
        for lines in grids {
            for rules in [
                "maximum 3",
                "maximum 4",
                "precision 3",
                "minimum 2\nmaximum 5",
                "boxy",
            ] {
                let input = ll_grid(rules, lines);
                let expect = brute_count(&input);
                seen[expect] += 1;
                let mut s = make_solver(&input);
                s.no_sat = true;
                assert_eq!(s.solve(), expect, "{input}");
            }
        }
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
    }

    /// SAT under match and meticulous: as many etched cells in every piece.
    #[test]
    fn sat_meticulous_match_keeps_every_solution() {
        let grids: [&[&[&str]]; 4] = [
            &[&["*_", "_", "_", "*_"], &["_", "*_", "*_", "_"]],
            &[&["*_", "*_", "_", "_"], &["_", "_", "*_", "*_"]],
            &[&["*_", "_", "*_"], &["_", "*_", "_"], &["*_", "_", "*_"]],
            &[
                &["*_", "_", "_", "_"],
                &["_", "_", "*_", "_"],
                &["_", "*_", "_", "_"],
            ],
        ];
        let mut seen = [0usize; 3];
        for lines in grids {
            for rules in [
                "match\nmeticulous",
                "match\nmeticulous\nmaximum 4",
                "match\nmeticulous\nminimum 2",
            ] {
                let input = ll_grid(rules, lines);
                let expect = brute_count(&input);
                seen[expect] += 1;
                let mut s = make_solver(&input);
                s.only_sat = true;
                assert_eq!(s.solve(), expect, "{input}");
            }
        }
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
    }

    /// Native search under submatch with exact areas: sections of a divisor.
    #[test]
    fn submatch_divisors_keep_every_solution() {
        let grids: [&[&[&str]]; 4] = [
            &[
                &["*_", "_", "*_", "*_"],
                &["_", "*_", "_", "_"],
                &["*_", "*_", "_", "*_"],
            ],
            &[
                &["*_", "*_", "_", "_"],
                &["_", "*_", "*_", "_"],
                &["_", "_", "*_", "*_"],
            ],
            &[
                &["_", "*_", "_", "*_"],
                &["*_", "_", "*_", "_"],
                &["*_", "*_", "_", "_"],
            ],
            &[
                &["*_", "_", "4", "_"],
                &["_", "*_", "*_", "_"],
                &["*_", "*_", "_", "*_"],
            ],
        ];
        let mut seen = [0usize; 3];
        for lines in grids {
            for rules in [
                "submatch\nprecision 3",
                "submatch\nprecision 4",
                "submatch\nprecision 6",
                "submatch\nprecision 2",
                "submatch\nprecision 3\netched minimum 1\npristine minimum 1",
                "submatch\nprecision 4\netched minimum 1\npristine minimum 1",
                "submatch\nminimum 3\nmaximum 4",
            ] {
                let input = ll_grid(rules, lines);
                let expect = brute_count(&input);
                seen[expect] += 1;
                let mut s = make_solver(&input);
                s.no_sat = true;
                assert_eq!(s.solve(), expect, "{input}");
            }
        }
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
    }

    /// Native search with the least areas of calipers pieces.
    #[test]
    fn calipers_areas_keep_every_solution() {
        let grids: [&[&[&str]]; 5] = [
            &[&["<!>", "_", "<->"], &["_", "_", "_"], &["<->", "_", "<!>"]],
            &[&["<!>", "_"], &["_", "_"], &["_", "_"], &["_", "<!>"]],
            &[&["<#>", "_", "_"], &["_", "<!>", "_"], &["_", "_", "<->"]],
            &[&["<->", "<!>", "_"], &["_", "_", "<#>"], &["<#>", "_", "_"]],
            &[
                &["<!>", "_", "_", "<#>"],
                &["_", "<->", "_", "_"],
                &["_", "_", "<!>", "_"],
            ],
        ];
        let mut seen = [0usize; 3];
        for lines in grids {
            for rules in [
                "maximum 3",
                "maximum 4",
                "non-boxy\nmaximum 4",
                "non-boxy\nmaximum 5",
                "boxy\nmaximum 4",
                "boxy\nmaximum 6",
                "precision 3",
                "minimum 3\nmaximum 4",
                "non-boxy\nprecision 4",
            ] {
                let input = ll_grid(rules, lines);
                let expect = brute_count(&input);
                seen[expect] += 1;
                let mut s = make_solver(&input);
                s.no_sat = true;
                assert_eq!(s.solve(), expect, "{input}");
            }
        }
        assert!(seen.iter().all(|&n| n > 0), "{seen:?}");
    }

    #[test]
    fn sat_sections_keep_every_solution() {
        // Etched cells by row-major index on a 3x3 grid.
        for (rules, etched) in [
            ("submatch\nminimum 3", [0, 1].as_slice()),
            ("sectioned 2", &[1, 3]),
            ("sectioned 2\nmismatch", &[1, 3]),
            ("sectioned 1", &[0, 2]),
            ("sectioned 1\nmaximum 4", &[0, 2]),
        ] {
            let c = |i: usize| if etched.contains(&i) { "%_%" } else { " _ " };
            let input = format!(
                "{rules}\n\
                 +---+---+---+\n\
                 |{}.{}.{}|\n\
                 + . + . + . +\n\
                 |{}.{}.{}|\n\
                 + . + . + . +\n\
                 |{}.{}.{}|\n\
                 +---+---+---+\n",
                c(0),
                c(1),
                c(2),
                c(3),
                c(4),
                c(5),
                c(6),
                c(7),
                c(8)
            );
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{rules} {etched:?}");
        }
    }

    #[test]
    fn sat_section_counts_keep_every_solution() {
        // Etched cells by row-major index on a 3x3 grid.
        let masks: [&[usize]; 6] = [
            &[4],
            &[0, 8],
            &[1, 3, 5, 7],
            &[0, 2, 4, 6, 8],
            &[3, 4, 5],
            &[0, 4, 5],
        ];
        let mut counts = Vec::new();
        for etched in masks {
            for k in 1..=4 {
                let c = |i: usize| if etched.contains(&i) { "%_%" } else { " _ " };
                let input = format!(
                    "sectioned {k}\n\
                     +---+---+---+\n\
                     |{}.{}.{}|\n\
                     + . + . + . +\n\
                     |{}.{}.{}|\n\
                     + . + . + . +\n\
                     |{}.{}.{}|\n\
                     +---+---+---+\n",
                    c(0),
                    c(1),
                    c(2),
                    c(3),
                    c(4),
                    c(5),
                    c(6),
                    c(7),
                    c(8)
                );
                let mut s = make_solver(&input);
                s.only_sat = true;
                let n = s.solve();
                assert_eq!(n, brute_count(&input), "sectioned {k} {etched:?}");
                counts.push(n);
            }
        }
        // Through crossbridges, etched cells by bit in reading order.
        for mask in [7u32, 42, 77, 91, 126, 147, 182] {
            let c = |i: usize| if mask >> i & 1 == 1 { "%_%" } else { " _ " };
            let input = format!(
                "sectioned 2\n\
                 +---+---+---+---+\n\
                 |{}|{}.{}.{}|\n\
                 +---X---+ . + . +\n\
                 |{}|{}|{}.{}|\n\
                 + . +---/---+ . +\n\
                 |{}.{}|{}.{}|\n\
                 +---+---+---+---+\n",
                c(0),
                c(1),
                c(2),
                c(3),
                c(4),
                c(5),
                c(6),
                c(7),
                c(8),
                c(9),
                c(10),
                c(11)
            );
            let mut s = make_solver(&input);
            s.only_sat = true;
            let n = s.solve();
            assert_eq!(n, brute_count(&input), "bridged {mask}");
            counts.push(n);
        }
        // Not all trivial.
        assert!(counts.contains(&0) && counts.contains(&1) && counts.contains(&2));
    }

    #[test]
    fn sat_poly_affinities_keep_every_solution() {
        // Etched cells by row-major index on a 3x3 grid; the clue sits on a1.
        let mut counts = Vec::new();
        for (etched, clue, shape) in [
            ([0, 2, 6, 8].as_slice(), "poly)", "#.#"),
            (&[0, 2, 6, 8], "poly)", "#..\n...\n..#"),
            (&[0, 4, 8], "poly)", "#.\n.#"),
            (&[0, 1, 5], "poly)", "##"),
            (&[0, 1, 5], "poly)", "##.\n..#"),
            (&[1, 3], "(poly", "#.#\n..#"),
            (&[1, 3], "(poly", "##\n#."),
            (&[4], "(poly", "#.\n.#"),
            (&[4], "(poly", "#\n#\n#"),
            // Only a rotation or a reflection of the shape fits.
            (&[0, 1], "poly)", "#\n#"),
            (&[0, 2], "poly)", "#\n.\n#"),
            (&[2, 4, 6], "poly)", "#..\n.#.\n..#"),
        ] {
            for rule in ["minimum 2", "maximum 4", "precision 3"] {
                let c = |i: usize| if etched.contains(&i) { "%_%" } else { " _ " };
                let input = format!(
                    "{rule}\n\
                 +---+---+---+\n\
                 |{}.{}.{}|\n\
                 + . + . + . +\n\
                 |{}.{}.{}|\n\
                 + . + . + . +\n\
                 |{}.{}.{}|\n\
                 +---+---+---+\n\
                 \n\
                 cell a1 {clue}\n\
                 {shape}\n",
                    c(0),
                    c(1),
                    c(2),
                    c(3),
                    c(4),
                    c(5),
                    c(6),
                    c(7),
                    c(8)
                );
                let mut s = make_solver(&input);
                s.only_sat = true;
                let n = s.solve();
                assert_eq!(n, brute_count(&input), "{rule} {etched:?} {clue} {shape}");
                counts.push(n);
            }
        }
        // Not all trivial.
        assert!(counts.contains(&0) && counts.contains(&2));
    }

    #[test]
    fn sat_meticulous_congruence_keeps_every_solution() {
        // Etched cells by row-major index on a 3x4 grid.
        let mut counts = Vec::new();
        for etched in [[0usize, 11].as_slice(), &[1, 6], &[0, 5, 10]] {
            for (rules, g) in [
                ("match\nmeticulous", "."),
                ("match\nmeticulous\nprecision 4", "."),
                ("meticulous\nprecision 3", "g"),
                ("meticulous\nmaximum 4", "g"),
            ] {
                let c = |i: usize| if etched.contains(&i) { "%_%" } else { " _ " };
                let input = format!(
                    "{rules}\n\
                     +---+---+---+---+\n\
                     |{}.{}.{}.{}|\n\
                     + . + . + . + . +\n\
                     |{}.{}{g}{}.{}|\n\
                     + . + . + . + . +\n\
                     |{}.{}.{}.{}|\n\
                     +---+---+---+---+\n",
                    c(0),
                    c(1),
                    c(2),
                    c(3),
                    c(4),
                    c(5),
                    c(6),
                    c(7),
                    c(8),
                    c(9),
                    c(10),
                    c(11)
                );
                let mut s = make_solver(&input);
                s.only_sat = true;
                let n = s.solve();
                assert_eq!(n, brute_count(&input), "{rules:?} {etched:?}");
                counts.push(n);
            }
        }
        // Not all trivial.
        assert!(counts.contains(&0) && counts.contains(&1) && counts.contains(&2));
    }

    #[test]
    fn sat_mismatch_placements_keep_every_solution() {
        let grid = |rows: usize, cols: usize, etched: &[usize]| {
            let line = format!("+{}\n", "---+".repeat(cols));
            let inner = format!("+{}\n", " . +".repeat(cols));
            let mut g = line.clone();
            for r in 0..rows {
                g.push('|');
                for c in 0..cols {
                    g.push_str(if etched.contains(&(r * cols + c)) {
                        "%_%"
                    } else {
                        " _ "
                    });
                    g.push(if c + 1 < cols { '.' } else { '|' });
                }
                g.push('\n');
                g.push_str(if r + 1 < rows { &inner } else { &line });
            }
            g
        };
        let mut counts = Vec::new();
        for (rows, cols, rules, etched) in [
            (2, 4, "mismatch\nmeticulous\nprecision 4", [0].as_slice()),
            (2, 4, "mismatch\nmeticulous\nprecision 4", &[0, 1]),
            (2, 4, "mismatch\nmeticulous\nprecision 4", &[0, 7]),
            (2, 3, "mismatch\nmeticulous\nprecision 2", &[0, 1, 2]),
            (2, 3, "mismatch\nmeticulous\nprecision 2", &[0, 4, 5]),
            (2, 3, "mismatch\nmeticulous\nprecision 2", &[1, 3, 5]),
            (2, 3, "mismatch\nprecision 3", &[]),
            (3, 3, "mismatch\nmeticulous\nprecision 3", &[0, 4]),
            (3, 3, "mismatch\nmeticulous\nprecision 3", &[1, 2, 8]),
            (3, 3, "mismatch\nmeticulous\nprecision 3", &[3, 4, 5]),
            (3, 3, "mismatch\nprecision 3", &[4]),
        ] {
            let input = format!("{rules}\n{}", grid(rows, cols, etched));
            let mut s = make_solver(&input);
            s.only_sat = true;
            let n = s.solve();
            assert_eq!(n, brute_count(&input), "{rules:?} {etched:?}");
            counts.push(n);
        }
        assert!(counts.contains(&0) && counts.contains(&1) && counts.contains(&2));
    }

    /// A grid of `rows` lines of cells (`*` marks an etched cell, `_` an
    /// empty one, else a clue), with no edge decided.
    fn ll_grid(rules: &str, lines: &[&[&str]]) -> String {
        let cols = lines[0].len();
        let border = format!("+{}\n", "-----+".repeat(cols));
        let inner = format!("+{}\n", "  .  +".repeat(cols));
        let mut g = format!("{rules}\n{border}");
        for (r, line) in lines.iter().enumerate() {
            g.push('|');
            for (c, cell) in line.iter().enumerate() {
                let (etched, body) = match cell.strip_prefix('*') {
                    Some(b) => (true, b),
                    None => (false, *cell),
                };
                let body = if etched {
                    format!("%{body}%")
                } else {
                    body.to_string()
                };
                g.push_str(&format!("{body:^5}"));
                g.push(if c + 1 < cols { '.' } else { '|' });
            }
            g.push('\n');
            g.push_str(if r + 1 < lines.len() { &inner } else { &border });
        }
        g
    }

    #[test]
    fn ll_searches_keep_every_solution() {
        let cases: [(&str, &[&[&str]]); 50] = [
            (
                "maximum 2",
                &[&["<!>", "_", "_"], &["_", "_", "_"], &["<->", "_", "<!>"]],
            ),
            (
                "maximum 5",
                &[&["<!>", "_", "<->"], &["_", "_", "_"], &["<#>", "_", "_"]],
            ),
            (
                "",
                &[&["_", "<!>", "_"], &["<->", "_", "_"], &["_", "_", "<!>"]],
            ),
            (
                "minimum 3",
                &[&["<#>", "_", "_"], &["_", "<!>", "_"], &["_", "_", "_"]],
            ),
            (
                "etched boxy",
                &[&["*_", "*_", "_"], &["*_", "*_", "_"], &["_", "_", "*_"]],
            ),
            (
                "sectioned 2",
                &[&["*_", "_", "*_"], &["_", "*_", "_"], &["*_", "*_", "_"]],
            ),
            (
                "sectioned 1",
                &[&["*_", "*_", "_"], &["_", "*_", "_"], &["*_", "_", "_"]],
            ),
            (
                "sectioned 3",
                &[&["*_", "_", "*_"], &["*_", "_", "_"], &["_", "*_", "*_"]],
            ),
            (
                "submatch",
                &[&["*_", "_", "*_"], &["*_", "_", "_"], &["_", "*_", "*_"]],
            ),
            (
                "pristine non-boxy",
                &[&["*_", "_", "*_"], &["*_", "_", "*_"], &["_", "_", "_"]],
            ),
            (
                "etched non-boxy",
                &[&["*_", "*_", "*_"], &["_", "*_", "_"], &["_", "_", "_"]],
            ),
            (
                "etched boxy\npristine non-boxy",
                &[&["*_", "*_", "*_"], &["_", "*_", "_"], &["_", "_", "_"]],
            ),
            (
                "etched boxy\nsectioned 2",
                &[&["*_", "*_", "_"], &["*_", "_", "_"], &["_", "*_", "*_"]],
            ),
            (
                "pristine boxy\nsectioned 2",
                &[&["_", "*_", "_"], &["*_", "*_", "*_"], &["_", "*_", "_"]],
            ),
            (
                "",
                &[
                    &["[A]", "_", "_", "[A]"],
                    &["_", "[B]", "_", "_"],
                    &["[A]", "_", "_", "[B]"],
                ],
            ),
            (
                "maximum 4",
                &[
                    &["[A]", "_", "[B]", "_"],
                    &["_", "_", "_", "[A]"],
                    &["_", "[A]", "_", "_"],
                ],
            ),
            (
                "",
                &[&["[A]", "[A]", "_"], &["_", "_", "_"], &["[B]", "_", "[A]"]],
            ),
            (
                "maximum 3",
                &[&["(", "*_", "_", "*_"], &["_", "_", ")", "*_"]],
            ),
            (
                "minimum 2",
                &[&["*_", "(", "_"], &["_", "*_", ")"], &["_", "*(", "_"]],
            ),
            (
                "precision 3",
                &[&["(", "_", "*_"], &["*_", "_", "*_"], &["_", "*_", ")"]],
            ),
            (
                "etched precision 2",
                &[
                    &["()", "*_", "_", "*_"],
                    &["*_", "_", "*_", "("],
                    &["_", "*_", "()", "*_"],
                ],
            ),
            (
                "etched precision 1",
                &[&["()", "*_", "_"], &["*_", "_", "*_"], &["_", "*_", ")"]],
            ),
            (
                "pristine precision 1",
                &[&["*2)", "*_", "_"], &["*_", "_", "*_"], &["_", "*_", "*_"]],
            ),
            (
                "etched maximum 1\npristine maximum 2",
                &[&["(", "*_", "_"], &["_", "_", "*_"], &["*_", "_", "_"]],
            ),
            (
                "pristine minimum 2",
                &[&["*(1", "*_", "_"], &["*_", "_", "*_"], &["_", "*_", "*_"]],
            ),
            (
                "etched precision 1",
                &[&["!^", "_", "*_"], &["*_", "_", "_"], &["_", "*_", "!v"]],
            ),
            (
                "maximum 4",
                &[&["!>", "_", "_"], &["_", "^", "_"], &["_", "_", "!<"]],
            ),
            (
                "minimum 2",
                &[&["<!>", "_", "_"], &["_", "_", "_"], &["_", "_", "<->"]],
            ),
            (
                "maximum 4",
                &[&["<#>", "_", "_"], &["_", "_", "_"], &["_", "_", "<#>"]],
            ),
            (
                "minimum 2",
                &[&["[A]", "_", "_"], &["_", "[B]", "_"], &["_", "_", "[A]"]],
            ),
            (
                "etched precision 2",
                &[&["*(", "*_", "_"], &["_", "_", "*_"], &["*_", "_", "*)"]],
            ),
            (
                "etched minimum 1\npristine maximum 1",
                &[&["*_", "_", "*_"], &["_", "*_", "_"], &["*_", "_", "*_"]],
            ),
            // Half of every piece etched.
            (
                "submatch\nsectioned 2",
                &[
                    &["*_", "*_", "*_", "4"],
                    &["_", "_", "_", "_"],
                    &["*_", "*_", "_", "*_"],
                ],
            ),
            (
                "submatch\nsectioned 2",
                &[
                    &["(1", "*_", "_", "*_"],
                    &["*_", "*_", "*_", "_"],
                    &["*_", "_", "_", "_"],
                ],
            ),
            (
                "submatch\nsectioned 2",
                &[
                    &["*_", "_", "*_", "_"],
                    &["_", "6", "_", "*_"],
                    &["_", "*1)", "*_", "*_"],
                ],
            ),
            (
                "submatch\nsectioned 2",
                &[
                    &["(o", "*_", "_", "*_"],
                    &["*_", "*_", "*_", "_"],
                    &["*_", "_", "_", "_"],
                ],
            ),
            // As many edges between the kinds as the sections need.
            (
                "sectioned 4",
                &[
                    &["_", "_", "*_", "_"],
                    &["_", "_", "_", "_"],
                    &["_", "*_", "_", "_"],
                ],
            ),
            (
                "sectioned 6",
                &[
                    &["*_", "_", "*_", "_"],
                    &["_", "_", "_", "_"],
                    &["_", "*_", "_", "*_"],
                ],
            ),
            (
                "sectioned 5",
                &[
                    &["_", "_", "*_", "_"],
                    &["_", "_", "_", "_"],
                    &["*_", "*_", "_", "*_"],
                ],
            ),
            // Affinity clues of distinct values adding up to every cell of
            // their kind: one in every piece, and under sectioned 2 and the
            // boxy rule of that kind the sections tile those cells.
            (
                "sectioned 2",
                &[&["*_", "3)", "_"], &["*_", "_", "2)"], &["*_", "*_", "*_"]],
            ),
            (
                "sectioned 2",
                &[&["*_", "*_", "_"], &["*_", "*(2", "_"], &["_", "(3", "_"]],
            ),
            (
                "etched boxy\nsectioned 2",
                &[&["*_", "*_", "*_"], &["_", "_", "3)"], &["*_", "1)", "_"]],
            ),
            (
                "etched boxy\nsectioned 2",
                &[&["*_", "3)", "*_"], &["*_", "_", "*_"], &["*_", "_", "2)"]],
            ),
            (
                "pristine boxy\nsectioned 2",
                &[&["*(3", "*_", "_"], &["*_", "*_", "_"], &["*_", "(1", "_"]],
            ),
            // Not so: values short of the cells, a value twice, sections
            // not rectangular, several tilings.
            (
                "etched boxy\nsectioned 2",
                &[&["2)", "*_", "*_"], &["_", "_", "*_"], &["_", "_", "*_"]],
            ),
            (
                "etched boxy\nsectioned 2",
                &[&["_", "*2)", "*2)"], &["_", "_", "_"], &["*_", "_", "*_"]],
            ),
            (
                "sectioned 2",
                &[&["1)", "_", "_"], &["*_", "*_", "_"], &["*_", "*3)", "_"]],
            ),
            (
                "etched boxy\nsectioned 2",
                &[&["_", "_", "1)"], &["_", "*_", "_"], &["_", "*2)", "*_"]],
            ),
            // The etched and pristine counts fix the number of pieces.
            (
                "etched precision 2",
                &[&["*_", "_", "_"], &["_", "*_", "*_"], &["_", "*_", "_"]],
            ),
            (
                "pristine precision 3",
                &[&["*_", "_", "_"], &["_", "*_", "_"], &["_", "_", "*_"]],
            ),
        ];
        // Every solution survives the searches from states that pin part of
        // it (the counts alone stop at two).
        let mut seed = 7u64;
        let mut rnd = |m: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % m
        };
        let mut solved = 0;
        for (rules, lines) in cases {
            // Brute force doubles with every edge: vary the larger grids less.
            let big = lines.len() * lines[0].len() > 9;
            let extras: &[&str] = if big {
                &[""]
            } else {
                &["", "\nmaximum 3", "\nminimum 3", "\nprecision 4"]
            };
            for extra in extras {
                let rules = format!("{rules}{extra}");
                let input = ll_grid(&rules, lines);
                let sols = brute_solutions(&input);
                let want = sols.len().min(2);
                for native in [true, false] {
                    let mut s = make_solver(&input);
                    s.no_sat = native;
                    s.only_sat = !native;
                    assert_eq!(s.solve(), want, "native {native}\n{input}");
                }
                for sol in sols.iter().take(12) {
                    let pin = 2 + rnd(6);
                    let mut s = make_solver(&input);
                    for e in 0..sol.len() {
                        if s.edges[e] == EdgeState::Unknown && rnd(8) < pin {
                            s.edges[e] = sol[e];
                        }
                    }
                    s.no_sat = true;
                    assert!(s.solve() >= 1, "pinned part of a solution\n{input}");
                    solved += 1;
                }
            }
        }
        assert!(solved > 100, "{solved}");
    }

    #[test]
    fn sat_anchors_keep_every_solution() {
        for (rules, a, b) in [
            ("minimum 2", "^", "v"),
            ("minimum 2", ">", "<"),
            ("precision 3", "v", "^"),
            ("maximum 2", "<", ">"),
            ("maximum 4", "v", ">"),
        ] {
            let input = format!(
                "{rules}\n\
                 +---+---+---+\n\
                 | _ . _ . _ |\n\
                 + . + . + . +\n\
                 | _ . {a} . _ |\n\
                 + . + . + . +\n\
                 | _ . _ . {b} |\n\
                 +---+---+---+\n"
            );
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{rules} {a} {b}");
        }
    }

    #[test]
    fn sat_bridged_counts_keep_every_solution() {
        for (a, b) in [
            ("3", "_"),
            ("2", "4"),
            ("S1", "_"),
            ("E1S1", "N1"),
            ("c", "W1"),
            ("S2", "N0E0"),
        ] {
            let input = format!(
                "+---+------+------+\n\
                 | _ | {a:<4} .  _   |\n\
                 +---X------+  .   +\n\
                 | _ |  _   .  _   |\n\
                 + . +  .   +  .   +\n\
                 | _ .  _   . {b:<4} |\n\
                 +---+------+------+\n"
            );
            let mut s = make_solver(&input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(&input), "{a} {b}");
        }
    }

    #[test]
    fn sat_bridged_match_keeps_every_solution() {
        // Found by a random search for one or two solutions.
        for input in [
            "match\n\
             +---+---+---+---+\n\
             | _ . _ . _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ | _ g _ |\n\
             + . +---X---+ . +\n\
             | _ . _ | _ . _ |\n\
             +---+---+---+---+\n",
            "match\n\
             +---+---+---+---+\n\
             | _ . _ | _ . _ |\n\
             + . +---/---+ . +\n\
             | _ . _ | _ . _ |\n\
             + . +---/---+ . +\n\
             | _ . _ | _ . _ |\n\
             +---+---+---+---+\n",
            "match\n\
             +---+---+---+---+\n\
             | _ . _ . _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ | _ |\n\
             + . + . +---X---+\n\
             | _ g _ . _ | _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             +---+---+---+---+\n",
            "match\n\
             +---+---+---+---+\n\
             | _ . _ . _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ | _ | _ |\n\
             + . +---X---\\---+\n\
             | _ . _ | _ | _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             +---+---+---+---+\n",
            "match\n\
             +---+---+---+---+\n\
             | _ . _ . _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ | _ |\n\
             + . + . +---X---+\n\
             | _ . _ . _ | _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             +---+---+---+---+\n",
            "match\n\
             +---+---+---+---+\n\
             | _ . _ | _ . _ |\n\
             + . +---X---+ . +\n\
             | _ . _ | _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             +---+---+---+---+\n",
            "minimum 2\n\
             +---+---+---+---+\n\
             | _ | _ . _ g _ |\n\
             +---\\---+ . + . +\n\
             | _ | _ . _ | _ |\n\
             +---\\---+---X---+\n\
             | _ | _ . _ | _ |\n\
             + . + . + . + . +\n\
             | _ . _ . _ . _ |\n\
             +---+---+---+---+\n",
        ] {
            let mut s = make_solver(input);
            s.only_sat = true;
            assert_eq!(s.solve(), brute_count(input), "{input}");
        }
    }

    #[test]
    fn meticulous_compares_etching() {
        // Two dominoes, one half etched.
        let g = "+---+---+---+---+\n|%_%. _ | _ . _ |\n+---+---+---+---+\n";
        assert!(!valid(&format!("mismatch\n{g}"), EdgeState::Uncut));
        assert!(valid(
            &format!("mismatch\nmeticulous\n{g}"),
            EdgeState::Uncut
        ));
        assert!(valid(&format!("match\n{g}"), EdgeState::Uncut));
        assert!(!valid(&format!("match\nmeticulous\n{g}"), EdgeState::Uncut));
        // Mirror images in etching: congruent, but no translates.
        let r = "+-----+---+---+---+\n|%[A]%. _ |[A].%_%|\n+-----+---+---+---+\n";
        let flip = "+---+---+---+---+\n|%_%. _ | _ .%_%|\n+---+---+---+---+\n";
        assert!(valid(
            &format!("match\nmeticulous\n{flip}"),
            EdgeState::Uncut
        ));
        assert!(valid(r, EdgeState::Uncut));
        assert!(!valid(&format!("meticulous\n{r}"), EdgeState::Uncut));
        // [E,P] [P,P] and [E] [P] [P,P]; without etching both repeat a shape.
        assert_eq!(count(&format!("mismatch\nmeticulous\n{g}")), 2);
        assert_eq!(count(&format!("mismatch\n{g}")), 0);
        // Different letters on plain translates that differ in etching.
        let ab =
            "+-----+-----+-----+-----+\n|%[A]%.  _  | [B] . %_% |\n+-----+-----+-----+-----+\n";
        assert_eq!(count(&format!("precision 2\n{ab}")), 0);
        assert_eq!(count(&format!("precision 2\nmeticulous\n{ab}")), 1);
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
