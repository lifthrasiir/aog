use super::Solver;
use crate::grid::Grid;
use crate::polyomino::{self, canonical, is_rectangular, Rotation};
use crate::types::*;
use std::collections::{HashSet, VecDeque};

/// Validate a parsed solution (edge states) against the puzzle rules and clues.
/// Creates a temporary solver, applies the edges, and runs the full validation.
pub fn validate_parsed_solution(
    puzzle: &Puzzle,
    grid: &Grid,
    pre_cut_edges: &[EdgeId],
    solution_edges: &[EdgeState],
) -> bool {
    let mut s = Solver::new(puzzle.clone(), grid.clone());
    for &e in pre_cut_edges {
        s.mark_pre_cut(e);
    }
    for e in 0..grid.num_edges() {
        if solution_edges[e] != EdgeState::Unknown {
            s.edges[e] = solution_edges[e];
        } else {
            let (c1, c2) = grid.edge_cells(e);
            if !grid.cell_exists[c1] || !grid.cell_exists[c2] {
                s.edges[e] = EdgeState::Cut;
            }
        }
    }
    let pieces = s.compute_pieces();
    s.validate(&pieces)
}

impl Solver {
    pub(crate) fn compute_pieces(&self) -> Vec<Piece> {
        let n = self.grid.num_cells();
        let mut comp = vec![usize::MAX; n];
        let mut num_pieces = 0usize;

        for c in 0..n {
            if !self.grid.cell_exists[c] || comp[c] != usize::MAX {
                continue;
            }
            comp[c] = num_pieces;
            let mut q = VecDeque::new();
            q.push_back(c);
            while let Some(cur) = q.pop_front() {
                for eid in self.grid.cell_edges(cur).into_iter().flatten() {
                    let (c1, c2) = self.grid.edge_cells(eid);
                    let other = if c1 == cur { c2 } else { c1 };
                    if !self.grid.cell_exists[other] || comp[other] != usize::MAX {
                        continue;
                    }
                    if self.edges[eid] != EdgeState::Cut {
                        comp[other] = num_pieces;
                        q.push_back(other);
                    }
                }
                for &other in &self.bridge_adj[cur] {
                    if comp[other] == usize::MAX {
                        comp[other] = num_pieces;
                        q.push_back(other);
                    }
                }
            }
            num_pieces += 1;
        }

        let mut pieces = vec![Piece::default(); num_pieces];
        for c in 0..n {
            if !self.grid.cell_exists[c] || comp[c] == usize::MAX {
                continue;
            }
            pieces[comp[c]].cells.push(c);
        }
        for p in &mut pieces {
            p.area = p.cells.len();
            let sc: Vec<(i32, i32)> = p
                .cells
                .iter()
                .map(|&c| {
                    let (r, col) = self.grid.cell_pos(c);
                    (r as i32, col as i32)
                })
                .collect();
            p.canonical = canonical(&polyomino::make_shape(&sc));
        }
        pieces
    }

    pub(crate) fn validate(&self, pieces: &[Piece]) -> bool {
        if pieces.is_empty() {
            return false;
        }
        let n = self.grid.num_cells();
        let mut cell_piece = vec![usize::MAX; n];
        for (p, piece) in pieces.iter().enumerate() {
            for &c in &piece.cells {
                cell_piece[c] = p;
            }
        }

        if !self.validate_structure(pieces, &cell_piece) {
            tracing::debug!(check = "structure", "validate failed");
            return false;
        }
        if !self.validate_cell_clues(pieces, &cell_piece) {
            tracing::debug!(check = "cell_clues", "validate failed");
            return false;
        }
        if !self.validate_rose_window(pieces) {
            tracing::debug!(check = "rose", "validate failed");
            return false;
        }
        if !self.validate_edge_clues(pieces, &cell_piece) {
            tracing::debug!(check = "edge_clues", "validate failed");
            return false;
        }
        if !self.validate_vertex_clues(&cell_piece) {
            tracing::debug!(check = "vertex", "validate failed");
            return false;
        }
        if !self.validate_junctions(&cell_piece) {
            tracing::debug!(check = "junctions", "validate failed");
            return false;
        }
        if !self.validate_ll(pieces, &cell_piece) {
            tracing::debug!(check = "ll", "validate failed");
            return false;
        }

        true
    }

    /// Crossbridges join their cells, submatch, sectioned, balance, anchor,
    /// calipers and replica clues hold.
    fn validate_ll(&self, pieces: &[Piece], cell_piece: &[usize]) -> bool {
        if !self.ll {
            return true;
        }
        if self
            .bridges
            .iter()
            .any(|&(a, b)| cell_piece[a] != cell_piece[b])
        {
            return false;
        }
        if pieces.iter().any(|p| !self.piece_ll_ok(&p.cells)) {
            return false;
        }
        self.replica_violations(pieces, cell_piece).is_empty()
    }

    /// Bricky forbids 4 split edges at a vertex, loopy forbids 3. Edges along the
    /// grid border or next to a missing cell count as split, and so do the
    /// pre-cut edges around a crossbridge (hence no crossbridges under bricky).
    fn validate_junctions(&self, cell_piece: &[usize]) -> bool {
        let (bricky, loopy) = (self.puzzle.rules.bricky, self.puzzle.rules.loopy);
        if !bricky && !loopy {
            return true;
        }
        let piece_at = |r: usize, c: usize| -> Option<usize> {
            if r == 0 || c == 0 || r > self.grid.rows || c > self.grid.cols {
                return None;
            }
            let cid = self.grid.cell_id(r - 1, c - 1);
            self.grid.cell_exists[cid].then(|| cell_piece[cid])
        };
        for i in 0..=self.grid.rows {
            for j in 0..=self.grid.cols {
                // Cells around vertex (i, j), shifted by one so that row/col 0 is outside.
                let (nw, ne) = (piece_at(i, j), piece_at(i, j + 1));
                let (sw, se) = (piece_at(i + 1, j), piece_at(i + 1, j + 1));
                let mut splits = 0;
                for (a, b) in [(nw, ne), (sw, se), (nw, sw), (ne, se)] {
                    if (a.is_some() || b.is_some()) && a != b {
                        splits += 1;
                    }
                }
                if (bricky && splits == 4) || (loopy && splits == 3) {
                    return false;
                }
            }
        }
        true
    }

    fn validate_structure(&self, pieces: &[Piece], cell_piece: &[usize]) -> bool {
        if pieces.iter().any(|p| p.cells.is_empty()) {
            return false;
        }
        if self
            .is_pre_cut
            .iter()
            .enumerate()
            .any(|(e, &pre)| pre && self.edges[e] != EdgeState::Cut)
        {
            return false;
        }

        // Pre-cut edge straddle check: no piece should have cells on
        // both sides of a pre-cut edge (even if connected indirectly).
        for e in 0..self.grid.num_edges() {
            if !self.is_pre_cut[e] {
                continue;
            }
            let (c1, c2) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                continue;
            }
            if cell_piece[c1] == cell_piece[c2] {
                return false;
            }
        }
        if self.edges.contains(&EdgeState::Unknown) {
            return false;
        }

        let rules = &self.puzzle.rules;
        for p in pieces {
            if let Some(min) = rules.minimum {
                if p.area < min {
                    tracing::debug!(check = "min_area", "validate failed");
                    return false;
                }
            }
            if let Some(max) = rules.maximum {
                if p.area > max {
                    tracing::debug!(check = "max_area", "validate failed");
                    return false;
                }
            }
            let rect = is_rectangular(p, &self.grid);
            if rules.boxy && !rect {
                tracing::debug!(check = "boxy", "validate failed");
                return false;
            }
            if rules.non_boxy && rect {
                tracing::debug!(check = "non_boxy", "validate failed");
                return false;
            }
        }
        let compares = rules.match_all
            || rules.mismatch
            || rules.mingle_shape
            || self
                .puzzle
                .edge_clues
                .iter()
                .any(|cl| matches!(cl.kind, EdgeClueKind::Delta | EdgeClueKind::Gemini));
        let ids = if compares {
            self.shape_ids(pieces)
        } else {
            Vec::new()
        };
        if rules.match_all && pieces.len() > 1 && !ids.iter().all(|&i| i == ids[0]) {
            tracing::debug!(check = "match", "validate failed");
            return false;
        }
        if rules.mismatch {
            for i in 0..pieces.len() {
                for j in (i + 1)..pieces.len() {
                    if ids[i] == ids[j] {
                        tracing::debug!(check = "mismatch", "validate failed");
                        return false;
                    }
                }
            }
        }
        if rules.size_separation {
            for e in 0..self.grid.num_edges() {
                if self.edges[e] != EdgeState::Cut {
                    continue;
                }
                let (c1, c2) = self.grid.edge_cells(e);
                if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                    continue;
                }
                let p1 = cell_piece[c1];
                let p2 = cell_piece[c2];
                if p1 != p2 && pieces[p1].area == pieces[p2].area {
                    tracing::debug!(check = "size_separation", "validate failed");
                    return false;
                }
            }
        }
        if !rules.shape_bank.is_empty() {
            for p in pieces {
                let found = rules
                    .shape_bank
                    .iter()
                    .any(|bs| canonical(&p.canonical) == canonical(bs));
                if !found {
                    tracing::debug!(check = "shape_bank", "validate failed");
                    return false;
                }
            }
        }
        if rules.mingle_shape {
            for e in 0..self.grid.num_edges() {
                if self.edges[e] != EdgeState::Cut {
                    continue;
                }
                let (c1, c2) = self.grid.edge_cells(e);
                if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                    continue;
                }
                let p1 = cell_piece[c1];
                let p2 = cell_piece[c2];
                if p1 != p2 && ids[p1] == ids[p2] {
                    tracing::debug!(check = "mingle_shape", "validate failed");
                    return false;
                }
            }
        }
        if rules.solitude {
            for p in pieces {
                let cnt = self
                    .puzzle
                    .cell_clues
                    .iter()
                    .filter(|cl| self.grid.cell_exists[cl.cell()] && p.cells.contains(&cl.cell()))
                    .count();
                if cnt != 1 {
                    tracing::debug!(check = "solitude", "validate failed");
                    return false;
                }
            }
        }
        true
    }

    fn validate_cell_clues(&self, pieces: &[Piece], cell_piece: &[usize]) -> bool {
        for clue in &self.puzzle.cell_clues {
            if !self.grid.cell_exists[clue.cell()] {
                return false;
            }
            let pid = cell_piece[clue.cell()];
            if pid == usize::MAX {
                return false;
            }
            let piece = &pieces[pid];
            match clue {
                CellClue::Area { value, .. } => {
                    if piece.area != *value {
                        tracing::debug!(check = "area_clue", "validate failed");
                        return false;
                    }
                }
                CellClue::Rose { .. } | CellClue::Replica { .. } => {}
                CellClue::Balance { .. }
                | CellClue::Anchor { .. }
                | CellClue::Calipers { .. }
                | CellClue::AreaAffinity { .. }
                | CellClue::PolyAffinity { .. }
                | CellClue::Balloon { .. } => {
                    if !self.ll_clue_holds(clue, &piece.cells) {
                        return false;
                    }
                }
                CellClue::Polyomino { shape, .. } => {
                    if canonical(&piece.canonical) != canonical(shape) {
                        tracing::debug!(check = "polyomino_clue", "validate failed");
                        return false;
                    }
                }
                CellClue::Palisade { cell, kind } => {
                    let mut num_cut = 0usize;
                    let mut cut_mask = 0u8;
                    // Bit k must follow News::into_array order (see pattern_at_rotation);
                    // edges outside the grid count as split.
                    for (k, eid) in self
                        .grid
                        .cell_edges(*cell)
                        .into_array()
                        .into_iter()
                        .enumerate()
                    {
                        let is_cut = eid.is_none_or(|eid| {
                            let (c1, c2) = self.grid.edge_cells(eid);
                            !self.grid.cell_exists[c1]
                                || !self.grid.cell_exists[c2]
                                || self.edges[eid] == EdgeState::Cut
                        });
                        if is_cut {
                            num_cut += 1;
                            cut_mask |= 1 << k;
                        }
                    }
                    let valid = Rotation::all().iter().any(|rot| {
                        let (ec, em) = kind.pattern_at_rotation(rot.index());
                        num_cut == ec && (cut_mask & em) == em
                    });
                    if !valid {
                        return false;
                    }
                }
                CellClue::Compass { cell, compass } => {
                    let (cr, cc) = self.grid.cell_pos(*cell);
                    let (cr, cc) = (cr as isize, cc as isize);
                    let (mut nc, mut sc, mut ec, mut wc) = (0, 0, 0, 0);
                    for &c in &piece.cells {
                        let (pr, pc) = self.grid.cell_pos(c);
                        let dr = pr as isize - cr;
                        let dc = pc as isize - cc;
                        if dr < 0 {
                            nc += 1;
                        }
                        if dr > 0 {
                            sc += 1;
                        }
                        if dc > 0 {
                            ec += 1;
                        }
                        if dc < 0 {
                            wc += 1;
                        }
                    }
                    if let Some(e) = compass.e {
                        if e != ec {
                            return false;
                        }
                    }
                    if let Some(w) = compass.w {
                        if w != wc {
                            return false;
                        }
                    }
                    if let Some(s) = compass.s {
                        if s != sc {
                            return false;
                        }
                    }
                    if let Some(n) = compass.n {
                        if n != nc {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    fn validate_rose_window(&self, pieces: &[Piece]) -> bool {
        // Rose window: each piece must contain exactly one rose of each symbol
        let mut has_rose = [false; 8];
        for cl in &self.puzzle.cell_clues {
            if let CellClue::Rose { symbol, .. } = cl {
                has_rose[*symbol as usize] = true;
            }
        }
        for sym in 0..8u8 {
            if !has_rose[sym as usize] {
                continue;
            }
            for p in pieces {
                let cnt = p.cells.iter()
                    .filter(|&&c| {
                        self.puzzle.cell_clues.iter().any(|cl| {
                            matches!(cl, CellClue::Rose { symbol, cell, .. } if *symbol == sym && *cell == c)
                        })
                    })
                    .count();
                if cnt != 1 {
                    return false;
                }
            }
        }
        true
    }

    fn validate_edge_clues(&self, pieces: &[Piece], cell_piece: &[usize]) -> bool {
        let ids = if self.puzzle.rules.meticulous {
            self.shape_ids(pieces)
        } else {
            Vec::new()
        };
        let same = |p: usize, q: usize| {
            if ids.is_empty() {
                pieces[p].canonical == pieces[q].canonical
            } else {
                ids[p] == ids[q]
            }
        };
        for clue in &self.puzzle.edge_clues {
            if self.edges[clue.edge] != EdgeState::Cut {
                return false;
            }
            let (c1, c2) = self.grid.edge_cells(clue.edge);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                return false;
            }
            let p1 = cell_piece[c1];
            let p2 = cell_piece[c2];
            if p1 == p2 {
                return false;
            }
            let a1 = pieces[p1].area;
            let a2 = pieces[p2].area;
            match clue.kind {
                EdgeClueKind::Delta => {
                    if same(p1, p2) {
                        return false;
                    }
                }
                EdgeClueKind::Gemini => {
                    if !same(p1, p2) {
                        return false;
                    }
                }
                EdgeClueKind::Inequality { smaller_first } => {
                    if smaller_first && a1 >= a2 {
                        return false;
                    }
                    if !smaller_first && a2 >= a1 {
                        return false;
                    }
                }
                EdgeClueKind::Diff { value } => {
                    if a1.abs_diff(a2) != value {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn validate_vertex_clues(&self, cell_piece: &[usize]) -> bool {
        for clue in &self.puzzle.vertex_clues {
            let (vi, vj) = self.grid.vertex_pos(clue.vertex);
            let distinct: HashSet<_> = self
                .grid
                .vertex_cells(vi, vj)
                .into_iter()
                .flatten()
                .filter(|&cid| self.grid.cell_exists[cid] && cell_piece[cid] != usize::MAX)
                .map(|cid| cell_piece[cid])
                .collect();
            if distinct.len() != clue.value {
                return false;
            }
        }
        true
    }
}

impl Solver {
    /// The rules a finished piece satisfies on its own: area bounds, boxy and
    /// non-boxy, shape bank, its cell clues (area, polyomino, palisade,
    /// compass), one cell of every rose symbol, and one clue under solitude.
    /// `shape` is the canonical shape of `cells`; `inside` tells membership.
    pub(crate) fn piece_alone_ok(
        &self,
        cells: &[CellId],
        shape: &Shape,
        inside: &dyn Fn(CellId) -> bool,
    ) -> bool {
        let rules = &self.puzzle.rules;
        let area = cells.len();
        if rules.minimum.is_some_and(|m| area < m) || rules.maximum.is_some_and(|m| area > m) {
            return false;
        }
        if rules.boxy || rules.non_boxy {
            let rect = polyomino::is_rectangular_shape(shape);
            if rules.boxy != rect {
                return false;
            }
        }
        if !rules.shape_bank.is_empty() && !rules.shape_bank.iter().any(|s| canonical(s) == *shape)
        {
            return false;
        }
        let mut roses = 0u8;
        let mut clues = 0usize;
        for &c in cells {
            let s = self.cell_rose_sym[c];
            if s != u8::MAX {
                if roses & (1 << s) != 0 {
                    return false;
                }
                roses |= 1 << s;
            }
            for &i in &self.cell_clues_indexed[c] {
                clues += 1;
                match &self.puzzle.cell_clues[i] {
                    CellClue::Area { value, .. } => {
                        if *value != area {
                            return false;
                        }
                    }
                    CellClue::Polyomino { shape: s, .. } => {
                        if canonical(s) != *shape {
                            return false;
                        }
                    }
                    CellClue::Palisade { kind, .. } => {
                        let mut num_cut = 0usize;
                        let mut cut_mask = 0u8;
                        for (k, e) in self.grid.cell_edges(c).into_array().into_iter().enumerate() {
                            let split = e.is_none_or(|e| {
                                let (a, b) = self.grid.edge_cells(e);
                                let o = if a == c { b } else { a };
                                !self.grid.cell_exists[o] || !inside(o)
                            });
                            if split {
                                num_cut += 1;
                                cut_mask |= 1 << k;
                            }
                        }
                        let ok = Rotation::all().iter().any(|rot| {
                            let (count, must) = kind.pattern_at_rotation(rot.index());
                            num_cut == count && cut_mask & must == must
                        });
                        if !ok {
                            return false;
                        }
                    }
                    CellClue::Compass { cell, compass } => {
                        let (cr, cc) = self.grid.cell_pos(*cell);
                        let mut counts = [0usize; 4]; // N, S, E, W
                        for &o in cells {
                            let (r, col) = self.grid.cell_pos(o);
                            counts[0] += (r < cr) as usize;
                            counts[1] += (r > cr) as usize;
                            counts[2] += (col > cc) as usize;
                            counts[3] += (col < cc) as usize;
                        }
                        let spec = [compass.n, compass.s, compass.e, compass.w];
                        if spec
                            .iter()
                            .zip(counts)
                            .any(|(s, got)| s.is_some_and(|v| v != got))
                        {
                            return false;
                        }
                    }
                    CellClue::Rose { .. } | CellClue::Replica { .. } => {}
                    CellClue::Balance { .. }
                    | CellClue::Anchor { .. }
                    | CellClue::Calipers { .. }
                    | CellClue::AreaAffinity { .. }
                    | CellClue::PolyAffinity { .. }
                    | CellClue::Balloon { .. } => {}
                }
            }
        }
        if !self.piece_ll_ok(cells) {
            return false;
        }
        if roses != self.rose_bits_all {
            return false;
        }
        !(rules.solitude && clues != 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::test_helpers::make_solver;

    #[test]
    fn compute_pieces_all_uncut() {
        let input = "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
";
        let mut s = make_solver(input);
        // Mark all edges as Uncut (except boundaries which are pre-cut)
        for e in 0..s.grid.num_edges() {
            if s.edges[e] == EdgeState::Unknown {
                let _ = s.set_edge(e, EdgeState::Uncut);
            }
        }
        let pieces = s.compute_pieces();
        assert_eq!(pieces.len(), 1);
        assert_eq!(pieces[0].area, 4);
    }

    #[test]
    fn compute_pieces_all_cut() {
        let input = "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
";
        let mut s = make_solver(input);
        for e in 0..s.grid.num_edges() {
            if s.edges[e] == EdgeState::Unknown {
                let _ = s.set_edge(e, EdgeState::Cut);
            }
        }
        let pieces = s.compute_pieces();
        assert_eq!(pieces.len(), 4);
        assert!(pieces.iter().all(|p| p.area == 1));
    }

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

    const GRID_2X2: &str = "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
";

    const STRIP_1X2: &str = "\
+---+---+
| _ . _ |
+---+---+
";

    fn rule(rule: &str, grid: &str) -> String {
        format!("{rule}\n{grid}")
    }

    #[test]
    fn bricky_rejects_cross() {
        assert!(valid(GRID_2X2, EdgeState::Cut));
        assert!(!valid(&rule("bricky", GRID_2X2), EdgeState::Cut));
    }

    #[test]
    fn loopy_counts_outer_border() {
        // A cut reaching the outer border makes a T-junction with it.
        assert!(valid(STRIP_1X2, EdgeState::Cut));
        assert!(!valid(&rule("loopy", STRIP_1X2), EdgeState::Cut));
        assert!(valid(&rule("loopy", STRIP_1X2), EdgeState::Uncut));
        // Four monominoes meet in a cross, which loopy allows, but every cut
        // still ends on the border.
        assert!(!valid(&rule("loopy", GRID_2X2), EdgeState::Cut));
    }

    /// 1x3 strip `a1 a2 | a3` under mingle shape; `cut_first` also splits a1|a2.
    fn mingle_strip_valid(cut_first: bool) -> bool {
        let mut s = make_solver(
            "mingle shape
+---+---+---+
| _ . _ . _ |
+---+---+---+
",
        );
        assert!(s.puzzle.rules.mingle_shape);
        s.edges[s.grid.v_edge(0, 0)] = if cut_first {
            EdgeState::Cut
        } else {
            EdgeState::Uncut
        };
        s.edges[s.grid.v_edge(0, 1)] = EdgeState::Cut;
        let pieces = s.compute_pieces();
        s.validate(&pieces)
    }

    #[test]
    fn mingle_shape_requires_different_adjacent_shapes() {
        assert!(mingle_strip_valid(false)); // domino | monomino
        assert!(!mingle_strip_valid(true)); // monomino | monomino | monomino
    }

    /// The outer grid border counts as a split edge for palisades.
    fn corner_palisade_valid(clue: &str) -> bool {
        let input = format!(
            "\
+----+---+
| {clue} . _ |
+ .  + . +
| _  . _ |
+----+---+
"
        );
        let mut s = make_solver(&input);
        for e in 0..s.grid.num_edges() {
            if s.edges[e] == EdgeState::Unknown {
                s.edges[e] = EdgeState::Uncut;
            }
        }
        let pieces = s.compute_pieces();
        s.validate(&pieces)
    }

    #[test]
    fn palisade_on_outer_border() {
        // a1 has the border on its north and west, and uncut edges elsewhere.
        assert!(corner_palisade_valid("p2"));
        assert!(!corner_palisade_valid("p0"));
        assert!(!corner_palisade_valid("p="));
    }
}
