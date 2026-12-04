//! Hybrid search: place the pieces of enumerable cell clues (area, polyomino,
//! constrained compass) first, then edge-search the cells left over.
//!
//! A placement may contain other clue cells (it was checked to be consistent
//! with them at generation); such clues are then covered and need no
//! placement of their own. Every solution corresponds to exactly one leaf:
//! the branching clue's piece is unique, and a later clue whose cell was
//! already covered is skipped, while placements overlapping placed cells are
//! filtered out.

use super::Solver;
use crate::types::*;

struct Hybrid {
    words: usize,
    /// Placement cell bitsets, `words` u64 per placement.
    bits: Vec<u64>,
    /// Cells adjacent to (but outside) each placement.
    halo: Vec<u64>,
    area: Vec<usize>,
    clue_of: Vec<usize>,
    cells: Vec<Vec<CellId>>,
    /// Clue cell of each enumerated clue.
    clue_cell: Vec<CellId>,
    size_separation: bool,
    // Search state.
    used: Vec<u64>,
    /// Union of halos of placed pieces, per area (for size separation).
    halo_by_area: Vec<(usize, Vec<u64>)>,
    placed: Vec<usize>,
}

impl Hybrid {
    fn row<'a>(v: &'a [u64], w: usize, p: usize) -> &'a [u64] {
        &v[p * w..(p + 1) * w]
    }

    fn has(set: &[u64], c: CellId) -> bool {
        set[c / 64] >> (c % 64) & 1 != 0
    }

    fn compatible(&self, p: usize) -> bool {
        let b = Self::row(&self.bits, self.words, p);
        if b.iter().zip(&self.used).any(|(x, y)| x & y != 0) {
            return false;
        }
        if self.size_separation {
            if let Some((_, h)) = self.halo_by_area.iter().find(|(a, _)| *a == self.area[p]) {
                if b.iter().zip(h).any(|(x, y)| x & y != 0) {
                    return false;
                }
            }
        }
        true
    }

    fn place(&mut self, p: usize) {
        let w = self.words;
        for i in 0..w {
            self.used[i] |= self.bits[p * w + i];
        }
        let a = self.area[p];
        let idx = match self.halo_by_area.iter().position(|(x, _)| *x == a) {
            Some(i) => i,
            None => {
                self.halo_by_area.push((a, vec![0; w]));
                self.halo_by_area.len() - 1
            }
        };
        let h = &mut self.halo_by_area[idx].1;
        for i in 0..w {
            h[i] |= self.halo[p * w + i];
        }
        self.placed.push(p);
    }

    /// Undo the last `place`; halos are rebuilt from the remaining pieces.
    fn unplace(&mut self) {
        let p = self.placed.pop().unwrap();
        let w = self.words;
        for i in 0..w {
            self.used[i] &= !self.bits[p * w + i];
        }
        let a = self.area[p];
        let idx = self.halo_by_area.iter().position(|(x, _)| *x == a).unwrap();
        let h = &mut self.halo_by_area[idx].1;
        h.iter_mut().for_each(|x| *x = 0);
        for &q in &self.placed {
            if self.area[q] == a {
                for i in 0..w {
                    h[i] |= self.halo[q * w + i];
                }
            }
        }
    }
}

impl Solver {
    pub(crate) fn solve_hybrid(&mut self) {
        let cp = self.generate_clue_placements();
        let num_clues = self.puzzle.cell_clues.len();
        let n = self.grid.num_cells();
        let words = n.div_ceil(64).max(1);

        // Dense clue numbering over enumerated clues.
        let mut dense = vec![usize::MAX; num_clues];
        let mut clue_cell = Vec::new();
        for (i, &e) in cp.enumerated.iter().enumerate() {
            if e {
                dense[i] = clue_cell.len();
                clue_cell.push(self.puzzle.cell_clues[i].cell());
            }
        }
        let nc = clue_cell.len();
        if nc == 0 {
            self.backtrack_edges();
            return;
        }

        // If no placement contains another enumerated clue's cell, clue pieces
        // are pairwise distinct; when their areas also sum to the total, they
        // tile the grid exactly and DLX exact cover is both sound and faster.
        let mut is_enum_cell = vec![false; n];
        for &c in &clue_cell {
            is_enum_cell[c] = true;
        }
        let exclusive = cp.placements.iter().all(|(ci, p)| {
            let own = self.puzzle.cell_clues[*ci].cell();
            p.cells.iter().all(|&c| c == own || !is_enum_cell[c])
        });
        let clue_area: usize = self
            .puzzle
            .cell_clues
            .iter()
            .enumerate()
            .filter(|(i, _)| cp.enumerated[*i])
            .map(|(_, cl)| match cl {
                CellClue::Area { value, .. } => *value,
                CellClue::Polyomino { shape, .. } => shape.cells.len(),
                _ => 0,
            })
            .sum();
        let all_fixed_area = self
            .puzzle
            .cell_clues
            .iter()
            .enumerate()
            .all(|(i, cl)| {
                !cp.enumerated[i] || matches!(cl, CellClue::Area { .. } | CellClue::Polyomino { .. })
            });
        if exclusive && all_fixed_area && clue_area == self.total_cells {
            tracing::info!(placements = cp.placements.len(), "clue exact cover");
            self.solve_clue_exact_cover(&cp.placements, &dense, nc);
            return;
        }

        let np = cp.placements.len();
        let mut h = Hybrid {
            words,
            bits: vec![0; np * words],
            halo: vec![0; np * words],
            area: Vec::with_capacity(np),
            clue_of: Vec::with_capacity(np),
            cells: Vec::with_capacity(np),
            clue_cell,
            size_separation: self.puzzle.rules.size_separation,
            used: vec![0; words],
            halo_by_area: Vec::new(),
            placed: Vec::new(),
        };
        let mut lists: Vec<Vec<u32>> = vec![Vec::new(); nc];
        for (p, (clue_idx, piece)) in cp.placements.into_iter().enumerate() {
            for &c in &piece.cells {
                h.bits[p * words + c / 64] |= 1 << (c % 64);
            }
            for &c in &piece.cells {
                for eid in self.grid.cell_edges(c).into_iter().flatten() {
                    let (c1, c2) = self.grid.edge_cells(eid);
                    let o = if c1 == c { c2 } else { c1 };
                    if self.grid.cell_exists[o] && h.bits[p * words + o / 64] >> (o % 64) & 1 == 0
                    {
                        h.halo[p * words + o / 64] |= 1 << (o % 64);
                    }
                }
            }
            h.area.push(piece.area);
            h.clue_of.push(dense[clue_idx]);
            h.cells.push(piece.cells);
            lists[dense[clue_idx]].push(p as u32);
        }
        for (ci, l) in lists.iter().enumerate() {
            tracing::info!(clue = ci, placements = l.len(), "clue placements");
        }

        let active: Vec<(usize, Vec<u32>)> = lists.into_iter().enumerate().collect();
        self.hybrid_search(&mut h, active);
    }

    fn hybrid_search(&mut self, h: &mut Hybrid, active: Vec<(usize, Vec<u32>)>) {
        if self.halted() {
            return;
        }
        if active.is_empty() {
            self.hybrid_leaf(h);
            return;
        }
        self.node_count += 1;
        self.report_progress();

        let (bi, _) = active
            .iter()
            .enumerate()
            .min_by_key(|(_, (_, l))| l.len())
            .unwrap();
        let (_, branch) = &active[bi];
        for &p in branch {
            let p = p as usize;
            h.place(p);
            let mut next: Vec<(usize, Vec<u32>)> = Vec::with_capacity(active.len() - 1);
            let mut dead = false;
            for (j, (ci, list)) in active.iter().enumerate() {
                if j == bi || Hybrid::has(&h.used, h.clue_cell[*ci]) {
                    continue;
                }
                let filtered: Vec<u32> = list
                    .iter()
                    .copied()
                    .filter(|&q| h.compatible(q as usize))
                    .collect();
                if filtered.is_empty() {
                    dead = true;
                    break;
                }
                next.push((*ci, filtered));
            }
            if !dead {
                self.hybrid_search(h, next);
            }
            h.unplace();
            if self.halted() {
                return;
            }
        }
    }

    /// All enumerated clues are covered: seal the placed pieces and
    /// edge-search the remaining cells.
    fn hybrid_leaf(&mut self, h: &Hybrid) {
        let snap = self.snapshot();
        let n = self.grid.num_cells();
        let mut owner = vec![usize::MAX; n];
        for (k, &p) in h.placed.iter().enumerate() {
            for &c in &h.cells[p] {
                owner[c] = k;
            }
        }
        let mut assign = Vec::new();
        for &p in &h.placed {
            for &c in &h.cells[p] {
                for eid in self.grid.cell_edges(c).into_iter().flatten() {
                    let (c1, c2) = self.grid.edge_cells(eid);
                    let o = if c1 == c { c2 } else { c1 };
                    if !self.grid.cell_exists[o] {
                        continue;
                    }
                    let s = if owner[o] == owner[c] {
                        EdgeState::Uncut
                    } else {
                        EdgeState::Cut
                    };
                    assign.push((eid, s));
                }
            }
        }
        let prev_prop = self.debug_begin_candidate(&assign);
        let ok = assign.iter().all(|&(eid, s)| self.set_edge(eid, s));
        self.debug_current_prop = prev_prop;
        if ok {
            self.curr_unknown = self
                .edges
                .iter()
                .filter(|&&e| e == EdgeState::Unknown)
                .count();
            if self.propagate().is_ok() {
                self.backtrack_edges();
            }
        }
        self.restore(snap);
    }
}

impl Solver {
    /// Exact cover of all cells by one placement per enumerated clue.
    fn solve_clue_exact_cover(
        &mut self,
        placements: &[(usize, Piece)],
        dense: &[usize],
        num_enum: usize,
    ) {
        let n = self.grid.num_cells();
        let mut cell_to_col = vec![usize::MAX; n];
        let mut num_cells = 0;
        for c in 0..n {
            if self.grid.cell_exists[c] {
                cell_to_col[c] = num_cells;
                num_cells += 1;
            }
        }
        let mut dlx = crate::dlx::Dlx::new(num_cells + num_enum);
        dlx.set_stop(self.stop.clone());
        for (i, (clue_idx, p)) in placements.iter().enumerate() {
            let mut cols: Vec<usize> = p.cells.iter().map(|&c| cell_to_col[c]).collect();
            cols.push(num_cells + dense[*clue_idx]);
            cols.sort();
            dlx.add_row(i, &cols);
        }

        let mut cell_to_piece = vec![usize::MAX; n];
        let mut solution = Vec::new();
        dlx.search(&mut solution, &mut |sol_rows| {
            let snap = self.snapshot();
            let pieces: Vec<Piece> = sol_rows
                .iter()
                .enumerate()
                .map(|(pi, &idx)| {
                    let p = placements[idx].1.clone();
                    for &cid in &p.cells {
                        cell_to_piece[cid] = pi;
                    }
                    p
                })
                .collect();
            self.set_edges_from_pieces(&pieces, &cell_to_piece);
            if self.validate(&pieces) {
                self.save_solution(pieces);
            }
            self.restore(snap);
            !self.halted()
        });
    }
}

impl Solver {
    /// Largest number of placements enumerated for one compass clue when
    /// trying the solitude exact cover.
    const SOLITUDE_COMPASS_CAP: usize = 20_000;
    /// Beyond this many rows, edge search with propagation tends to win.
    const SOLITUDE_COVER_MAX_ROWS: usize = 20_000;

    /// Solitude: every piece holds exactly one clue cell, so when every
    /// clue's pieces can be enumerated the pieces are one placement per clue
    /// that tile the grid exactly. Returns false (having done nothing) when
    /// some clue cannot be enumerated.
    pub(crate) fn solve_solitude_cover(&mut self) -> bool {
        let enumerable = self.puzzle.cell_clues.iter().all(|cl| {
            matches!(
                cl,
                CellClue::Area { .. } | CellClue::Polyomino { .. } | CellClue::Compass { .. }
            )
        });
        // A shape bank (given or automatic) already drives a piece search.
        if !enumerable
            || self.puzzle.cell_clues.is_empty()
            || !self.puzzle.rules.shape_bank.is_empty()
        {
            return false;
        }
        let cp = self.generate_clue_placements_with(Some(Self::SOLITUDE_COMPASS_CAP));
        if !cp.enumerated.iter().all(|&e| e) {
            tracing::info!("solitude cover: some clue not enumerable, falling back");
            return false;
        }
        if cp.placements.len() > Self::SOLITUDE_COVER_MAX_ROWS {
            tracing::info!(placements = cp.placements.len(), "solitude cover: too many placements");
            return false;
        }
        let dense: Vec<usize> = (0..cp.enumerated.len()).collect();
        tracing::info!(placements = cp.placements.len(), "solitude exact cover");
        self.solve_clue_exact_cover(&cp.placements, &dense, dense.len());
        true
    }
}
