//! Anchor membership for the SAT backend.
//!
//! Clue cells that say something countable about their piece (area,
//! polyomino, compass), every clue cell under solitude, and the cells of the
//! first rose symbol become anchors. Each anchor k gets a variable per cell,
//! "this cell lies in the piece of anchor k", tied to the edge variables:
//! across an Uncut edge both cells agree, across a Cut edge they are not
//! both in the piece. That makes the membership a union of pieces holding
//! the anchor's piece; any extra piece is excluded lazily. The counts then
//! become cardinality constraints the SAT solver reasons with directly,
//! instead of being checked on finished models only.

use super::sat::{Parts, Sat};
use super::Solver;
use crate::types::*;

impl Sat {
    fn new_var(&mut self) -> i32 {
        self.top += 1;
        self.top
    }

    /// Unary counter over `lits`: output i is true iff at least i + 1 of
    /// them are, for i below `lim`.
    fn totalizer(&mut self, lits: &[i32], lim: usize) -> Vec<i32> {
        if lits.len() == 1 {
            return lits.to_vec();
        }
        let (l, r) = lits.split_at(lits.len() / 2);
        let a = self.totalizer(l, lim);
        let b = self.totalizer(r, lim);
        let m = (a.len() + b.len()).min(lim);
        let out: Vec<i32> = (0..m).map(|_| self.new_var()).collect();
        for i in 0..=a.len() {
            for j in 0..=b.len() {
                if i + j >= 1 && i + j <= m {
                    let mut c = vec![out[i + j - 1]];
                    if i > 0 {
                        c.push(-a[i - 1]);
                    }
                    if j > 0 {
                        c.push(-b[j - 1]);
                    }
                    self.solver.add_clause(c);
                }
                if i + j < m {
                    let mut c = vec![-out[i + j]];
                    if i < a.len() {
                        c.push(a[i]);
                    }
                    if j < b.len() {
                        c.push(b[j]);
                    }
                    self.solver.add_clause(c);
                }
            }
        }
        out
    }

    /// Between `lo` and `hi` of `lits` are true.
    fn cardinality(&mut self, lits: &[i32], lo: usize, hi: usize) {
        if lits.len() < lo || lo > hi {
            self.solver.add_clause([]);
            return;
        }
        if lo == 0 && hi >= lits.len() {
            return;
        }
        let lim = (hi + 1).min(lits.len());
        let out = self.totalizer(lits, lim);
        if lo >= 1 {
            self.solver.add_clause([out[lo - 1]]);
        }
        if hi < lits.len() {
            self.solver.add_clause([-out[hi]]);
        }
    }
}

/// What an anchor's clue counts.
struct AnchorSpec {
    cell: CellId,
    lo: usize,
    hi: usize,
    compass: Option<CompassData>,
}

impl Solver {
    /// Anchors and whether every cell lies in exactly one anchor's piece.
    fn sat_anchor_specs(&self) -> (Vec<AnchorSpec>, bool) {
        let n = self.grid.num_cells();
        let rules = &self.puzzle.rules;
        let (cells, exclusive): (Vec<CellId>, bool) = if rules.solitude {
            let mut v: Vec<CellId> = self.puzzle.cell_clues.iter().map(|cl| cl.cell()).collect();
            v.sort_unstable();
            v.dedup();
            (v, true)
        } else if self.rose_bits_all != 0 {
            let first = self.rose_bits_all.trailing_zeros() as u8;
            let v = (0..n).filter(|&c| self.cell_rose_sym[c] == first).collect();
            (v, true)
        } else {
            let v = (0..n)
                .filter(|&c| {
                    self.cell_clues_indexed[c].iter().any(|&i| {
                        matches!(
                            self.puzzle.cell_clues[i],
                            CellClue::Area { .. }
                                | CellClue::Polyomino { .. }
                                | CellClue::Compass { .. }
                        )
                    })
                })
                .collect();
            (v, false)
        };
        let specs = cells
            .into_iter()
            .filter(|&c| self.grid.cell_exists[c])
            .map(|c| {
                let mut lo = self.eff_min_area.max(1);
                let mut hi = self.eff_max_area.min(self.total_cells);
                if let Some(v) = self.required_area(c) {
                    lo = lo.max(v);
                    hi = hi.min(v);
                }
                let compass = self.cell_clues_indexed[c].iter().find_map(|&i| {
                    match &self.puzzle.cell_clues[i] {
                        CellClue::Compass { compass, .. } => Some(*compass),
                        _ => None,
                    }
                });
                if let Some(cp) = compass {
                    // Cells in the clue's own row (column) count in neither
                    // N nor S (W nor E), so these are lower bounds only.
                    for (x, y) in [(cp.n, cp.s), (cp.w, cp.e)] {
                        lo = lo.max(x.unwrap_or(0) + y.unwrap_or(0) + 1);
                    }
                }
                AnchorSpec {
                    cell: c,
                    lo,
                    hi,
                    compass,
                }
            })
            .collect();
        (specs, exclusive)
    }

    /// Cells a piece of at most `hi` cells around `a` can reach, by distance
    /// over edges that are not Cut, and within its compass counts.
    fn sat_anchor_reach(&self, spec: &AnchorSpec) -> Vec<bool> {
        let n = self.grid.num_cells();
        let mut dist = vec![usize::MAX; n];
        let mut queue = std::collections::VecDeque::from([spec.cell]);
        dist[spec.cell] = 0;
        while let Some(c) = queue.pop_front() {
            if dist[c] + 1 >= spec.hi {
                continue;
            }
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if self.edges[e] == EdgeState::Cut {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if self.grid.cell_exists[o] && dist[o] == usize::MAX {
                    dist[o] = dist[c] + 1;
                    queue.push_back(o);
                }
            }
        }
        let (ar, ac) = self.grid.cell_pos(spec.cell);
        (0..n)
            .map(|c| {
                if dist[c] == usize::MAX {
                    return false;
                }
                let Some(cp) = spec.compass else { return true };
                let (r, col) = self.grid.cell_pos(c);
                let need = |lim: Option<usize>, d: usize| lim.is_none_or(|v| d <= v);
                need(cp.n, ar.saturating_sub(r))
                    && need(cp.s, r.saturating_sub(ar))
                    && need(cp.w, ac.saturating_sub(col))
                    && need(cp.e, col.saturating_sub(ac))
            })
            .collect()
    }

    pub(super) fn sat_anchor_clauses(&self, sat: &mut Sat) {
        let (specs, exclusive) = self.sat_anchor_specs();
        if specs.is_empty() {
            return;
        }
        let n = self.grid.num_cells();
        let cells: Vec<CellId> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        for spec in &specs {
            let reach = self.sat_anchor_reach(spec);
            let mut row = vec![0i32; n];
            for &c in &cells {
                if reach[c] {
                    row[c] = sat.new_var();
                }
            }
            sat.solver.add_clause([row[spec.cell]]);
            sat.anchors.push(spec.cell);
            sat.member.push(row);
        }
        let k_count = specs.len();

        // Membership follows the edges.
        for &e in &sat.real.clone() {
            let (a, b) = self.grid.edge_cells(e);
            let cut = sat.lit(e, true);
            for k in 0..k_count {
                let (ya, yb) = (sat.member[k][a], sat.member[k][b]);
                for (x, y) in [(ya, yb), (yb, ya)] {
                    if x != 0 {
                        let mut c = vec![-x, cut];
                        if y != 0 {
                            c.push(y);
                        }
                        sat.solver.add_clause(c);
                    }
                }
                if ya != 0 && yb != 0 {
                    sat.solver.add_clause([-ya, -yb, -cut]);
                }
            }
        }

        if exclusive {
            for &c in &cells {
                let ys: Vec<i32> = (0..k_count)
                    .map(|k| sat.member[k][c])
                    .filter(|&y| y != 0)
                    .collect();
                sat.solver.add_clause(ys.clone());
                sat.cardinality(&ys, 1, 1);
            }
        } else {
            // Anchors whose areas cannot agree are in different pieces.
            for k in 0..k_count {
                for j in 0..k_count {
                    let disjoint = specs[k].hi < specs[j].lo || specs[j].hi < specs[k].lo;
                    let y = sat.member[k][specs[j].cell];
                    if j != k && disjoint && y != 0 {
                        sat.solver.add_clause([-y]);
                    }
                }
            }
        }

        for (k, spec) in specs.iter().enumerate() {
            let all: Vec<i32> = cells
                .iter()
                .map(|&c| sat.member[k][c])
                .filter(|&y| y != 0)
                .collect();
            sat.cardinality(&all, spec.lo, spec.hi);
            if let Some(cp) = spec.compass {
                let (ar, ac) = self.grid.cell_pos(spec.cell);
                for (count, dir) in [(cp.n, 0), (cp.s, 1), (cp.w, 2), (cp.e, 3)] {
                    let Some(v) = count else { continue };
                    let lits: Vec<i32> = cells
                        .iter()
                        .filter(|&&c| {
                            let (r, col) = self.grid.cell_pos(c);
                            match dir {
                                0 => r < ar,
                                1 => r > ar,
                                2 => col < ac,
                                _ => col > ac,
                            }
                        })
                        .map(|&c| sat.member[k][c])
                        .filter(|&y| y != 0)
                        .collect();
                    sat.cardinality(&lits, v, v);
                }
            }
            // Exactly one cell of each rose symbol.
            for s in 0..8u8 {
                if self.rose_bits_all >> s & 1 == 0 {
                    continue;
                }
                let lits: Vec<i32> = cells
                    .iter()
                    .filter(|&&c| self.cell_rose_sym[c] == s)
                    .map(|&c| sat.member[k][c])
                    .filter(|&y| y != 0)
                    .collect();
                sat.cardinality(&lits, 1, 1);
            }
        }
        tracing::info!(
            anchors = k_count,
            exclusive,
            vars = sat.top,
            clauses = sat.solver.num_clauses(),
            "sat anchors"
        );
    }

    /// A cell counted in an anchor's piece but outside it in the model: it
    /// leaves, or its part of the model opens up.
    pub(super) fn sat_anchor_consistency(&self, sat: &mut Sat, parts: &Parts) -> usize {
        let mut added = 0;
        // Read the whole model first: adding a clause invalidates it.
        let value: Vec<Vec<bool>> = sat
            .member
            .iter()
            .map(|row| {
                row.iter()
                    .map(|&y| y != 0 && sat.solver.value(y) == Some(true))
                    .collect()
            })
            .collect();
        for k in 0..sat.anchors.len() {
            let home = parts.of[sat.anchors[k]];
            for (p, cells) in parts.cells.iter().enumerate() {
                if p == home {
                    continue;
                }
                let inside: Vec<i32> = cells
                    .iter()
                    .filter(|&&c| value[k][c])
                    .map(|&c| sat.member[k][c])
                    .collect();
                if inside.is_empty() {
                    continue;
                }
                let mut open = Vec::new();
                for &c in cells {
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        let (a, b) = self.grid.edge_cells(e);
                        let o = if a == c { b } else { a };
                        if sat.var[e] != 0 && parts.of[o] != p {
                            open.push(sat.lit(e, false));
                        }
                    }
                }
                open.sort_unstable();
                open.dedup();
                for y in inside {
                    let mut clause = vec![-y];
                    clause.extend_from_slice(&open);
                    sat.solver.add_clause(clause);
                    added += 1;
                }
            }
        }
        added
    }
}
