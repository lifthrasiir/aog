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
    pub(super) fn new_var(&mut self) -> i32 {
        self.top += 1;
        self.top
    }

    /// Unary counter over `lits`: output i is true iff at least i + 1 of
    /// them are, for i below `lim`.
    pub(super) fn totalizer(&mut self, lits: &[i32], lim: usize) -> Vec<i32> {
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

    /// Between `lo` and `hi` of `lits` are true. Returns the unary counter
    /// when asked for (`want`), else only builds what the bounds need.
    pub(super) fn cardinality(&mut self, lits: &[i32], lo: usize, hi: usize, want: bool) -> Vec<i32> {
        if lits.len() < lo || lo > hi {
            self.solver.add_clause([]);
            return Vec::new();
        }
        if lits.is_empty() || (!want && lo == 0 && hi >= lits.len()) {
            return Vec::new();
        }
        // When only a lower bound is needed (`!want` and no upper cap),
        // we only ever inspect `out[lo - 1]`, so cap the totalizer at `lo`.
        let lim = if !want && hi >= lits.len() {
            lo
        } else {
            hi.saturating_add(1).min(lits.len())
        };
        if lim == 0 {
            return Vec::new();
        }
        let out = self.totalizer(lits, lim);
        if lo >= 1 {
            self.solver.add_clause([out[lo - 1]]);
        }
        if hi < lits.len() {
            self.solver.add_clause([-out[hi]]);
        }
        out
    }

    /// Add a clause of "count >= x" facts: (counter, x, positive).
    fn count_clause(&mut self, terms: &[(&[i32], isize, bool)]) {
        let mut clause = Vec::new();
        for &(out, x, pos) in terms {
            // count >= x is true for x <= 1 (pieces are never empty) and
            // false past the counter, which is capped by the area bound.
            let truth = if x <= 1 {
                Some(true)
            } else if x as usize > out.len() {
                Some(false)
            } else {
                None
            };
            match truth {
                Some(t) if t == pos => return,
                Some(_) => {}
                None => {
                    let v = out[x as usize - 1];
                    clause.push(if pos { v } else { -v });
                }
            }
        }
        self.solver.add_clause(clause);
    }
}

/// Upper area bounds above this, from the global rules alone, are left to
/// the lazy checks.
const LOOSE_AREA: usize = 16;

/// What an anchor's clue counts.
struct AnchorSpec {
    cell: CellId,
    /// One of the anchors every cell belongs to exactly one of.
    label: bool,
    lo: usize,
    hi: usize,
    /// `hi` comes from the anchor's own clue, not only the global bounds.
    hi_own: bool,
    compass: Option<CompassData>,
}

impl Solver {
    /// Neighbours of `c` a piece can reach it from: existing, and not
    /// across an edge decided Cut before the search.
    fn sat_links(&self, c: CellId) -> impl Iterator<Item = CellId> + '_ {
        self.grid
            .cell_edges(c)
            .into_iter()
            .flatten()
            .filter(|&e| self.edges[e] != EdgeState::Cut)
            .filter_map(move |e| {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                self.grid.cell_exists[o].then_some(o)
            })
    }

    /// Anchors: first those whose pieces partition the grid (labels: every
    /// clue cell under solitude, or the first rose symbol), then the other
    /// cells with countable clues and the cells beside edge clues.
    fn sat_anchor_specs(&self) -> Vec<AnchorSpec> {
        let n = self.grid.num_cells();
        let mut labels: Vec<CellId> = if self.puzzle.rules.solitude {
            self.puzzle.cell_clues.iter().map(|cl| cl.cell()).collect()
        } else if self.rose_bits_all != 0 {
            let first = self.rose_bits_all.trailing_zeros() as u8;
            (0..n).filter(|&c| self.cell_rose_sym[c] == first).collect()
        } else {
            Vec::new()
        };
        labels.retain(|&c| self.grid.cell_exists[c]);
        labels.sort_unstable();
        labels.dedup();
        let mut extra: Vec<CellId> = (0..n)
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
        for clue in &self.puzzle.edge_clues {
            // Inequalities pay for new anchors; the other relations only
            // link anchors present anyway (new ones measured slower).
            if !matches!(clue.kind, EdgeClueKind::Inequality { .. }) {
                continue;
            }
            let (a, b) = self.grid.edge_cells(clue.edge);
            extra.extend([a, b]);
        }
        extra.retain(|c| self.grid.cell_exists[*c] && labels.binary_search(c).is_err());
        extra.sort_unstable();
        extra.dedup();
        let tagged = labels
            .into_iter()
            .map(|c| (c, true))
            .chain(extra.into_iter().map(|c| (c, false)));
        tagged
            .map(|(c, label)| {
                let mut lo = self.eff_min_area.max(1);
                let mut hi = self.eff_max_area.min(self.total_cells);
                let area = self.required_area(c);
                if let Some(v) = area {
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
                    label,
                    lo,
                    hi,
                    hi_own: area.is_some(),
                    compass,
                }
            })
            .collect()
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
        let specs = self.sat_anchor_specs();
        let exclusive = specs.iter().any(|s| s.label);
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

        // Beyond the anchor, a member has a member neighbour (the piece
        // has more than one cell).
        for (k, spec) in specs.iter().enumerate() {
            if spec.lo < 2 {
                continue;
            }
            for &c in &cells {
                let y = sat.member[k][c];
                if y == 0 || c == spec.cell {
                    continue;
                }
                let mut clause = vec![-y];
                clause.extend(
                    self.sat_links(c)
                        .map(|o| sat.member[k][o])
                        .filter(|&z| z != 0),
                );
                sat.solver.add_clause(clause);
            }
        }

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
                    .filter(|&k| specs[k].label)
                    .map(|k| sat.member[k][c])
                    .filter(|&y| y != 0)
                    .collect();
                sat.solver.add_clause(ys.clone());
                sat.cardinality(&ys, 1, 1, false);
            }
        }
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

        let index: std::collections::HashMap<CellId, usize> =
            specs.iter().enumerate().map(|(k, s)| (s.cell, k)).collect();
        let related: std::collections::HashSet<usize> = self
            .puzzle
            .edge_clues
            .iter()
            .filter(|cl| !matches!(cl.kind, EdgeClueKind::Delta))
            .flat_map(|cl| {
                let (a, b) = self.grid.edge_cells(cl.edge);
                [index.get(&a).copied(), index.get(&b).copied()]
            })
            .flatten()
            .collect();
        let mut counters: Vec<Vec<i32>> = vec![Vec::new(); k_count];
        for (k, spec) in specs.iter().enumerate() {
            let all: Vec<i32> = cells
                .iter()
                .map(|&c| sat.member[k][c])
                .filter(|&y| y != 0)
                .collect();
            // A loose global upper bound costs a large counter for little.
            let want = related.contains(&k);
            let hi = if want || spec.hi_own || spec.hi <= LOOSE_AREA {
                spec.hi
            } else {
                usize::MAX
            };
            counters[k] = sat.cardinality(&all, spec.lo, hi, want);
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
                    sat.cardinality(&lits, v, v, false);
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
                sat.cardinality(&lits, 1, 1, false);
            }
        }

        // Areas across edge clues.
        for clue in &self.puzzle.edge_clues {
            let (a, b) = self.grid.edge_cells(clue.edge);
            let (Some(&ka), Some(&kb)) = (index.get(&a), index.get(&b)) else {
                continue;
            };
            let (ca, cb) = (counters[ka].clone(), counters[kb].clone());
            let top = self.total_cells as isize + 1;
            match clue.kind {
                EdgeClueKind::Delta => {}
                EdgeClueKind::Gemini => {
                    for x in 2..=top {
                        sat.count_clause(&[(&ca, x, false), (&cb, x, true)]);
                        sat.count_clause(&[(&cb, x, false), (&ca, x, true)]);
                    }
                }
                EdgeClueKind::Inequality { smaller_first } => {
                    let (lo, hi) = if smaller_first {
                        (&ca, &cb)
                    } else {
                        (&cb, &ca)
                    };
                    for x in 1..=top {
                        sat.count_clause(&[(lo, x, false), (hi, x + 1, true)]);
                    }
                }
                EdgeClueKind::Diff { value } => {
                    let d = value as isize;
                    for x in 1..=top {
                        // |a - b| <= d
                        sat.count_clause(&[(&ca, x, false), (&cb, x - d, true)]);
                        sat.count_clause(&[(&cb, x, false), (&ca, x - d, true)]);
                        // a = x: b <= x - d or b >= x + d (and alike for b)
                        sat.count_clause(&[
                            (&ca, x, false),
                            (&ca, x + 1, true),
                            (&cb, x - d + 1, false),
                            (&cb, x + d, true),
                        ]);
                    }
                }
            }
        }
        tracing::info!(
            anchors = k_count,
            labels = specs.iter().filter(|s| s.label).count(),
            exclusive,
            vars = sat.top,
            clauses = sat.solver.num_clauses(),
            "sat anchors"
        );
    }

    /// Members of anchor k not connected to the anchor through members.
    /// Any path between them crosses the non-members around either side, so
    /// each such cell leaves, or a cell around its component or around the
    /// anchor's component joins.
    pub(super) fn sat_anchor_consistency(&self, sat: &mut Sat, _parts: &Parts) -> usize {
        let n = self.grid.num_cells();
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
        let mut comp = vec![usize::MAX; n];
        for k in 0..sat.anchors.len() {
            let sel = &value[k];
            comp.iter_mut().for_each(|c| *c = usize::MAX);
            // Components of the members, the anchor's first.
            let mut comps: Vec<Vec<CellId>> = Vec::new();
            let starts = std::iter::once(sat.anchors[k]).chain(0..n);
            for s in starts {
                if !sel[s] || comp[s] != usize::MAX {
                    continue;
                }
                let id = comps.len();
                comp[s] = id;
                let mut list = vec![s];
                let mut i = 0;
                while i < list.len() {
                    let c = list[i];
                    i += 1;
                    for o in self.sat_links(c) {
                        if sel[o] && comp[o] == usize::MAX {
                            comp[o] = id;
                            list.push(o);
                        }
                    }
                }
                comps.push(list);
            }
            if comps.len() <= 1 {
                continue;
            }
            let rim = |cells: &[CellId]| -> Vec<i32> {
                let mut lits: Vec<i32> = cells
                    .iter()
                    .flat_map(|&c| self.sat_links(c))
                    .filter(|&o| !sel[o] && sat.member[k][o] != 0)
                    .map(|o| sat.member[k][o])
                    .collect();
                lits.sort_unstable();
                lits.dedup();
                lits
            };
            let home_rim = rim(&comps[0]);
            for cells in &comps[1..] {
                let own_rim = rim(cells);
                for &c in cells {
                    let y = sat.member[k][c];
                    for r in [&own_rim, &home_rim] {
                        let mut clause = vec![-y];
                        clause.extend_from_slice(r);
                        sat.solver.add_clause(clause);
                        added += 1;
                    }
                }
            }
        }
        added
    }
}
