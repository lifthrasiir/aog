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
        self.merge_counters(&a, &b, lim)
    }

    /// Unary counter of the sum of two unary counters (capped at `lim`),
    /// as in a totalizer node: propagates both ways.
    pub(super) fn merge_counters(&mut self, a: &[i32], b: &[i32], lim: usize) -> Vec<i32> {
        if a.is_empty() || b.is_empty() {
            let mut out = if a.is_empty() { b.to_vec() } else { a.to_vec() };
            out.truncate(lim);
            return out;
        }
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
    pub(super) fn cardinality(
        &mut self,
        lits: &[i32],
        lo: usize,
        hi: usize,
        want: bool,
    ) -> Vec<i32> {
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

    /// Add a clause of "count >= x" facts: (counter, x, positive), with optional guard literals.
    fn count_clause_guarded(&mut self, guards: &[i32], terms: &[(&[i32], isize, bool)]) {
        let mut clause = guards.to_vec();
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

/// Cap for unary counters on unbounded edge-clue anchors (Diff/Inequality/Gemini)
/// so clauses stay lean while staying 100% sound for larger pieces.
const EDGE_COUNTER_CAP: usize = 32;

/// Layered reachability of an exclusive label, see `sat_layered_reach`.
struct Layers {
    member: Vec<i32>,
    /// Grid distance from the label's pinned cells (usize::MAX: none).
    dist: Vec<usize>,
    depth: usize,
    /// `layer[c][t - dist[c]]` for t in dist[c]..depth.
    layer: Vec<Vec<i32>>,
}

impl Layers {
    /// Cell c is a member within t >= dist[c] steps (membership from depth on).
    fn at(&self, c: CellId, t: usize) -> i32 {
        if t >= self.depth {
            self.member[c]
        } else {
            self.layer[c][t - self.dist[c]]
        }
    }
}

/// What an anchor's clue counts.
struct AnchorSpec {
    cell: CellId,
    /// All cells guaranteed to belong to this anchor's piece (always contains `cell`).
    pinned: Vec<CellId>,
    /// One of the anchors every cell belongs to exactly one of.
    label: bool,
    lo: usize,
    hi: usize,
    /// `hi` comes from the anchor's own clue, not only the global bounds.
    hi_own: bool,
    compasses: Vec<(CellId, CompassData)>,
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
    /// clue cell under solitude, the first rose symbol, or distinct area groups),
    /// then the other cells with countable clues and the cells beside edge clues.
    fn sat_anchor_specs(&self) -> Vec<AnchorSpec> {
        let n = self.grid.num_cells();
        let mut label_groups: Vec<(CellId, Vec<CellId>)> = Vec::new();
        let mut pinned_in_labels = vec![false; n];
        if self.puzzle.rules.solitude {
            let mut cs: Vec<CellId> = self
                .puzzle
                .cell_clues
                .iter()
                .map(|cl| cl.cell())
                .filter(|&c| self.grid.cell_exists[c])
                .collect();
            cs.sort_unstable();
            cs.dedup();
            for c in cs {
                pinned_in_labels[c] = true;
                label_groups.push((c, vec![c]));
            }
        } else if self.rose_bits_all != 0 {
            let first = self.rose_bits_all.trailing_zeros() as u8;
            for c in 0..n {
                if self.grid.cell_exists[c] && self.cell_rose_sym[c] == first {
                    pinned_in_labels[c] = true;
                    label_groups.push((c, vec![c]));
                }
            }
        } else if self.prop.same_area_groups {
            let mut by_val: std::collections::BTreeMap<usize, Vec<CellId>> =
                std::collections::BTreeMap::new();
            for cl in &self.puzzle.cell_clues {
                if let CellClue::Area { cell, value } = cl {
                    if self.grid.cell_exists[*cell] {
                        by_val.entry(*value).or_default().push(*cell);
                    }
                }
            }
            for mut cs in by_val.into_values() {
                cs.sort_unstable();
                cs.dedup();
                for &c in &cs {
                    pinned_in_labels[c] = true;
                }
                label_groups.push((cs[0], cs));
            }
        }

        let exclusive = !label_groups.is_empty();
        // Area clues with value > total_cells / 2 must all belong to the exact same piece.
        let mut majority_groups: std::collections::BTreeMap<usize, Vec<CellId>> =
            std::collections::BTreeMap::new();
        let mut in_majority = vec![false; n];
        if !exclusive {
            for cl in &self.puzzle.cell_clues {
                if let CellClue::Area { cell, value } = cl {
                    if self.grid.cell_exists[*cell]
                        && !pinned_in_labels[*cell]
                        && *value * 2 > self.total_cells
                    {
                        majority_groups.entry(*value).or_default().push(*cell);
                        in_majority[*cell] = true;
                    }
                }
            }
        }
        let mut extra: Vec<CellId> = (0..n)
            .filter(|&c| {
                !in_majority[c]
                    && self.cell_clues_indexed[c].iter().any(|&i| {
                        match &self.puzzle.cell_clues[i] {
                            CellClue::Area { .. } | CellClue::Polyomino { .. } => true,
                            CellClue::Compass { compass, .. } => {
                                compass.n.is_some()
                                    || compass.s.is_some()
                                    || compass.e.is_some()
                                    || compass.w.is_some()
                            }
                            _ => false,
                        }
                    })
            })
            .collect();
        let gemini_count = self
            .puzzle
            .edge_clues
            .iter()
            .filter(|cl| matches!(cl.kind, EdgeClueKind::Gemini))
            .count();
        if !exclusive {
            for clue in &self.puzzle.edge_clues {
                // Inequalities and sparse Gemini edges pay for new anchors;
                // dense Diff/Gemini relations only link anchors present anyway.
                let add_ends = matches!(clue.kind, EdgeClueKind::Inequality { .. })
                    || (matches!(clue.kind, EdgeClueKind::Gemini) && gemini_count <= 4);
                if !add_ends {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(clue.edge);
                extra.extend([a, b]);
            }
        }
        extra.retain(|&c| self.grid.cell_exists[c] && !pinned_in_labels[c] && !in_majority[c]);
        extra.sort_unstable();
        extra.dedup();
        let majority_tagged: Vec<(CellId, Vec<CellId>, bool)> = majority_groups
            .into_values()
            .map(|mut cs| {
                cs.sort_unstable();
                cs.dedup();
                (cs[0], cs, false)
            })
            .collect();
        let tagged = label_groups
            .into_iter()
            .map(|(c, pinned)| (c, pinned, true))
            .chain(majority_tagged)
            .chain(extra.into_iter().map(|c| (c, vec![c], false)));
        let mut specs: Vec<AnchorSpec> = tagged
            .map(|(c, pinned, label)| {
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
                    // Upper bound from all existing cells in the clue's connected
                    // non-Cut component.
                    let (ar, ac) = self.grid.cell_pos(c);
                    let (mut an, mut as_, mut asr, mut aw, mut ae, mut asc) = (0, 0, 0, 0, 0, 0);
                    let mut vis = vec![false; n];
                    let mut q = std::collections::VecDeque::from([c]);
                    vis[c] = true;
                    while let Some(u) = q.pop_front() {
                        if u != c {
                            let (r, col) = self.grid.cell_pos(u);
                            if r < ar {
                                an += 1;
                            } else if r > ar {
                                as_ += 1;
                            } else {
                                asr += 1;
                            }
                            if col < ac {
                                aw += 1;
                            } else if col > ac {
                                ae += 1;
                            } else {
                                asc += 1;
                            }
                        }
                        for o in self.sat_links(u) {
                            if !vis[o] {
                                vis[o] = true;
                                q.push_back(o);
                            }
                        }
                    }
                    let hi_ns =
                        1 + asr + cp.n.map_or(an, |v| v.min(an)) + cp.s.map_or(as_, |v| v.min(as_));
                    let hi_we =
                        1 + asc + cp.w.map_or(aw, |v| v.min(aw)) + cp.e.map_or(ae, |v| v.min(ae));
                    hi = hi.min(hi_ns).min(hi_we);
                }
                AnchorSpec {
                    cell: c,
                    pinned,
                    label,
                    lo,
                    hi,
                    hi_own: area.is_some(),
                    compasses: compass.into_iter().map(|cp| (c, cp)).collect(),
                }
            })
            .collect();

        // Tighten exclusive label bounds from the total cell sum.
        if exclusive {
            let sum_lo: usize = specs.iter().filter(|s| s.label).map(|s| s.lo).sum();
            let sum_hi: usize = specs
                .iter()
                .filter(|s| s.label)
                .fold(0usize, |acc, s| acc.saturating_add(s.hi));
            let global_hi = self.eff_max_area.min(self.total_cells);
            for s in &mut specs {
                if !s.label {
                    continue;
                }
                let max_from_sum = self.total_cells.saturating_sub(sum_lo.saturating_sub(s.lo));
                let min_from_sum = self.total_cells.saturating_sub(sum_hi.saturating_sub(s.hi));
                if max_from_sum < s.hi {
                    s.hi = max_from_sum;
                    if s.hi < global_hi {
                        s.hi_own = true;
                    }
                }
                if min_from_sum > s.lo {
                    s.lo = min_from_sum;
                }
            }
        }
        specs
    }

    /// Cells a piece of at most `hi` cells around `a` can reach, by distance
    /// over edges that are not Cut, and within its compass counts.
    fn sat_anchor_reach(&self, spec: &AnchorSpec) -> Vec<bool> {
        let n = self.grid.num_cells();
        let cell_allowed = |c: CellId| -> bool {
            if !self.grid.cell_exists[c] {
                return false;
            }
            for &p in &spec.pinned {
                if c != p
                    && (self.pair_branch.diff_set.contains(&(p, c))
                        || self.pair_branch.diff_set.contains(&(c, p)))
                {
                    return false;
                }
            }
            for &(cc, cp) in &spec.compasses {
                if c == cc {
                    continue;
                }
                let (ar, ac) = self.grid.cell_pos(cc);
                let (r, col) = self.grid.cell_pos(c);
                let need = |lim: Option<usize>, d: usize| lim.is_none_or(|v| d <= v);
                if !(need(cp.n, ar.saturating_sub(r))
                    && need(cp.s, r.saturating_sub(ar))
                    && need(cp.w, ac.saturating_sub(col))
                    && need(cp.e, col.saturating_sub(ac)))
                {
                    return false;
                }
                // If a compass count alone saturates the piece's maximum area,
                // every cell other than the anchor must lie strictly in that half-plane.
                if cp.n.is_some_and(|v| v + 1 == spec.hi) && r >= ar {
                    return false;
                }
                if cp.s.is_some_and(|v| v + 1 == spec.hi) && r <= ar {
                    return false;
                }
                if cp.w.is_some_and(|v| v + 1 == spec.hi) && col >= ac {
                    return false;
                }
                if cp.e.is_some_and(|v| v + 1 == spec.hi) && col <= ac {
                    return false;
                }
            }
            true
        };
        let mut dist = vec![usize::MAX; n];
        let mut queue = std::collections::VecDeque::new();
        for &c in &spec.pinned {
            if cell_allowed(c) {
                dist[c] = 0;
                queue.push_back(c);
            }
        }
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
                if dist[o] == usize::MAX && cell_allowed(o) {
                    dist[o] = dist[c] + 1;
                    queue.push_back(o);
                }
            }
        }
        (0..n).map(|c| dist[c] != usize::MAX).collect()
    }

    /// Eager connectivity of anchor `k`'s members: variable (c, t) says
    /// that c is a member within t steps of a pinned cell, through members.
    /// Membership itself is the top layer t = D, where D bounds the depth
    /// of a piece of at most `spec.hi` cells. Members across a Cut edge are
    /// excluded already, so steps need no edge literals. Unlike the lazy
    /// cuts, unit propagation alone refutes a component cut off from the
    /// pinned cells: its layers fall to false one by one.
    fn sat_layered_reach(&self, sat: &mut Sat, k: usize, spec: &AnchorSpec) -> Option<Layers> {
        let n = self.grid.num_cells();
        let member = sat.member[k].clone();
        // Grid distance from the pinned cells over possible members.
        let mut dist = vec![usize::MAX; n];
        let mut queue = std::collections::VecDeque::new();
        for &p in &spec.pinned {
            if member[p] != 0 && dist[p] == usize::MAX {
                dist[p] = 0;
                queue.push_back(p);
            }
        }
        let mut reached = 0usize;
        while let Some(c) = queue.pop_front() {
            reached += 1;
            for o in self.sat_links(c) {
                if member[o] != 0 && dist[o] == usize::MAX {
                    dist[o] = dist[c] + 1;
                    queue.push_back(o);
                }
            }
        }
        if reached == 0 {
            return None;
        }
        let depth = spec.hi.min(reached).saturating_sub(1);
        // layer[c][t - dist[c]] for t in dist[c]..depth; member[c] above.
        let mut layer: Vec<Vec<i32>> = vec![Vec::new(); n];
        for c in 0..n {
            if member[c] == 0 {
                continue;
            }
            if dist[c] > depth {
                // Beyond any piece's reach (or unreachable): not a member.
                sat.solver.add_clause([-member[c]]);
                continue;
            }
            layer[c] = (dist[c]..depth).map(|_| sat.new_var()).collect();
        }
        let layers = Layers {
            member,
            dist,
            depth,
            layer,
        };
        let (member, dist) = (&layers.member, &layers.dist);
        let at = |c: CellId, t: usize| layers.at(c, t);
        let pinned = |c: CellId| spec.pinned.contains(&c);
        for c in 0..n {
            if member[c] == 0 || dist[c] > depth {
                continue;
            }
            if pinned(c) {
                // Pinned cells are members (by the anchor clauses) at depth 0.
                for &x in &layers.layer[c] {
                    sat.solver.add_clause([x]);
                }
                continue;
            }
            // dist[c] >= 1 here: only pinned cells start the search.
            for t in dist[c]..=depth {
                let x = at(c, t);
                // Monotone: within t steps implies within t + 1.
                if t < depth {
                    sat.solver.add_clause([-x, at(c, t + 1)]);
                }
                // Support: already within t - 1 steps, or a neighbour is.
                let mut clause = vec![-x];
                if t > dist[c] {
                    clause.push(at(c, t - 1));
                }
                for o in self.sat_links(c) {
                    if member[o] != 0 && dist[o] < t {
                        clause.push(at(o, t - 1));
                    }
                }
                sat.solver.add_clause(clause);
            }
        }
        Some(layers)
    }

    /// Areas of exclusive labels as exact unary counters that unit
    /// propagation can do sums with: they add up to the whole grid, each
    /// other anchor bounds the label holding it, and a compass anchor's
    /// directional counts are parts of the label's counter (built as
    /// N + row + S, and again as W + column + E, the two tied equal). The
    /// counters replace the labels' own for the edge clue relations.
    fn sat_label_arithmetic(
        &self,
        sat: &mut Sat,
        specs: &[AnchorSpec],
        label_ks: &[usize],
        counters: &mut [Vec<i32>],
        counter_exact: &mut [bool],
    ) {
        let n = self.grid.num_cells();
        let total = self.total_cells;
        let others: Vec<usize> = (0..specs.len()).filter(|&j| !specs[j].label).collect();
        let compass = others
            .iter()
            .copied()
            .find(|&j| !specs[j].compasses.is_empty());
        // Without a compass the full counters mostly cost: two of
        // 3852638919's clues alone (areas, roses) solve 5-15x slower.
        if compass.is_none() {
            return;
        }
        let mut totals: Vec<Vec<i32>> = Vec::new();
        for &l in label_ks {
            let member = sat.member[l].clone();
            let lits_where = |f: &dyn Fn(usize, usize) -> bool| -> Vec<i32> {
                (0..n)
                    .filter(|&c| {
                        member[c] != 0 && {
                            let (r, col) = self.grid.cell_pos(c);
                            f(r, col)
                        }
                    })
                    .map(|c| member[c])
                    .collect()
            };
            let count = |sat: &mut Sat, lits: &[i32]| -> Vec<i32> {
                if lits.is_empty() {
                    Vec::new()
                } else {
                    sat.totalizer(lits, lits.len())
                }
            };
            let tot = match compass.filter(|&j| member[specs[j].cell] != 0) {
                Some(j) => {
                    let (cc, cp) = specs[j].compasses[0];
                    let (ar, ac) = self.grid.cell_pos(cc);
                    let g = member[cc];
                    let tree =
                        |sat: &mut Sat, axis_row: bool, lo: Option<usize>, hi: Option<usize>| {
                            let key = move |r: usize, col: usize| {
                                if axis_row {
                                    r.cmp(&ar)
                                } else {
                                    col.cmp(&ac)
                                }
                            };
                            let before = count(sat, &lits_where(&|r, c| key(r, c).is_lt()));
                            let mid = count(sat, &lits_where(&|r, c| key(r, c).is_eq()));
                            let after = count(sat, &lits_where(&|r, c| key(r, c).is_gt()));
                            for (part, v) in [(&before, lo), (&after, hi)] {
                                let Some(v) = v else { continue };
                                if v > part.len() {
                                    sat.solver.add_clause([-g]);
                                    continue;
                                }
                                if v >= 1 {
                                    sat.solver.add_clause([-g, part[v - 1]]);
                                }
                                if v < part.len() {
                                    sat.solver.add_clause([-g, -part[v]]);
                                }
                            }
                            let bm = sat.merge_counters(&before, &mid, total);
                            sat.merge_counters(&bm, &after, total)
                        };
                    let t1 = tree(sat, true, cp.n, cp.s);
                    let t2 = tree(sat, false, cp.w, cp.e);
                    for (&x, &y) in t1.iter().zip(&t2) {
                        sat.solver.add_clause([-x, y]);
                        sat.solver.add_clause([x, -y]);
                    }
                    t1
                }
                None => count(sat, &lits_where(&|_, _| true)),
            };
            // Other anchors bound the label holding them.
            for &j in &others {
                let g = member[specs[j].cell];
                if g == 0 {
                    continue;
                }
                let (lo, hi) = (specs[j].lo, specs[j].hi);
                if lo > tot.len() {
                    sat.solver.add_clause([-g]);
                    continue;
                }
                if lo >= 1 {
                    sat.solver.add_clause([-g, tot[lo - 1]]);
                }
                if hi < tot.len() {
                    sat.solver.add_clause([-g, -tot[hi]]);
                }
            }
            if specs[l].lo >= 1 && specs[l].lo <= tot.len() {
                sat.solver.add_clause([tot[specs[l].lo - 1]]);
            }
            if specs[l].hi < tot.len() {
                sat.solver.add_clause([-tot[specs[l].hi]]);
            }
            counters[l] = tot.clone();
            counter_exact[l] = true;
            totals.push(tot);
        }
        // The labels cover the grid.
        let mut sum = totals[0].clone();
        for t in &totals[1..] {
            sum = sat.merge_counters(&sum, t, total + 1);
        }
        if total >= 1 && total <= sum.len() {
            sat.solver.add_clause([sum[total - 1]]);
        } else {
            sat.solver.add_clause([]);
        }
        if total < sum.len() {
            sat.solver.add_clause([-sum[total]]);
        }
    }

    pub(super) fn sat_anchor_clauses(&self, sat: &mut Sat) {
        let mut specs = self.sat_anchor_specs();
        let exclusive = specs.iter().any(|s| s.label);
        if specs.is_empty() {
            return;
        }
        let n = self.grid.num_cells();
        let cells: Vec<CellId> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        let mut reaches: Vec<Vec<bool>> = specs.iter().map(|s| self.sat_anchor_reach(s)).collect();

        // Pigeonhole anchor merge: if two anchors a, b plus a pairwise-disjoint
        // set of anchors disjoint from both a and b would exceed total_cells,
        // then a and b must belong to the exact same piece.
        if !exclusive && specs.len() >= 2 {
            let is_disj =
                |specs: &[AnchorSpec], reaches: &[Vec<bool>], i: usize, j: usize| -> bool {
                    if specs[i].hi < specs[j].lo || specs[j].hi < specs[i].lo {
                        return true;
                    }
                    if specs[j].pinned.iter().any(|&c| !reaches[i][c])
                        || specs[i].pinned.iter().any(|&c| !reaches[j][c])
                    {
                        return true;
                    }
                    for &pa in &specs[i].pinned {
                        for &pb in &specs[j].pinned {
                            if self.pair_branch.diff_set.contains(&(pa, pb))
                                || self.pair_branch.diff_set.contains(&(pb, pa))
                            {
                                return true;
                            }
                        }
                    }
                    false
                };
            loop {
                let mut merged = None;
                let m = specs.len();
                'pair: for a in 0..m {
                    for b in (a + 1)..m {
                        if is_disj(&specs, &reaches, a, b) {
                            continue;
                        }
                        if specs[a].lo + specs[b].lo < self.total_cells / 3 {
                            continue;
                        }
                        let mut cands: Vec<usize> = (0..m)
                            .filter(|&x| {
                                x != a
                                    && x != b
                                    && is_disj(&specs, &reaches, x, a)
                                    && is_disj(&specs, &reaches, x, b)
                            })
                            .collect();
                        cands.sort_unstable_by(|&x, &y| specs[y].lo.cmp(&specs[x].lo));
                        let mut indep: Vec<usize> = Vec::new();
                        let mut sum_lo = specs[a].lo + specs[b].lo;
                        for x in cands {
                            if indep.iter().all(|&y| is_disj(&specs, &reaches, x, y)) {
                                indep.push(x);
                                sum_lo += specs[x].lo;
                                if sum_lo > self.total_cells {
                                    merged = Some((a, b));
                                    break 'pair;
                                }
                            }
                        }
                    }
                }
                let Some((a, b)) = merged else { break };
                let sb = specs.remove(b);
                let rb = reaches.remove(b);
                tracing::info!(
                    cell_a = ?self.grid.cell_pos(specs[a].cell),
                    cell_b = ?self.grid.cell_pos(sb.cell),
                    "pigeonhole anchor merge"
                );
                specs[a].pinned.extend(sb.pinned);
                specs[a].pinned.sort_unstable();
                specs[a].pinned.dedup();
                specs[a].lo = specs[a].lo.max(sb.lo);
                specs[a].hi = specs[a].hi.min(sb.hi);
                specs[a].hi_own |= sb.hi_own;
                specs[a].compasses.extend(sb.compasses);
                for c in 0..n {
                    reaches[a][c] &= rb[c];
                }
            }
            // Refine each anchor's reach by blocking cells pinned to any anchor
            // known to be disjoint from it, and re-running BFS from its own pinned cells.
            let m = specs.len();
            let mut blocked_for_anchor = vec![vec![false; n]; m];
            for i in 0..m {
                for j in 0..m {
                    if i != j && is_disj(&specs, &reaches, i, j) {
                        for &c in &specs[j].pinned {
                            blocked_for_anchor[i][c] = true;
                        }
                    }
                }
            }
            for i in 0..m {
                let mut dist = vec![usize::MAX; n];
                let mut q = std::collections::VecDeque::new();
                for &c in &specs[i].pinned {
                    if reaches[i][c] && !blocked_for_anchor[i][c] {
                        dist[c] = 0;
                        q.push_back(c);
                    }
                }
                while let Some(u) = q.pop_front() {
                    if dist[u] + 1 >= specs[i].hi {
                        continue;
                    }
                    for o in self.sat_links(u) {
                        if dist[o] == usize::MAX && reaches[i][o] && !blocked_for_anchor[i][o] {
                            dist[o] = dist[u] + 1;
                            q.push_back(o);
                        }
                    }
                }
                for c in 0..n {
                    reaches[i][c] = dist[c] != usize::MAX;
                }
            }
        }

        for (spec, reach) in specs.iter().zip(&reaches) {
            let mut row = vec![0i32; n];
            for &c in &cells {
                if reach[c] {
                    row[c] = sat.new_var();
                }
            }
            for &c in &spec.pinned {
                if row[c] != 0 {
                    sat.solver.add_clause([row[c]]);
                } else {
                    sat.solver.add_clause([]);
                }
            }
            sat.anchors.push(spec.cell);
            sat.member.push(row);
        }
        let k_count = specs.len();

        // Every member (including the anchor itself) has a member neighbour
        // when the piece has at least two cells.
        for (k, spec) in specs.iter().enumerate() {
            if spec.lo < 2 {
                continue;
            }
            for &c in &cells {
                let y = sat.member[k][c];
                if y == 0 {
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

        // Static spanning-tree connectivity (parent + binary rank) for anchors
        // with multiple pinned cells or large minimum area so they never waste
        // lazy rounds disconnecting.
        for (k, spec) in specs.iter().enumerate() {
            if exclusive || (spec.pinned.len() < 2 && spec.lo < 10) {
                continue;
            }
            let reach_cells: Vec<CellId> = cells
                .iter()
                .copied()
                .filter(|&c| sat.member[k][c] != 0)
                .collect();
            let max_depth = spec.hi.min(reach_cells.len());
            if max_depth <= 2 {
                continue;
            }
            let bits = (usize::BITS - max_depth.leading_zeros()) as usize;
            let mut rank: Vec<Vec<i32>> = vec![Vec::new(); n];
            for &c in &reach_cells {
                rank[c] = (0..bits).map(|_| sat.new_var()).collect();
            }
            let root = spec.cell;
            for &rb in &rank[root] {
                sat.solver.add_clause([-rb]);
            }
            for &c in &reach_cells {
                if c == root {
                    continue;
                }
                let yc = sat.member[k][c];
                let nbs: Vec<CellId> = self
                    .sat_links(c)
                    .filter(|&o| sat.member[k][o] != 0)
                    .collect();
                let mut parent_clause = vec![-yc];
                for o in nbs {
                    let p = sat.new_var();
                    parent_clause.push(p);
                    sat.solver.add_clause([-p, sat.member[k][o]]);
                    // p => rank[c] > rank[o] (strictly greater, LSB to MSB).
                    let mut prev_gt = 0i32;
                    for b in 0..bits {
                        let rc = rank[c][b];
                        let ro = rank[o][b];
                        let gt = if b + 1 == bits { p } else { sat.new_var() };
                        if b == 0 {
                            sat.solver.add_clause([-gt, rc]);
                            sat.solver.add_clause([-gt, -ro]);
                        } else {
                            sat.solver.add_clause([-gt, rc, -ro]);
                            sat.solver.add_clause([-gt, rc, prev_gt]);
                            sat.solver.add_clause([-gt, -ro, prev_gt]);
                        }
                        prev_gt = gt;
                    }
                }
                sat.solver.add_clause(parent_clause);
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

        let label_ks: Vec<usize> = (0..k_count).filter(|&k| specs[k].label).collect();
        if exclusive {
            let layers: Vec<Option<Layers>> = (0..k_count)
                .map(|k| {
                    specs[k]
                        .label
                        .then(|| self.sat_layered_reach(sat, k, &specs[k]))
                        .flatten()
                })
                .collect();
            sat.labels_connected = true;
            // Labels are whole pieces, so another anchor's piece is exactly
            // the label holding its cell, and its area bound caps the depth.
            for j in (0..k_count).filter(|&j| !specs[j].label) {
                for &l in &label_ks {
                    let g = sat.member[l][specs[j].cell];
                    if g == 0 {
                        continue;
                    }
                    if let Some(ly) = &layers[l] {
                        let t = specs[j].hi.saturating_sub(1);
                        if t < ly.depth {
                            for &c in &cells {
                                if ly.member[c] == 0 {
                                    continue;
                                }
                                if ly.dist[c] > t {
                                    sat.solver.add_clause([-g, -ly.member[c]]);
                                } else {
                                    sat.solver.add_clause([-g, -ly.member[c], ly.at(c, t)]);
                                }
                            }
                        }
                    }
                    for &c in &cells {
                        let (yl, yj) = (sat.member[l][c], sat.member[j][c]);
                        match (yl, yj) {
                            (0, 0) => {}
                            (0, _) => sat.solver.add_clause([-g, -yj]),
                            (_, 0) => sat.solver.add_clause([-g, -yl]),
                            _ => {
                                sat.solver.add_clause([-g, -yl, yj]);
                                sat.solver.add_clause([-g, yl, -yj]);
                            }
                        }
                    }
                }
            }
        }
        if exclusive {
            for &c in &cells {
                let ys: Vec<i32> = label_ks
                    .iter()
                    .map(|&k| sat.member[k][c])
                    .filter(|&y| y != 0)
                    .collect();
                sat.solver.add_clause(ys.clone());
                sat.cardinality(&ys, 1, 1, false);
            }
            // Planar topology: no 2x2 square can have a checkerboard of two
            // pieces (nw == se != ne == sw), since both pieces cannot stay
            // connected across a Jordan curve.
            if label_ks.len() == 2 {
                let k0 = label_ks[0];
                for r in 0..self.grid.rows.saturating_sub(1) {
                    for col in 0..self.grid.cols.saturating_sub(1) {
                        let nw = self.grid.cell_id(r, col);
                        let ne = self.grid.cell_id(r, col + 1);
                        let sw = self.grid.cell_id(r + 1, col);
                        let se = self.grid.cell_id(r + 1, col + 1);
                        if !self.grid.cell_exists[nw]
                            || !self.grid.cell_exists[ne]
                            || !self.grid.cell_exists[sw]
                            || !self.grid.cell_exists[se]
                        {
                            continue;
                        }
                        let (a, b, c, d) = (
                            sat.member[k0][nw],
                            sat.member[k0][ne],
                            sat.member[k0][sw],
                            sat.member[k0][se],
                        );
                        if a != 0 && b != 0 && c != 0 && d != 0 {
                            sat.solver.add_clause([-a, b, c, -d]);
                            sat.solver.add_clause([a, -b, -c, d]);
                        }
                    }
                }
                // On a full rectangle split into 2 connected pieces, the outer
                // perimeter can have at most 2 color transitions (Jordan curve).
                if self.grid.rows >= 2
                    && self.grid.cols >= 2
                    && self.total_cells == self.grid.rows * self.grid.cols
                {
                    let (rows, cols) = (self.grid.rows, self.grid.cols);
                    let mut perim = Vec::with_capacity(2 * (rows + cols - 2));
                    for c in 0..cols {
                        perim.push(self.grid.cell_id(0, c));
                    }
                    for r in 1..rows {
                        perim.push(self.grid.cell_id(r, cols - 1));
                    }
                    for c in (0..cols - 1).rev() {
                        perim.push(self.grid.cell_id(rows - 1, c));
                    }
                    for r in (1..rows - 1).rev() {
                        perim.push(self.grid.cell_id(r, 0));
                    }
                    let mut trans = Vec::with_capacity(perim.len());
                    for i in 0..perim.len() {
                        let a = perim[i];
                        let b = perim[(i + 1) % perim.len()];
                        if let Some(e) = self.grid.edge_between(a, b) {
                            if sat.var[e] != 0 {
                                trans.push(sat.lit(e, true));
                            }
                        }
                    }
                    sat.cardinality(&trans, 0, 2, false);
                }
            }
            if (3..=8).contains(&label_ks.len()) {
                // No 2x2 checkerboard of any two labels either (see above).
                for r in 0..self.grid.rows.saturating_sub(1) {
                    for col in 0..self.grid.cols.saturating_sub(1) {
                        let nw = self.grid.cell_id(r, col);
                        let ne = self.grid.cell_id(r, col + 1);
                        let sw = self.grid.cell_id(r + 1, col);
                        let se = self.grid.cell_id(r + 1, col + 1);
                        if [nw, ne, sw, se].iter().any(|&c| !self.grid.cell_exists[c]) {
                            continue;
                        }
                        for &k in &label_ks {
                            for &j in &label_ks {
                                let m = |l: usize, c: CellId| sat.member[l][c];
                                let lits = [m(k, nw), m(k, se), m(j, ne), m(j, sw)];
                                if k != j && lits.iter().all(|&y| y != 0) {
                                    sat.solver.add_clause(lits.map(|y| -y));
                                }
                            }
                        }
                    }
                }
            }
            // Exact watchtower diagonal equivalence: two cells share a piece iff
            // they carry the same exclusive label.
            for &(v, a, b) in &sat.diagonals {
                for &k in &label_ks {
                    let (ya, yb) = (sat.member[k][a], sat.member[k][b]);
                    if ya != 0 && yb != 0 {
                        sat.solver.add_clause([-ya, -yb, v]);
                        sat.solver.add_clause([-v, -ya, yb]);
                        sat.solver.add_clause([-v, -yb, ya]);
                    } else if ya != 0 {
                        sat.solver.add_clause([-v, -ya]);
                    } else if yb != 0 {
                        sat.solver.add_clause([-v, -yb]);
                    }
                }
            }
        }
        // Anchors whose areas cannot agree, cannot reach each other, or are
        // known incompatible are in different pieces, so their cell sets are
        // completely disjoint. Otherwise enforce symmetry of anchor membership
        // (and full same-or-disjoint coupling for large-area pairs).
        for k in 0..k_count {
            for j in (k + 1)..k_count {
                let ykj = sat.member[k][specs[j].cell];
                let yjk = sat.member[j][specs[k].cell];
                let disjoint = ykj == 0
                    || yjk == 0
                    || specs[j].pinned.iter().any(|&c| sat.member[k][c] == 0)
                    || specs[k].pinned.iter().any(|&c| sat.member[j][c] == 0)
                    || specs[k].hi < specs[j].lo
                    || specs[j].hi < specs[k].lo
                    || specs[k].pinned.iter().any(|&pa| {
                        specs[j].pinned.iter().any(|&pb| {
                            self.pair_branch.diff_set.contains(&(pa, pb))
                                || self.pair_branch.diff_set.contains(&(pb, pa))
                        })
                    });
                if disjoint {
                    for &c in &cells {
                        let (yk, yj) = (sat.member[k][c], sat.member[j][c]);
                        if yk != 0 && yj != 0 {
                            sat.solver.add_clause([-yk, -yj]);
                        }
                    }
                } else {
                    // Symmetry: anchor j is in anchor k's piece iff k is in j's piece.
                    sat.solver.add_clause([-ykj, yjk]);
                    sat.solver.add_clause([-yjk, ykj]);
                    // For large pairs that could fill much of the grid, enforce
                    // that their cell sets are either identical or completely disjoint.
                    if !exclusive && specs[k].lo + specs[j].lo >= self.total_cells / 2 {
                        let same = ykj;
                        for &c in &cells {
                            let (yk, yj) = (sat.member[k][c], sat.member[j][c]);
                            if yk != 0 && yj != 0 {
                                sat.solver.add_clause([-same, -yk, yj]);
                                sat.solver.add_clause([-same, yk, -yj]);
                                sat.solver.add_clause([same, -yk, -yj]);
                            } else if yk != 0 {
                                sat.solver.add_clause([-same, -yk]);
                            } else if yj != 0 {
                                sat.solver.add_clause([-same, -yj]);
                            }
                        }
                    }
                }
            }
            for &(a, b) in &self.pair_branch.diffs {
                let (ya, yb) = (sat.member[k][a], sat.member[k][b]);
                if ya != 0 && yb != 0 {
                    sat.solver.add_clause([-ya, -yb]);
                }
            }
        }

        // Size separation among fixed-area exclusive labels: adjacent cells
        // cannot belong to two distinct labels of the same exact area.
        if exclusive && self.puzzle.rules.size_separation {
            let mut by_area: std::collections::HashMap<usize, Vec<usize>> =
                std::collections::HashMap::new();
            for &k in &label_ks {
                if specs[k].lo == specs[k].hi {
                    by_area.entry(specs[k].lo).or_default().push(k);
                }
            }
            for ks in by_area.values() {
                if ks.len() < 2 {
                    continue;
                }
                let mut has_area = vec![0i32; n];
                for &c in &cells {
                    let ys: Vec<i32> = ks
                        .iter()
                        .map(|&k| sat.member[k][c])
                        .filter(|&y| y != 0)
                        .collect();
                    if !ys.is_empty() {
                        let v = sat.new_var();
                        has_area[c] = v;
                        for y in ys {
                            sat.solver.add_clause([-y, v]);
                        }
                    }
                }
                for &e in &sat.real {
                    let (a, b) = self.grid.edge_cells(e);
                    if has_area[a] != 0 && has_area[b] != 0 {
                        sat.solver
                            .add_clause([-has_area[a], -has_area[b], sat.lit(e, false)]);
                    }
                }
            }
        }

        let index: std::collections::HashMap<CellId, usize> =
            specs.iter().enumerate().map(|(k, s)| (s.cell, k)).collect();
        let has_area_edge_clue = self
            .puzzle
            .edge_clues
            .iter()
            .any(|cl| !matches!(cl.kind, EdgeClueKind::Delta));
        let mut related: std::collections::HashSet<usize> = self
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
        if exclusive && has_area_edge_clue && label_ks.len() <= 12 {
            for &k in &label_ks {
                if specs[k].lo < specs[k].hi {
                    related.insert(k);
                }
            }
        }
        let mut counters: Vec<Vec<i32>> = vec![Vec::new(); k_count];
        let mut counter_exact = vec![false; k_count];
        // When exclusive labels partition the grid and every label except the
        // largest has a fixed exact area, that largest label's area is already
        // determined by the others; skip its totalizer unless an edge clue needs it.
        let skip_complement_label = if exclusive && label_ks.len() >= 2 {
            let largest = *label_ks.iter().max_by_key(|&&k| specs[k].hi).unwrap();
            let others_exact = label_ks
                .iter()
                .all(|&k| k == largest || specs[k].lo == specs[k].hi);
            let others_sum: usize = label_ks
                .iter()
                .filter(|&&k| k != largest)
                .map(|&k| specs[k].lo)
                .sum();
            let rem = self.total_cells.saturating_sub(others_sum);
            if others_exact
                && !related.contains(&largest)
                && specs[largest].lo == rem
                && specs[largest].hi == rem
            {
                Some(largest)
            } else {
                None
            }
        } else {
            None
        };
        for (k, spec) in specs.iter().enumerate() {
            let all: Vec<i32> = cells
                .iter()
                .map(|&c| sat.member[k][c])
                .filter(|&y| y != 0)
                .collect();
            // A loose global upper bound costs a large counter for little.
            let want = related.contains(&k);
            let hi = if spec.hi_own || spec.hi <= LOOSE_AREA {
                spec.hi
            } else {
                usize::MAX
            };
            // Directional compass cardinalities already enforce a lower bound
            // on total cells; skip the redundant full-set counter when no upper
            // bound or external counter is needed.
            let compass_implies_lo = spec.compasses.iter().any(|&(_, cp)| {
                let dir_lo = (cp.n.unwrap_or(0) + cp.s.unwrap_or(0) + 1)
                    .max(cp.w.unwrap_or(0) + cp.e.unwrap_or(0) + 1);
                !want && hi >= all.len() && spec.lo <= dir_lo
            });
            if skip_complement_label != Some(k) && !compass_implies_lo {
                if want && hi >= all.len() && !exclusive && all.len() > EDGE_COUNTER_CAP {
                    // Sound partial counter capped at EDGE_COUNTER_CAP.
                    let lim = EDGE_COUNTER_CAP.max(spec.lo).min(all.len());
                    let out = sat.totalizer(&all, lim);
                    if spec.lo >= 1 && spec.lo <= out.len() {
                        sat.solver.add_clause([out[spec.lo - 1]]);
                    }
                    counter_exact[k] = lim >= all.len();
                    counters[k] = out;
                } else {
                    counters[k] = sat.cardinality(&all, spec.lo, hi, want);
                    counter_exact[k] = true;
                }
            }
            let mut seen_dir: std::collections::HashSet<(Vec<i32>, usize)> =
                std::collections::HashSet::new();
            for &(cc, cp) in &spec.compasses {
                let (ar, ac) = self.grid.cell_pos(cc);
                for (count, dir) in [(cp.n, 0), (cp.s, 1), (cp.w, 2), (cp.e, 3)] {
                    let Some(v) = count else { continue };
                    let mut pinned_in_dir = 0usize;
                    let mut lits = Vec::new();
                    for &c in &cells {
                        let (r, col) = self.grid.cell_pos(c);
                        let in_dir = match dir {
                            0 => r < ar,
                            1 => r > ar,
                            2 => col < ac,
                            _ => col > ac,
                        };
                        if !in_dir {
                            continue;
                        }
                        if spec.pinned.binary_search(&c).is_ok() {
                            pinned_in_dir += 1;
                        } else {
                            let y = sat.member[k][c];
                            if y != 0 {
                                lits.push(y);
                            }
                        }
                    }
                    if pinned_in_dir > v {
                        sat.solver.add_clause([]);
                        continue;
                    }
                    let rem = v - pinned_in_dir;
                    if seen_dir.insert((lits.clone(), rem)) {
                        sat.cardinality(&lits, rem, rem, false);
                    }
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
        if exclusive && (2..=8).contains(&label_ks.len()) {
            self.sat_label_arithmetic(sat, &specs, &label_ks, &mut counters, &mut counter_exact);
        }

        let add_edge_area_rel = |sat: &mut Sat,
                                 guards: &[i32],
                                 kind: EdgeClueKind,
                                 ca: &[i32],
                                 exact_a: bool,
                                 cb: &[i32],
                                 exact_b: bool| {
            let la = ca.len() as isize;
            let lb = cb.len() as isize;
            let top = self.total_cells as isize + 1;
            match kind {
                EdgeClueKind::Delta => {}
                EdgeClueKind::Gemini => {
                    let lim = if exact_a && exact_b {
                        top
                    } else if exact_a || exact_b {
                        la.min(lb) + 1
                    } else {
                        la.min(lb)
                    };
                    for x in 2..=lim {
                        if (x <= la || exact_a) && (x <= lb || exact_b) {
                            sat.count_clause_guarded(guards, &[(ca, x, false), (cb, x, true)]);
                            sat.count_clause_guarded(guards, &[(cb, x, false), (ca, x, true)]);
                        }
                    }
                }
                EdgeClueKind::Inequality { smaller_first } => {
                    let (lo, elo, hi, ehi) = if smaller_first {
                        (ca, exact_a, cb, exact_b)
                    } else {
                        (cb, exact_b, ca, exact_a)
                    };
                    let llo = lo.len() as isize;
                    let lhi = hi.len() as isize;
                    for x in 1..=top {
                        if (x <= llo || elo) && (x < lhi || ehi) {
                            sat.count_clause_guarded(guards, &[(lo, x, false), (hi, x + 1, true)]);
                        }
                    }
                }
                EdgeClueKind::Diff { value } => {
                    let d = value as isize;
                    for x in 1..=top {
                        // |a - b| <= d: a >= x => b >= x - d (and vice versa).
                        if (x <= la || exact_a) && (x - d <= lb || exact_b) {
                            sat.count_clause_guarded(guards, &[(ca, x, false), (cb, x - d, true)]);
                        }
                        if (x <= lb || exact_b) && (x - d <= la || exact_a) {
                            sat.count_clause_guarded(guards, &[(cb, x, false), (ca, x - d, true)]);
                        }
                        // a = x => b <= x - d or b >= x + d.
                        if (x < la || exact_a)
                            && (x - d < lb || exact_b)
                            && (x + d <= lb || exact_b)
                        {
                            sat.count_clause_guarded(
                                guards,
                                &[
                                    (ca, x, false),
                                    (ca, x + 1, true),
                                    (cb, x - d + 1, false),
                                    (cb, x + d, true),
                                ],
                            );
                        }
                        // b = x => a <= x - d or a >= x + d.
                        if (x < lb || exact_b)
                            && (x - d < la || exact_a)
                            && (x + d <= la || exact_a)
                        {
                            sat.count_clause_guarded(
                                guards,
                                &[
                                    (cb, x, false),
                                    (cb, x + 1, true),
                                    (ca, x - d + 1, false),
                                    (ca, x + d, true),
                                ],
                            );
                        }
                    }
                }
            }
        };

        // Areas across edge clues.
        for clue in &self.puzzle.edge_clues {
            if matches!(clue.kind, EdgeClueKind::Delta) {
                continue;
            }
            let (a, b) = self.grid.edge_cells(clue.edge);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            if let (Some(&ka), Some(&kb)) = (index.get(&a), index.get(&b)) {
                if !counters[ka].is_empty() && !counters[kb].is_empty() {
                    let (ca, cb) = (counters[ka].clone(), counters[kb].clone());
                    add_edge_area_rel(
                        sat,
                        &[],
                        clue.kind,
                        &ca,
                        counter_exact[ka],
                        &cb,
                        counter_exact[kb],
                    );
                    continue;
                }
            }
            if exclusive {
                for &ka in &label_ks {
                    let ya = sat.member[ka][a];
                    if ya == 0 {
                        continue;
                    }
                    let (loa, hia) = (specs[ka].lo, specs[ka].hi);
                    for &kb in &label_ks {
                        if ka == kb {
                            continue;
                        }
                        let yb = sat.member[kb][b];
                        if yb == 0 {
                            continue;
                        }
                        let (lob, hib) = (specs[kb].lo, specs[kb].hi);
                        let feasible = match clue.kind {
                            EdgeClueKind::Delta => true,
                            EdgeClueKind::Gemini => hia >= lob && hib >= loa,
                            EdgeClueKind::Inequality { smaller_first } => {
                                if smaller_first {
                                    loa < hib
                                } else {
                                    lob < hia
                                }
                            }
                            EdgeClueKind::Diff { value } => {
                                (loa <= hib + value && hia >= lob + value)
                                    || (lob <= hia + value && hib >= loa + value)
                            }
                        };
                        if !feasible {
                            sat.solver.add_clause([-ya, -yb]);
                        } else if label_ks.len() <= 12 && (loa < hia || lob < hib) {
                            let ca = counters[ka].clone();
                            let cb = counters[kb].clone();
                            if !ca.is_empty() && !cb.is_empty() {
                                let g = sat.new_var();
                                sat.solver.add_clause([-ya, -yb, g]);
                                add_edge_area_rel(
                                    sat,
                                    &[-g],
                                    clue.kind,
                                    &ca,
                                    counter_exact[ka],
                                    &cb,
                                    counter_exact[kb],
                                );
                            }
                        }
                    }
                }
            }
        }
        tracing::info!(
            anchors = k_count,
            labels = label_ks.len(),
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
            // Cells that may join anchor k: paths are confined to them.
            let open = |c: CellId| sat.member[k][c] != 0;
            // A minimal separator between `inner` and `outer` (selected cell
            // sets with no selected path between them): the unselected rim
            // cells of `inner` next to what `outer` reaches without
            // crossing that rim. Any path from `outer` to `inner` meets the
            // rim first at such a cell, so a clause over them is valid, and
            // shorter than one over the whole rim.
            let separator = |inner: &[CellId], outer: &[CellId]| -> Vec<i32> {
                let mut mark = vec![0u8; n]; // 1: inner, 2: rim, 3: reached, 4: used
                for &c in inner {
                    mark[c] = 1;
                }
                for &c in inner {
                    for o in self.sat_links(c) {
                        if mark[o] == 0 && !sel[o] && open(o) {
                            mark[o] = 2;
                        }
                    }
                }
                let mut list: Vec<CellId> = Vec::new();
                for &c in outer {
                    if mark[c] == 0 {
                        mark[c] = 3;
                        list.push(c);
                    }
                }
                let mut i = 0;
                let mut lits: Vec<i32> = Vec::new();
                while i < list.len() {
                    let c = list[i];
                    i += 1;
                    for o in self.sat_links(c) {
                        if !open(o) {
                            continue;
                        }
                        match mark[o] {
                            0 => {
                                mark[o] = 3;
                                list.push(o);
                            }
                            2 => {
                                mark[o] = 4;
                                lits.push(sat.member[k][o]);
                            }
                            _ => {}
                        }
                    }
                }
                lits
            };
            tracing::debug!(
                anchor = k,
                cell = ?self.grid.cell_pos(sat.anchors[k]),
                comps = comps.len(),
                home_sz = comps[0].len(),
                other_sz = comps[1..].iter().map(|c| c.len()).sum::<usize>(),
                "sat anchor disconnected"
            );
            for cells in &comps[1..] {
                let own_rim = separator(cells, &comps[0]);
                let home_rim = separator(&comps[0], cells);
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
