//! Membership encoding of LL (first DLC) clues for the SAT backend.
//!
//! Each balance or anchor clue gets a variable per cell, "this cell lies in
//! the piece of the clue cell", kept equal across Uncut edges and
//! crossbridges. The membership then holds the clue's piece and possibly
//! other whole pieces; those are excluded lazily (`sat_ll_consistency`).
//! On top of it, balance compares two cardinalities and an anchor asks for
//! one member touching the glass. Unlike `sat_anchor`, this works with
//! crossbridges.

use super::sat::Sat;
use super::Solver;
use crate::polyomino;
use crate::types::*;

pub(super) struct Membership {
    pub(super) anchor: CellId,
    /// Variable per cell (0: never a member).
    pub(super) var: Vec<i32>,
}

impl Solver {
    /// Cells a piece of at most `eff_max_area` cells around `a` may reach.
    fn sat_ll_reach(&self, a: CellId) -> Vec<usize> {
        let n = self.grid.num_cells();
        let mut dist = vec![usize::MAX; n];
        let mut queue = std::collections::VecDeque::from([a]);
        dist[a] = 0;
        let hi = self.eff_max_area.min(self.total_cells.max(1));
        while let Some(c) = queue.pop_front() {
            if dist[c] + 1 >= hi {
                continue;
            }
            let mut next: Vec<CellId> = self.bridge_adj[c].clone();
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if self.edges[e] == EdgeState::Cut {
                    continue;
                }
                let (x, y) = self.grid.edge_cells(e);
                let o = if x == c { y } else { x };
                if self.grid.cell_exists[o] {
                    next.push(o);
                }
            }
            for o in next {
                if dist[o] == usize::MAX {
                    dist[o] = dist[c] + 1;
                    queue.push_back(o);
                }
            }
        }
        dist
    }

    fn sat_ll_membership(&self, sat: &mut Sat, a: CellId) -> Membership {
        let n = self.grid.num_cells();
        let dist = self.sat_ll_reach(a);
        let mut var = vec![0i32; n];
        for c in 0..n {
            if dist[c] != usize::MAX {
                var[c] = sat.new_var();
            }
        }
        sat.solver.add_clause([var[a]]);
        for &e in &sat.real.clone() {
            let (x, y) = self.grid.edge_cells(e);
            let cut = sat.lit(e, true);
            match (var[x], var[y]) {
                (0, 0) => {}
                (mx, 0) => sat.solver.add_clause([cut, -mx]),
                (0, my) => sat.solver.add_clause([cut, -my]),
                (mx, my) => {
                    sat.solver.add_clause([cut, -mx, my]);
                    sat.solver.add_clause([cut, mx, -my]);
                    // Cells of one piece are never split.
                    sat.solver.add_clause([-cut, -mx, -my]);
                }
            }
        }
        for &(x, y) in &self.bridges {
            match (var[x], var[y]) {
                (0, 0) => {}
                (mx, 0) => sat.solver.add_clause([-mx]),
                (0, my) => sat.solver.add_clause([-my]),
                (mx, my) => {
                    sat.solver.add_clause([-mx, my]);
                    sat.solver.add_clause([mx, -my]);
                }
            }
        }
        // Support: a member other than `a` is joined to a neighbour (which
        // is then a member too), so no single cell is an island.
        for c in 0..n {
            if var[c] == 0 || c == a || !self.bridge_adj[c].is_empty() {
                continue;
            }
            let mut clause = vec![-var[c]];
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (x, y) = self.grid.edge_cells(e);
                let o = if x == c { y } else { x };
                if sat.var[e] != 0 && var[o] != 0 {
                    clause.push(sat.lit(e, false));
                }
            }
            sat.solver.add_clause(clause);
        }
        Membership { anchor: a, var }
    }

    /// Membership of the clue cell `cell`, which no other clue cell shares
    /// under solitude.
    fn sat_ll_member(&self, sat: &mut Sat, cell: CellId) -> Membership {
        let m = self.sat_ll_membership(sat, cell);
        if self.puzzle.rules.solitude {
            for (c, &v) in m.var.iter().enumerate() {
                if v != 0 && c != cell && self.has_any_clue[c] {
                    sat.solver.add_clause([-v]);
                }
            }
        }
        m
    }

    /// Cell at the position of `c` shifted by `d`, if it exists.
    fn sat_ll_shift(&self, c: CellId, d: (i32, i32)) -> Option<CellId> {
        let (r, col) = self.grid.cell_pos(c);
        let (r, col) = (r as i32 + d.0, col as i32 + d.1);
        if r < 0 || col < 0 || r >= self.grid.rows as i32 || col >= self.grid.cols as i32 {
            return None;
        }
        let o = self.grid.cell_id(r as usize, col as usize);
        self.grid.cell_exists[o].then_some(o)
    }

    /// Offsets `d` such that the piece of `b` may be the piece of `a`
    /// shifted by `d`: `b - d` is then in the piece of `a`.
    fn sat_ll_offsets(&self, ma: &Membership, b: CellId) -> Vec<(i32, i32)> {
        let (br, bc) = self.grid.cell_pos(b);
        (0..ma.var.len())
            .filter(|&x| ma.var[x] != 0)
            .map(|x| {
                let (xr, xc) = self.grid.cell_pos(x);
                (br as i32 - xr as i32, bc as i32 - xc as i32)
            })
            .collect()
    }

    /// Replica clues on memberships. A tag of each letter is compared with
    /// the others: a tag of the same letter shares its piece or has the piece
    /// shifted by one of the offsets; a tag of another letter has a piece
    /// that differs from every shift. Comparing with one tag per letter is
    /// enough, as the pieces of a letter are shifts of each other. Under
    /// meticulous a shift must also keep the etching, which is fixed per
    /// cell: a cell whose image differs in etching rules the shift out.
    fn sat_ll_replicas(&self, sat: &mut Sat) {
        let meticulous = self.puzzle.rules.meticulous;
        let etch_differs = |x: CellId, y: CellId| {
            meticulous && self.puzzle.is_etched(x) != self.puzzle.is_etched(y)
        };
        let mut letters: std::collections::BTreeMap<u8, Vec<usize>> = Default::default();
        for clue in &self.puzzle.cell_clues {
            if let CellClue::Replica { cell, letter } = *clue {
                if self.grid.cell_exists[cell] {
                    let m = self.sat_ll_member(sat, cell);
                    letters
                        .entry(letter)
                        .or_default()
                        .push(sat.ll_members.len());
                    sat.ll_members.push(m);
                }
            }
        }
        let reps: Vec<usize> = letters.values().map(|ids| ids[0]).collect();
        for ids in letters.values() {
            let r = ids[0];
            for &t in &ids[1..] {
                let (mr, mt) = (&sat.ll_members[r], &sat.ll_members[t]);
                let (rv, tv, anchor) = (mr.var.clone(), mt.var.clone(), mt.anchor);
                let offsets = self.sat_ll_offsets(mr, anchor);
                let mut some = vec![rv[anchor]];
                for d in offsets {
                    let o = sat.new_var();
                    some.push(o);
                    // o: the piece of t is that of r shifted by d.
                    for x in 0..rv.len() {
                        if rv[x] != 0 {
                            match self.sat_ll_shift(x, d) {
                                Some(y) if tv[y] != 0 && !etch_differs(x, y) => {
                                    sat.solver.add_clause([-o, -rv[x], tv[y]])
                                }
                                _ => sat.solver.add_clause([-o, -rv[x]]),
                            }
                        }
                        if tv[x] != 0 {
                            match self.sat_ll_shift(x, (-d.0, -d.1)).map(|y| rv[y]) {
                                Some(ry) if ry != 0 => sat.solver.add_clause([-o, -tv[x], ry]),
                                _ => sat.solver.add_clause([-o, -tv[x]]),
                            }
                        }
                    }
                }
                some.retain(|&v| v != 0);
                sat.solver.add_clause(some);
            }
        }
        for (i, &a) in reps.iter().enumerate() {
            for &b in &reps[i + 1..] {
                let (ma, mb) = (&sat.ll_members[a], &sat.ll_members[b]);
                let (av, bv, anchor) = (ma.var.clone(), mb.var.clone(), mb.anchor);
                if av[anchor] != 0 {
                    sat.solver.add_clause([-av[anchor]]);
                }
                for d in self.sat_ll_offsets(ma, anchor) {
                    // Some cell x is in exactly one of piece(a) and piece(b) - d.
                    let mut differ = Vec::new();
                    for x in 0..av.len() {
                        let shifted = self.sat_ll_shift(x, d);
                        if av[x] != 0 && shifted.is_some_and(|y| etch_differs(x, y)) {
                            // Same cells there would still differ in etching.
                            differ.push(av[x]);
                        }
                        let y = shifted.map_or(0, |y| bv[y]);
                        match (av[x], y) {
                            (0, 0) => {}
                            (u, 0) | (0, u) => differ.push(u),
                            (u, v) => {
                                let z = sat.new_var();
                                sat.solver.add_clause([-z, u, v]);
                                sat.solver.add_clause([-z, -u, -v]);
                                differ.push(z);
                            }
                        }
                        // Cells of piece(b) shifted off the grid.
                        if bv[x] != 0 && self.sat_ll_shift(x, (-d.0, -d.1)).is_none() {
                            differ.push(bv[x]);
                        }
                    }
                    sat.solver.add_clause(differ);
                }
            }
        }
    }

    /// Unary count of `lits` (output i: at least i + 1 are true).
    fn sat_ll_count(sat: &mut Sat, lits: &[i32]) -> Vec<i32> {
        if lits.is_empty() {
            Vec::new()
        } else {
            sat.totalizer(lits, lits.len())
        }
    }

    /// The members of one kind form `shape`, given that they are as many
    /// as its cells: they hold one of its placements on cells of that kind
    /// (as etching is fixed, these are few).
    fn sat_ll_placements(&self, sat: &mut Sat, m: &Membership, etched: bool, shape: &Shape) {
        let (rows, cols) = (self.grid.rows as i32, self.grid.cols as i32);
        let mut placements: Vec<Vec<i32>> = Vec::new();
        for o in polyomino::orientations(&shape.cells) {
            for dr in -rows..rows {
                for dc in -cols..cols {
                    let lits: Option<Vec<i32>> = o
                        .iter()
                        .map(|&(r, c)| {
                            let (r, c) = (r + dr, c + dc);
                            if r < 0 || c < 0 || r >= rows || c >= cols {
                                return None;
                            }
                            let id = self.grid.cell_id(r as usize, c as usize);
                            (self.grid.cell_exists[id]
                                && self.puzzle.is_etched(id) == etched
                                && m.var[id] != 0)
                                .then_some(m.var[id])
                        })
                        .collect();
                    if let Some(mut lits) = lits {
                        lits.sort_unstable();
                        if !placements.contains(&lits) {
                            placements.push(lits);
                        }
                    }
                }
            }
        }
        let mut any = Vec::with_capacity(placements.len());
        for lits in placements {
            let s = sat.new_var();
            for l in lits {
                sat.solver.add_clause([-s, l]);
            }
            any.push(s);
        }
        sat.solver.add_clause(any);
    }

    /// Exactly `value` members among the cells `pick` admits.
    fn sat_ll_exactly(sat: &mut Sat, m: &Membership, value: usize, pick: impl Fn(CellId) -> bool) {
        let lits: Vec<i32> = (0..m.var.len())
            .filter(|&c| m.var[c] != 0 && pick(c))
            .map(|c| m.var[c])
            .collect();
        let cnt = Self::sat_ll_count(sat, &lits);
        if value > cnt.len() {
            sat.solver.add_clause([]);
        } else {
            if value > 0 {
                sat.solver.add_clause([cnt[value - 1]]);
            }
            if value < cnt.len() {
                sat.solver.add_clause([-cnt[value]]);
            }
        }
    }

    /// Unary counts `x` > `y`.
    fn sat_ll_more(sat: &mut Sat, x: &[i32], y: &[i32]) {
        match x.first() {
            Some(&v) => sat.solver.add_clause([v]),
            None => sat.solver.add_clause([]),
        }
        for (j, &yj) in y.iter().enumerate() {
            match x.get(j + 1) {
                Some(&xv) => sat.solver.add_clause([-yj, xv]),
                None => sat.solver.add_clause([-yj]),
            }
        }
    }

    /// Unary counts `x` = `y`.
    fn sat_ll_equal(sat: &mut Sat, x: &[i32], y: &[i32]) {
        for j in 0..x.len().max(y.len()) {
            match (x.get(j), y.get(j)) {
                (Some(&a), Some(&b)) => {
                    sat.solver.add_clause([-a, b]);
                    sat.solver.add_clause([a, -b]);
                }
                (Some(&a), None) | (None, Some(&a)) => sat.solver.add_clause([-a]),
                (None, None) => {}
            }
        }
    }

    pub(super) fn sat_ll_clauses(&self, sat: &mut Sat) {
        for clue in &self.puzzle.cell_clues {
            let (cell, kind, dir): (CellId, Option<BalanceKind>, Option<Direction>) = match clue {
                CellClue::Balance { cell, kind } => (*cell, Some(*kind), None),
                CellClue::Anchor { cell, dir } => (*cell, None, Some(*dir)),
                // `sat_anchor` counts these, over edges only.
                CellClue::Area { cell, .. } | CellClue::Compass { cell, .. }
                    if !self.bridges.is_empty() =>
                {
                    (*cell, None, None)
                }
                CellClue::AreaAffinity { cell, .. }
                | CellClue::Calipers { cell, .. }
                | CellClue::PolyAffinity { cell, .. }
                | CellClue::Balloon { cell, .. } => (*cell, None, None),
                _ => continue,
            };
            if !self.grid.cell_exists[cell] {
                continue;
            }
            let m = self.sat_ll_member(sat, cell);
            // Affinity: so many members of one kind (a polyomino affinity
            // counts its cells, then picks a placement of its shape). Balloon: no
            // member touches the glass on its side.
            let exact = match clue {
                CellClue::AreaAffinity { etched, value, .. } => Some((*etched, *value)),
                CellClue::PolyAffinity { etched, shape, .. } => Some((*etched, shape.cells.len())),
                _ => None,
            };
            if let Some((etched, value)) = exact {
                Self::sat_ll_exactly(sat, &m, value, |c| self.puzzle.is_etched(c) == etched);
            }
            if let CellClue::PolyAffinity { etched, shape, .. } = clue {
                self.sat_ll_placements(sat, &m, *etched, shape);
            }
            match clue {
                CellClue::Area { value, .. } => Self::sat_ll_exactly(sat, &m, *value, |_| true),
                CellClue::Compass { compass, .. } => {
                    use std::cmp::Ordering::{Greater, Less};
                    let (r0, c0) = self.grid.cell_pos(cell);
                    // (count, axis 0 rows / 1 columns, side of the clue).
                    for (v, axis, side) in [
                        (compass.n, 0, Less),
                        (compass.s, 0, Greater),
                        (compass.w, 1, Less),
                        (compass.e, 1, Greater),
                    ] {
                        if let Some(v) = v {
                            Self::sat_ll_exactly(sat, &m, v, |c| {
                                let (r, col) = self.grid.cell_pos(c);
                                let (x, x0) = if axis == 0 { (r, r0) } else { (col, c0) };
                                x.cmp(&x0) == side
                            });
                        }
                    }
                }
                _ => {}
            }
            if let CellClue::Balloon { dir, .. } = clue {
                for c in 0..m.var.len() {
                    if m.var[c] != 0 && self.touches_glass(c, *dir) {
                        sat.solver.add_clause([-m.var[c]]);
                    }
                }
            }
            if let Some(dir) = dir {
                let clause: Vec<i32> = (0..m.var.len())
                    .filter(|&c| m.var[c] != 0 && self.touches_glass(c, dir))
                    .map(|c| m.var[c])
                    .collect();
                sat.solver.add_clause(clause);
            }
            if let Some(kind) = kind {
                let (mut etched, mut plain) = (Vec::new(), Vec::new());
                for (c, &v) in m.var.iter().enumerate() {
                    if v != 0 {
                        if self.puzzle.is_etched(c) {
                            etched.push(v);
                        } else {
                            plain.push(v);
                        }
                    }
                }
                let e = Self::sat_ll_count(sat, &etched);
                let u = Self::sat_ll_count(sat, &plain);
                match kind {
                    BalanceKind::MoreEtched => Self::sat_ll_more(sat, &e, &u),
                    BalanceKind::FewerEtched => Self::sat_ll_more(sat, &u, &e),
                    BalanceKind::Half => Self::sat_ll_equal(sat, &e, &u),
                }
            }
            if let CellClue::Calipers { kind, .. } = clue {
                // A piece spans consecutive rows and columns, so counting
                // the occupied ones gives its height and width.
                let mut span = |pos: &dyn Fn(CellId) -> usize, len: usize| {
                    let mut occupied = Vec::new();
                    for i in 0..len {
                        let lits: Vec<i32> = (0..m.var.len())
                            .filter(|&c| m.var[c] != 0 && pos(c) == i)
                            .map(|c| m.var[c])
                            .collect();
                        if lits.is_empty() {
                            continue;
                        }
                        let y = sat.new_var();
                        for &l in &lits {
                            sat.solver.add_clause([-l, y]);
                        }
                        let mut any = lits;
                        any.push(-y);
                        sat.solver.add_clause(any);
                        occupied.push(y);
                    }
                    Self::sat_ll_count(sat, &occupied)
                };
                let h = span(&|c| self.grid.cell_pos(c).0, self.grid.rows);
                let w = span(&|c| self.grid.cell_pos(c).1, self.grid.cols);
                match kind {
                    CalipersKind::Tall => Self::sat_ll_more(sat, &h, &w),
                    CalipersKind::Wide => Self::sat_ll_more(sat, &w, &h),
                    CalipersKind::Square => Self::sat_ll_equal(sat, &h, &w),
                }
            }
            sat.ll_members.push(m);
        }
        self.sat_ll_replicas(sat);
        // Clues in one piece have one membership.
        let k = sat.ll_members.len();
        for i in 0..k {
            for j in 0..k {
                let (mi, mj) = (&sat.ll_members[i], &sat.ll_members[j]);
                let link = mi.var[mj.anchor];
                if i == j || link == 0 {
                    continue;
                }
                let pairs: Vec<(i32, i32)> =
                    mi.var.iter().zip(&mj.var).map(|(&x, &y)| (x, y)).collect();
                for (x, y) in pairs {
                    match (x, y) {
                        (0, 0) => {}
                        (x, 0) => sat.solver.add_clause([-link, -x]),
                        (0, y) => sat.solver.add_clause([-link, -y]),
                        (x, y) => {
                            sat.solver.add_clause([-link, -x, y]);
                            sat.solver.add_clause([-link, x, -y]);
                        }
                    }
                }
            }
        }
    }

    /// Submatch, for sections of one and two cells: the sections of a
    /// piece are all congruent, so two cells of different kinds joined by
    /// an Uncut edge are both in sections of one cell or neither is, and
    /// likewise of two. A cell is a section of its own when the edges to
    /// its neighbours of its kind are all Cut; it is in one of two cells
    /// when one of them is Uncut, and the others of both cells are Cut.
    pub(super) fn sat_ll_submatch_sizes(&self, sat: &mut Sat) {
        if !self.puzzle.rules.submatch || !self.bridges.is_empty() {
            return;
        }
        let g = &self.grid;
        let n = g.num_cells();
        let has_var: Vec<bool> = sat.var.iter().map(|&v| v != 0).collect();
        // Neighbours of the same kind, with the edge to them.
        let same = |c: CellId| -> Vec<(CellId, EdgeId)> {
            g.cell_edges(c)
                .into_iter()
                .flatten()
                .filter_map(|e| {
                    let (a, b) = g.edge_cells(e);
                    let o = if a == c { b } else { a };
                    (has_var[e] && self.puzzle.is_etched(o) == self.puzzle.is_etched(c))
                        .then_some((o, e))
                })
                .collect()
        };
        let (mut alone, mut pair) = (vec![0i32; n], vec![0i32; n]);
        for c in (0..n).filter(|&c| g.cell_exists[c]) {
            let mine = same(c);
            let v = sat.new_var();
            alone[c] = v;
            let mut all_cut = vec![v];
            for &(_, e) in &mine {
                sat.solver.add_clause([-v, sat.lit(e, true)]);
                all_cut.push(sat.lit(e, false));
            }
            sat.solver.add_clause(all_cut);

            let v = sat.new_var();
            pair[c] = v;
            let mut any = vec![-v];
            for &(o, e) in &mine {
                let mut others: Vec<EdgeId> =
                    mine.iter().filter(|x| x.1 != e).map(|x| x.1).collect();
                others.extend(same(o).iter().filter(|x| x.0 != c).map(|x| x.1));
                // q: the section is c and o.
                let q = sat.new_var();
                any.push(q);
                sat.solver.add_clause([-q, v]);
                sat.solver.add_clause([-q, sat.lit(e, false)]);
                let mut back = vec![q, sat.lit(e, true)];
                for &f in &others {
                    sat.solver.add_clause([-q, sat.lit(f, true)]);
                    back.push(sat.lit(f, false));
                }
                sat.solver.add_clause(back);
            }
            sat.solver.add_clause(any);
        }
        for &e in &sat.real.clone() {
            let (a, b) = g.edge_cells(e);
            if self.puzzle.is_etched(a) == self.puzzle.is_etched(b) {
                continue;
            }
            let cut = sat.lit(e, true);
            for class in [&alone, &pair] {
                sat.solver.add_clause([cut, -class[a], class[b]]);
                sat.solver.add_clause([cut, class[a], -class[b]]);
            }
        }
    }

    /// The etched (pristine) boxy rules, window by window: a section that
    /// holds a cell and both its neighbours of a 2x2 window holds the whole
    /// window, as it is a rectangle; so when a cell is Uncut to both, the
    /// fourth cell is of the same kind and Uncut to them too.
    pub(super) fn sat_ll_boxy_windows(&self, sat: &mut Sat) {
        let g = &self.grid;
        let rules = &self.puzzle.rules;
        for (kind, er) in [(true, &rules.etched_rules), (false, &rules.pristine_rules)] {
            if !er.boxy {
                continue;
            }
            let of_kind = |r: usize, c: usize| {
                let x = g.cell_id(r, c);
                g.cell_exists[x] && self.puzzle.is_etched(x) == kind
            };
            for r in 0..g.rows.saturating_sub(1) {
                for c in 0..g.cols.saturating_sub(1) {
                    for (xr, xc) in [(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)] {
                        // A shares the row, B the column, D neither.
                        let (ar, ac) = (xr, 2 * c + 1 - xc);
                        let (br, bc) = (2 * r + 1 - xr, xc);
                        let (dr, dc) = (br, ac);
                        if !of_kind(xr, xc) || !of_kind(ar, ac) || !of_kind(br, bc) {
                            continue;
                        }
                        let id = |r, c| g.cell_id(r, c);
                        let edge = |a, b| g.edge_between(a, b).unwrap();
                        let (xa, xb) = (edge(id(xr, xc), id(ar, ac)), edge(id(xr, xc), id(br, bc)));
                        if sat.var[xa] == 0 || sat.var[xb] == 0 {
                            continue;
                        }
                        let premise = [sat.lit(xa, true), sat.lit(xb, true)];
                        if !of_kind(dr, dc) {
                            sat.solver.add_clause(premise);
                            continue;
                        }
                        for o in [id(ar, ac), id(br, bc)] {
                            let e = edge(id(dr, dc), o);
                            if sat.var[e] == 0 {
                                sat.solver.add_clause(premise);
                            } else {
                                sat.solver
                                    .add_clause([premise[0], premise[1], sat.lit(e, false)]);
                            }
                        }
                    }
                }
            }
        }
    }

    /// Members outside the clue's piece. For an island C of members
    /// (connected through Uncut edges and crossbridges) apart from the clue
    /// cell, some cell of C stays a member only if C reaches out: a
    /// neighbour that is no member now becomes one, or the Cut edge to a
    /// neighbour that is a member now becomes Uncut.
    pub(super) fn sat_ll_consistency(&self, sat: &mut Sat, cut: &[bool]) -> usize {
        let n = self.grid.num_cells();
        let mut clauses = Vec::new();
        for m in &sat.ll_members {
            let is_member = |c: CellId| m.var[c] != 0 && sat.solver.value(m.var[c]) == Some(true);
            let mut comp = vec![usize::MAX; n];
            let mut comps: Vec<Vec<CellId>> = Vec::new();
            for s in 0..n {
                if comp[s] != usize::MAX || !is_member(s) {
                    continue;
                }
                let id = comps.len();
                comp[s] = id;
                let mut list = vec![s];
                let mut k = 0;
                while k < list.len() {
                    let c = list[k];
                    k += 1;
                    let mut next: Vec<CellId> = self.bridge_adj[c].clone();
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        if sat.var[e] != 0 && !cut[e] {
                            let (x, y) = self.grid.edge_cells(e);
                            next.push(if x == c { y } else { x });
                        }
                    }
                    for o in next {
                        if comp[o] == usize::MAX && is_member(o) {
                            comp[o] = id;
                            list.push(o);
                        }
                    }
                }
                comps.push(list);
            }
            let home = comp[m.anchor];
            for (id, cells) in comps.iter().enumerate() {
                if id == home {
                    continue;
                }
                let mut clause = vec![-m.var[cells[0]]];
                if let Some(sep) = self.sat_ll_separator(m, &comp, id, home, &is_member) {
                    clause.extend(sep.iter().map(|&c| m.var[c]));
                } else {
                    for &c in cells {
                        for e in self.grid.cell_edges(c).into_iter().flatten() {
                            if sat.var[e] == 0 {
                                continue;
                            }
                            let (x, y) = self.grid.edge_cells(e);
                            let o = if x == c { y } else { x };
                            if comp[o] == id {
                                continue;
                            }
                            if !is_member(o) {
                                if m.var[o] != 0 {
                                    clause.push(m.var[o]);
                                }
                            } else {
                                clause.push(sat.lit(e, false));
                            }
                        }
                    }
                }
                clause.sort_unstable();
                clause.dedup();
                clauses.push(clause);
            }
        }
        let added = clauses.len();
        for clause in clauses {
            sat.solver.add_clause(clause);
        }
        added
    }

    /// A smallest set of cells, none a member now, separating island `id`
    /// from the clue's piece `home` in the grid (edges not decided Cut and
    /// crossbridges). None when members link them.
    fn sat_ll_separator(
        &self,
        m: &Membership,
        comp: &[usize],
        id: usize,
        home: usize,
        is_member: &dyn Fn(CellId) -> bool,
    ) -> Option<Vec<CellId>> {
        const INF: i32 = i32::MAX / 2;
        let n = self.grid.num_cells();
        // Node 2c: entry of c, 2c + 1: exit; source 2n, sink 2n + 1.
        let (src, snk) = (2 * n, 2 * n + 1);
        let mut head: Vec<Vec<usize>> = vec![Vec::new(); 2 * n + 2];
        let mut to: Vec<usize> = Vec::new();
        let mut cap: Vec<i32> = Vec::new();
        let mut add = |head: &mut Vec<Vec<usize>>, u: usize, v: usize, c: i32| {
            head[u].push(to.len());
            to.push(v);
            cap.push(c);
            head[v].push(to.len());
            to.push(u);
            cap.push(0);
        };
        for c in 0..n {
            if m.var[c] == 0 {
                continue;
            }
            let through = if comp[c] == id || comp[c] == home || is_member(c) {
                INF
            } else {
                1
            };
            add(&mut head, 2 * c, 2 * c + 1, through);
            if comp[c] == id {
                add(&mut head, src, 2 * c, INF);
            }
            if comp[c] == home {
                add(&mut head, 2 * c + 1, snk, INF);
            }
            let mut nbrs: Vec<CellId> = self.bridge_adj[c].clone();
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if self.edges[e] == EdgeState::Cut {
                    continue;
                }
                let (x, y) = self.grid.edge_cells(e);
                nbrs.push(if x == c { y } else { x });
            }
            for o in nbrs {
                if m.var[o] != 0 {
                    add(&mut head, 2 * c + 1, 2 * o, INF);
                }
            }
        }
        let mut flow = 0;
        loop {
            let mut prev = vec![usize::MAX; 2 * n + 2];
            let mut queue = std::collections::VecDeque::from([src]);
            prev[src] = usize::MAX - 1;
            while let Some(u) = queue.pop_front() {
                for &k in &head[u] {
                    let v = to[k];
                    if cap[k] > 0 && prev[v] == usize::MAX {
                        prev[v] = k;
                        queue.push_back(v);
                    }
                }
            }
            if prev[snk] == usize::MAX {
                break;
            }
            let mut v = snk;
            let mut push = INF;
            while v != src {
                let k = prev[v];
                push = push.min(cap[k]);
                v = to[k ^ 1];
            }
            if push >= INF {
                return None;
            }
            v = snk;
            while v != src {
                let k = prev[v];
                cap[k] -= push;
                cap[k ^ 1] += push;
                v = to[k ^ 1];
            }
            flow += push;
            if flow > n as i32 {
                return None;
            }
        }
        // Cells whose entry the source still reaches but whose exit it does not.
        let mut seen = vec![false; 2 * n + 2];
        let mut stack = vec![src];
        seen[src] = true;
        while let Some(u) = stack.pop() {
            for &k in &head[u] {
                if cap[k] > 0 && !seen[to[k]] {
                    seen[to[k]] = true;
                    stack.push(to[k]);
                }
            }
        }
        Some(
            (0..n)
                .filter(|&c| m.var[c] != 0 && seen[2 * c] && !seen[2 * c + 1])
                .collect(),
        )
    }
}
