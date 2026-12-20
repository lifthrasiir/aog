//! Propagation of the LL (first DLC) clues and rules over components.
//!
//! A component (cells joined by Uncut edges) lies inside one piece, and the
//! cells reachable from it across edges that are not Cut hold that piece.
//! So its etched and pristine counts are lower bounds of the piece's, and
//! those of its region upper bounds. This rules out components whose clues
//! can no longer hold, checks sealed components in full, and cuts edges
//! whose merge would exceed a bound that only grows with the piece.
//!
//! Sections (see `ll.rs`) are bounded the same way. A group of same-kind
//! cells of a component is a part of one section; it is closed when every
//! same-kind neighbour outside the component lies across a Cut edge, and
//! then it is a whole section of the piece, distinct from every other.
//!
//! Under sectioned N, a region's pieces also need N sections each in
//! total: a cell bordering the other kind for every section, and N - 1
//! edges between the kinds inside every piece, as its sections form a
//! connected graph over them.

use crate::solver::Solver;
use crate::types::*;

fn uf_root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

/// What a region (cells joined by edges that are not Cut, and by
/// crossbridges) holds.
#[derive(Clone, Copy)]
pub(crate) struct RegionLoad {
    etched: usize,
    pristine: usize,
    rows: (usize, usize),
    cols: (usize, usize),
    /// Sides of the glass (bit per `Direction`) some cell touches.
    touches: u8,
    /// Cells with a neighbour of the other kind across an edge that is not
    /// Cut: every section of a piece of both kinds holds one.
    mixed: usize,
    /// Edges between an etched and a pristine cell that are not Cut. The
    /// sections of a piece form a connected graph over such edges inside
    /// it, so a piece of n sections holds at least n - 1 of them.
    ep: usize,
    /// Its cells, a range of `ll_region_cells`.
    cells: (usize, usize),
}

/// What a component holds and what its piece allows, for merges.
#[derive(Clone, Copy)]
struct Load {
    etched: usize,
    pristine: usize,
    /// Most etched (pristine) cells the piece may have.
    etched_max: usize,
    pristine_max: usize,
    /// Sides (bit per `Direction`) that no cell may touch.
    balloons: u8,
    /// Sides some cell touches.
    touches: u8,
    /// Sides some cell must touch (anchors).
    anchors: u8,
    /// Replica letter (`u8::MAX`: none).
    replica: u8,
    /// Calipers kinds (bit per `CalipersKind`), bounding box (first and
    /// last row and column), the most cells the piece may have, and the
    /// height and width of the region.
    calipers: u8,
    rows: (usize, usize),
    cols: (usize, usize),
    area_max: usize,
    region: (usize, usize),
}

fn calipers_bit(k: CalipersKind) -> u8 {
    match k {
        CalipersKind::Tall => 1,
        CalipersKind::Wide => 2,
        CalipersKind::Square => 4,
    }
}

/// Whether a piece of calipers kinds `bits` can have a bounding box holding
/// an `h` x `w` one, within a region `rh` x `rw` and `area_max` cells: a
/// connected set spanning an H x W box has H + W - 1 cells or more.
fn calipers_fit(bits: u8, h: usize, w: usize, (rh, rw): (usize, usize), area_max: usize) -> bool {
    match bits {
        0 => true,
        1 => {
            let hh = h.max(w + 1);
            hh <= rh && hh + w - 1 <= area_max
        }
        2 => {
            let ww = w.max(h + 1);
            ww <= rw && h + ww - 1 <= area_max
        }
        4 => {
            let s = h.max(w);
            s <= rh.min(rw) && 2 * s - 1 <= area_max
        }
        // The kinds exclude each other.
        _ => false,
    }
}

const DIRS: [Direction; 4] = [
    Direction::North,
    Direction::East,
    Direction::South,
    Direction::West,
];

fn dir_bit(d: Direction) -> u8 {
    1 << DIRS.iter().position(|&x| x == d).unwrap()
}

impl Solver {
    /// Sides of the glass each cell touches (bit per `Direction`).
    pub(crate) fn ll_glass_bits(&self) -> Vec<u8> {
        (0..self.grid.num_cells())
            .map(|c| {
                if !self.grid.cell_exists[c] {
                    return 0;
                }
                DIRS.iter()
                    .filter(|&&d| self.touches_glass(c, d))
                    .fold(0, |b, &d| b | dir_bit(d))
            })
            .collect()
    }

    /// See the module documentation. Needs fresh components.
    pub(crate) fn propagate_ll(&mut self, num_comp: usize) -> Result<bool, ()> {
        if !self.ll_prop || !self.comps_fresh() {
            return Ok(false);
        }
        if self.prop.ll_glass.is_empty() {
            self.prop.ll_glass = self.ll_glass_bits();
        }
        let n = self.grid.num_cells();
        let mut region = std::mem::take(&mut self.prop.ll_region);
        let mut region_load = std::mem::take(&mut self.prop.ll_region_load);
        let mut region_cells = std::mem::take(&mut self.prop.ll_region_cells);
        region_cells.clear();
        let mut stack = std::mem::take(&mut self.stack_buf);
        region.clear();
        region.resize(n, usize::MAX);
        region_load.clear();
        for s in 0..n {
            if !self.grid.cell_exists[s] || region[s] != usize::MAX {
                continue;
            }
            let id = region_load.len();
            let mut acc = RegionLoad {
                etched: 0,
                pristine: 0,
                rows: (usize::MAX, 0),
                cols: (usize::MAX, 0),
                touches: 0,
                mixed: 0,
                ep: 0,
                cells: (region_cells.len(), 0),
            };
            region[s] = id;
            stack.clear();
            stack.push(s);
            while let Some(c) = stack.pop() {
                region_cells.push(c);
                if self.puzzle.is_etched(c) {
                    acc.etched += 1;
                } else {
                    acc.pristine += 1;
                }
                let (r, col) = self.grid.cell_pos(c);
                acc.rows = (acc.rows.0.min(r), acc.rows.1.max(r));
                acc.cols = (acc.cols.0.min(col), acc.cols.1.max(col));
                acc.touches |= self.prop.ll_glass[c];
                for &o in &self.bridge_adj[c] {
                    if region[o] == usize::MAX {
                        region[o] = id;
                        stack.push(o);
                    }
                }
                let mut mixed = false;
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if self.edges[e] == EdgeState::Cut {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if !self.grid.cell_exists[o] {
                        continue;
                    }
                    if self.puzzle.is_etched(o) != self.puzzle.is_etched(c) {
                        mixed = true;
                        acc.ep += usize::from(o > c);
                    }
                    if region[o] == usize::MAX {
                        region[o] = id;
                        stack.push(o);
                    }
                }
                acc.mixed += usize::from(mixed);
            }
            acc.cells.1 = region_cells.len();
            region_load.push(acc);
        }
        self.stack_buf = stack;
        let res = self.propagate_ll_comps(num_comp, &region, &region_load, &region_cells);
        self.prop.ll_region_cells = region_cells;
        self.prop.ll_region = region;
        self.prop.ll_region_load = region_load;
        res
    }

    fn propagate_ll_comps(
        &mut self,
        num_comp: usize,
        region: &[usize],
        region_load: &[RegionLoad],
        region_cells: &[CellId],
    ) -> Result<bool, ()> {
        let counts = self.ll_counts;
        let mut cut = Vec::new();
        let mut uncut = Vec::new();
        let mut local = Vec::new();
        // A region holds whole pieces: some number k of them must fit its
        // etched, pristine and cell counts at once, that is k * lo <= v <=
        // k * hi for each.
        for (id, rl) in region_load.iter().enumerate() {
            let (mut klo, mut khi) = (1, usize::MAX);
            for (v, (lo, hi)) in [
                (rl.etched, counts.etched),
                (rl.pristine, counts.pristine),
                (rl.etched + rl.pristine, counts.area),
            ] {
                if hi == 0 {
                    if v > 0 {
                        return Err(());
                    }
                    continue;
                }
                klo = klo.max(v.div_ceil(hi));
                if let Some(k) = v.checked_div(lo) {
                    khi = khi.min(k);
                }
            }
            if region_load.len() == 1 {
                if let Some(k) = self.prop.exact_piece_count {
                    klo = klo.max(k);
                }
            }
            if klo > khi {
                return Err(());
            }
            // Sectioned n >= 2 (both kinds in every piece): n sections a
            // piece, each with a cell of its own counted in `mixed`.
            // Crossbridges join sections otherwise.
            if let Some(n) = self.puzzle.rules.sectioned.filter(|&n| n >= 2) {
                if self.bridges.is_empty() && klo * n > rl.mixed {
                    return Err(());
                }
                if self.bridges.is_empty() && klo * n == rl.mixed {
                    self.ll_tight_sections(id, region, &mut cut, &mut uncut)?;
                }
                if self.bridges.is_empty() {
                    let cells = &region_cells[rl.cells.0..rl.cells.1];
                    let mut k = klo;
                    if k == 1
                        && 2 * (n - 1) >= rl.ep
                        && !self.ll_region_one_piece(cells, n, &mut local)
                    {
                        k = 2;
                    }
                    if k * (n - 1) > rl.ep {
                        return Err(());
                    }
                    if k * (n - 1) == rl.ep {
                        self.ll_section_forest(cells, n, &mut local, &mut cut, &mut uncut)?;
                    }
                }
            }
        }

        let mut loads = Vec::with_capacity(num_comp);
        for ci in 0..num_comp {
            let cells = &self.comp_cells[ci];
            if cells.is_empty() {
                loads.push(None);
                continue;
            }
            if self.is_sealed(ci) && !self.piece_ll_ok(cells) {
                return Err(());
            }
            let mut ld = Load {
                etched: 0,
                pristine: 0,
                etched_max: counts.etched.1,
                pristine_max: counts.pristine.1,
                balloons: 0,
                touches: 0,
                anchors: 0,
                replica: u8::MAX,
                calipers: 0,
                rows: (usize::MAX, 0),
                cols: (usize::MAX, 0),
                area_max: usize::MAX,
                region: (0, 0),
            };
            for &c in cells {
                if self.puzzle.is_etched(c) {
                    ld.etched += 1;
                } else {
                    ld.pristine += 1;
                }
                ld.touches |= self.prop.ll_glass[c];
            }
            let rl = region_load[region[cells[0]]];
            let (re, rp) = (rl.etched, rl.pristine);
            if re < counts.etched.0 || rp < counts.pristine.0 {
                return Err(());
            }
            let (rh, rw) = (rl.rows.1 - rl.rows.0 + 1, rl.cols.1 - rl.cols.0 + 1);
            for &c in cells {
                for &i in &self.cell_clues_indexed[c] {
                    match &self.puzzle.cell_clues[i] {
                        CellClue::AreaAffinity { etched, value, .. } => {
                            let (have, reach) = if *etched {
                                (ld.etched, re)
                            } else {
                                (ld.pristine, rp)
                            };
                            if have > *value || reach < *value {
                                return Err(());
                            }
                            if *etched {
                                ld.etched_max = ld.etched_max.min(*value);
                            } else {
                                ld.pristine_max = ld.pristine_max.min(*value);
                            }
                        }
                        CellClue::PolyAffinity { etched, shape, .. } => {
                            let value = shape.cells.len();
                            let (have, reach) = if *etched {
                                (ld.etched, re)
                            } else {
                                (ld.pristine, rp)
                            };
                            if have > value || reach < value {
                                return Err(());
                            }
                            if *etched {
                                ld.etched_max = ld.etched_max.min(value);
                            } else {
                                ld.pristine_max = ld.pristine_max.min(value);
                            }
                        }
                        CellClue::Balance { kind, .. } => {
                            let ok = match kind {
                                BalanceKind::MoreEtched => re > ld.pristine,
                                BalanceKind::FewerEtched => rp > ld.etched,
                                BalanceKind::Half => re >= ld.pristine && rp >= ld.etched,
                            };
                            if !ok {
                                return Err(());
                            }
                            // One count caps the other.
                            match kind {
                                BalanceKind::MoreEtched => {
                                    ld.pristine_max =
                                        ld.pristine_max.min(ld.etched_max.saturating_sub(1))
                                }
                                BalanceKind::FewerEtched => {
                                    ld.etched_max =
                                        ld.etched_max.min(ld.pristine_max.saturating_sub(1))
                                }
                                BalanceKind::Half => {
                                    let m = ld.etched_max.min(ld.pristine_max);
                                    ld.etched_max = m;
                                    ld.pristine_max = m;
                                }
                            }
                        }
                        CellClue::Anchor { dir, .. } => {
                            // Some cell of the region must touch that side.
                            if rl.touches & dir_bit(*dir) == 0 {
                                return Err(());
                            }
                            ld.anchors |= dir_bit(*dir);
                        }
                        CellClue::Balloon { dir, .. } => ld.balloons |= dir_bit(*dir),
                        CellClue::Calipers { kind, .. } => ld.calipers |= calipers_bit(*kind),
                        CellClue::Replica { letter, .. } => {
                            if ld.replica != u8::MAX && ld.replica != *letter {
                                return Err(());
                            }
                            ld.replica = *letter;
                        }
                        _ => {}
                    }
                }
            }
            for &c in cells {
                let (r, col) = self.grid.cell_pos(c);
                ld.rows = (ld.rows.0.min(r), ld.rows.1.max(r));
                ld.cols = (ld.cols.0.min(col), ld.cols.1.max(col));
            }
            ld.area_max = self.prop.curr_max_area[ci]
                .min(self.eff_max_area)
                .min(ld.etched_max + ld.pristine_max);
            ld.region = (rh, rw);
            let (h, w) = (ld.rows.1 - ld.rows.0 + 1, ld.cols.1 - ld.cols.0 + 1);
            if ld.etched > ld.etched_max
                || ld.pristine > ld.pristine_max
                || ld.balloons & (ld.touches | ld.anchors) != 0
                || (ld.calipers != 0 && !calipers_fit(ld.calipers, h, w, ld.region, ld.area_max))
            {
                return Err(());
            }
            loads.push(Some(ld));
        }

        // Sections of growing components.
        let rules = &self.puzzle.rules;
        let section_rules = rules.submatch
            || rules.sectioned.is_some()
            || [&rules.etched_rules, &rules.pristine_rules]
                .iter()
                .any(|er| er.boxy || er.non_boxy);
        if section_rules && self.bridges.is_empty() {
            let mut info = SectionInfo {
                sums: vec![None; num_comp],
                group: vec![None; self.grid.num_cells()],
            };
            for ci in 0..num_comp {
                if !self.comp_cells[ci].is_empty() && !self.is_sealed(ci) {
                    self.ll_sections(ci, &mut cut, &mut uncut, &mut info)?;
                }
            }
            self.ll_section_merges(&info, &mut cut);
        }

        // An anchor's piece reaches its side of the glass through cells
        // whose pieces may touch that side (not those of a balloon there).
        for ci in 0..num_comp {
            let Some(ld) = loads[ci] else { continue };
            let need = ld.anchors & !ld.touches;
            if need != 0 && !self.ll_anchor_reach(ci, need, &loads) {
                return Err(());
            }
        }

        // Merges that would break a bound which only grows with the piece.
        for e in 0..self.grid.num_edges() {
            if self.edges[e] != EdgeState::Unknown {
                continue;
            }
            let (a, b) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            let (ca, cb) = (self.curr_comp_id[a], self.curr_comp_id[b]);
            if ca == cb {
                continue;
            }
            let (Some(x), Some(y)) = (loads[ca], loads[cb]) else {
                continue;
            };
            let etched = x.etched + y.etched;
            let pristine = x.pristine + y.pristine;
            let bad = etched > x.etched_max.min(y.etched_max)
                || pristine > x.pristine_max.min(y.pristine_max)
                || (x.balloons | y.balloons) & (x.touches | y.touches | x.anchors | y.anchors) != 0
                || (x.replica != u8::MAX && y.replica != u8::MAX && x.replica != y.replica)
                || ((x.calipers | y.calipers) != 0 && {
                    let h = x.rows.1.max(y.rows.1) - x.rows.0.min(y.rows.0) + 1;
                    let w = x.cols.1.max(y.cols.1) - x.cols.0.min(y.cols.0) + 1;
                    let area_max = x.area_max.min(y.area_max);
                    !calipers_fit(x.calipers | y.calipers, h, w, x.region, area_max)
                });
            if bad {
                cut.push(e);
            }
        }
        cut.sort_unstable();
        cut.dedup();
        uncut.sort_unstable();
        uncut.dedup();
        for &e in &cut {
            if !self.set_edge(e, EdgeState::Cut) {
                return Err(());
            }
        }
        for &e in &uncut {
            if !self.set_edge(e, EdgeState::Uncut) {
                return Err(());
            }
        }
        if !cut.is_empty() || !uncut.is_empty() {
            tracing::debug!(cut = cut.len(), uncut = uncut.len(), "ll forced");
        }
        Ok(!cut.is_empty() || !uncut.is_empty())
    }

    /// Region `id` has as many sections as cells counted in `mixed`, so
    /// each such cell lies in a section of its own and does border the
    /// other kind in its piece: one with a single neighbour of the other
    /// kind across an edge that is not Cut keeps that edge, and two such
    /// cells of one kind are cut apart.
    fn ll_tight_sections(
        &self,
        id: usize,
        region: &[usize],
        cut: &mut Vec<EdgeId>,
        uncut: &mut Vec<EdgeId>,
    ) -> Result<(), ()> {
        let etched = |c: CellId| self.puzzle.is_etched(c);
        let open_nbrs = |c: CellId| {
            self.grid
                .cell_edges(c)
                .into_iter()
                .flatten()
                .filter(move |&e| self.edges[e] != EdgeState::Cut)
                .filter_map(move |e| {
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    self.grid.cell_exists[o].then_some((e, o))
                })
        };
        let mixed = |c: CellId| open_nbrs(c).any(|(_, o)| etched(o) != etched(c));
        for c in 0..region.len() {
            if region[c] != id || !self.grid.cell_exists[c] || !mixed(c) {
                continue;
            }
            let mut other = open_nbrs(c).filter(|&(_, o)| etched(o) != etched(c));
            if let (Some((e, _)), None) = (other.next(), other.next()) {
                if self.edges[e] == EdgeState::Unknown {
                    uncut.push(e);
                }
            }
            for (e, o) in open_nbrs(c) {
                if o > c && etched(o) == etched(c) && mixed(o) {
                    if self.edges[e] == EdgeState::Uncut {
                        return Err(());
                    }
                    cut.push(e);
                }
            }
        }
        Ok(())
    }

    /// The edges inside region `cells`, each once with the indices of its
    /// cells in `cells`. `local` maps cells to those indices, for any number
    /// of disjoint regions.
    fn ll_region_edges(
        &self,
        cells: &[CellId],
        local: &mut Vec<usize>,
    ) -> Vec<(EdgeId, usize, usize)> {
        local.resize(self.grid.num_cells(), usize::MAX);
        for (i, &c) in cells.iter().enumerate() {
            local[c] = i;
        }
        let mut out = Vec::new();
        for (i, &c) in cells.iter().enumerate() {
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                if o > c || !self.grid.cell_exists[o] {
                    continue;
                }
                let j = local[o];
                if cells.get(j) == Some(&o) {
                    out.push((e, i, j));
                }
            }
        }
        out
    }

    /// Whether region `cells` might be a single piece of `n` sections: no
    /// Cut edge inside it, and `n` same-kind groups.
    fn ll_region_one_piece(&self, cells: &[CellId], n: usize, local: &mut Vec<usize>) -> bool {
        let mut groups = cells.len();
        let mut parent: Vec<usize> = (0..cells.len()).collect();
        for (e, i, j) in self.ll_region_edges(cells, local) {
            if self.edges[e] == EdgeState::Cut {
                return false;
            }
            if self.puzzle.is_etched(cells[i]) == self.puzzle.is_etched(cells[j]) {
                let (ri, rj) = (uf_root(&mut parent, i), uf_root(&mut parent, j));
                if ri != rj {
                    parent[ri] = rj;
                    groups -= 1;
                }
            }
        }
        groups == n
    }

    /// Region `cells` holds exactly as many edges between the kinds as its
    /// pieces need (see `RegionLoad::ep`), so each of them lies inside a
    /// piece, and the sections of every piece form a tree over them. Same-
    /// kind groups over Uncut edges are parts of sections; joined by those
    /// edges they form a forest whose trees only merge, across a same-kind
    /// edge, into one of as many sections as both less one. This keeps
    /// every such edge, cuts same-kind edges within a tree or merging past
    /// `n` sections, and fails on a cycle or on a tree that can no longer
    /// reach `n` sections.
    fn ll_section_forest(
        &self,
        cells: &[CellId],
        n: usize,
        local: &mut Vec<usize>,
        cut: &mut Vec<EdgeId>,
        uncut: &mut Vec<EdgeId>,
    ) -> Result<(), ()> {
        let nc = cells.len();
        let etched = |i: usize| self.puzzle.is_etched(cells[i]);
        let edges = self.ll_region_edges(cells, local);
        let mut sec: Vec<usize> = (0..nc).collect();
        for &(e, i, j) in &edges {
            if self.edges[e] == EdgeState::Uncut && etched(i) == etched(j) {
                let (ri, rj) = (uf_root(&mut sec, i), uf_root(&mut sec, j));
                sec[ri] = rj;
            }
        }
        let mut tree: Vec<usize> = (0..nc).collect();
        for &(e, i, j) in &edges {
            if self.edges[e] == EdgeState::Cut || etched(i) == etched(j) {
                continue;
            }
            let (si, sj) = (uf_root(&mut sec, i), uf_root(&mut sec, j));
            let (ti, tj) = (uf_root(&mut tree, si), uf_root(&mut tree, sj));
            if ti == tj {
                return Err(());
            }
            tree[ti] = tj;
            if self.edges[e] == EdgeState::Unknown {
                uncut.push(e);
            }
        }
        let mut size = vec![0usize; nc];
        for i in 0..nc {
            if uf_root(&mut sec, i) == i {
                let t = uf_root(&mut tree, i);
                size[t] += 1;
                if size[t] > n {
                    return Err(());
                }
            }
        }
        let mut open = vec![false; nc];
        for &(e, i, j) in &edges {
            if self.edges[e] != EdgeState::Unknown || etched(i) != etched(j) {
                continue;
            }
            let (si, sj) = (uf_root(&mut sec, i), uf_root(&mut sec, j));
            if si == sj {
                continue;
            }
            let (ti, tj) = (uf_root(&mut tree, si), uf_root(&mut tree, sj));
            if ti == tj || size[ti] + size[tj] - 1 > n {
                cut.push(e);
            } else {
                open[ti] = true;
                open[tj] = true;
            }
        }
        for i in 0..nc {
            if uf_root(&mut sec, i) == i {
                let t = uf_root(&mut tree, i);
                if size[t] != n && !open[t] {
                    return Err(());
                }
            }
        }
        Ok(())
    }

    /// Section bounds of growing component `ci` (see the module
    /// documentation): pushes forced edges, or fails.
    /// Components that cannot be one piece for the sections their union
    /// would hold (all edges between them Uncut) are cut apart: too many
    /// sections for sectioned; under submatch, finished sections that
    /// differ, or an unfinished one (two joined by an edge of their kind)
    /// larger than a finished one; under the boxy rule of a kind, two
    /// sections of it joined whose bounding box holds a cell of the other
    /// kind or none, or a Cut edge.
    fn ll_section_merges(&self, info: &SectionInfo, cut: &mut Vec<EdgeId>) {
        let rules = &self.puzzle.rules;
        let etched = |c: CellId| self.puzzle.is_etched(c);
        for e in 0..self.grid.num_edges() {
            if self.edges[e] != EdgeState::Unknown {
                continue;
            }
            let (a, b) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[a] || !self.grid.cell_exists[b] {
                continue;
            }
            let (x, y) = (self.curr_comp_id[a], self.curr_comp_id[b]);
            if x == y {
                continue;
            }
            let (Some(sx), Some(sy)) = (&info.sums[x], &info.sums[y]) else {
                continue;
            };
            let (Some((na, ba)), Some((nb, bb))) = (info.group[a], info.group[b]) else {
                continue;
            };
            let same = etched(a) == etched(b);
            let mut bad = rules.sectioned.is_some_and(|n| {
                sx.closed + sy.closed + usize::from(sx.any_open || sy.any_open) > n
            });
            if rules.submatch {
                let joined = if same { na + nb } else { 0 };
                for (s, t) in [(sx, sy), (sy, sx)] {
                    if let Some((key, size)) = &s.finished {
                        bad |= t.max_open > *size || joined > *size;
                        if let Some((other, _)) = &t.finished {
                            bad |= other != key;
                        }
                    }
                }
            }
            let er = if etched(a) {
                &rules.etched_rules
            } else {
                &rules.pristine_rules
            };
            if same && er.boxy && !bad {
                let (r0, r1) = (ba.0.min(bb.0), ba.1.max(bb.1));
                let (c0, c1) = (ba.2.min(bb.2), ba.3.max(bb.3));
                bad = (r0..=r1).any(|r| {
                    (c0..=c1).any(|col| {
                        let c = self.grid.cell_id(r, col);
                        // The box is one section: no Cut edge inside it.
                        let cut_in = (r < r1
                            && self.edges[self.grid.h_edge(r, col)] == EdgeState::Cut)
                            || (col < c1 && self.edges[self.grid.v_edge(r, col)] == EdgeState::Cut);
                        !self.grid.cell_exists[c] || etched(c) != etched(a) || cut_in
                    })
                });
            }
            if bad {
                cut.push(e);
            }
        }
    }

    /// Whether component `ci` can reach, over edges that are not Cut, a
    /// cell touching each side in `need` without taking in a component
    /// with a balloon on that side.
    fn ll_anchor_reach(&self, ci: usize, need: u8, loads: &[Option<Load>]) -> bool {
        (0..4).filter(|b| need >> b & 1 == 1).all(|b| {
            let side = 1u8 << b;
            let mut seen = vec![false; self.grid.num_cells()];
            let mut stack: Vec<CellId> = self.comp_cells[ci].clone();
            for &c in &stack {
                seen[c] = true;
            }
            while let Some(c) = stack.pop() {
                if self.prop.ll_glass[c] & side != 0 {
                    return true;
                }
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if self.edges[e] == EdgeState::Cut {
                        continue;
                    }
                    let (a, x) = self.grid.edge_cells(e);
                    let o = if a == c { x } else { a };
                    if !self.grid.cell_exists[o] || seen[o] {
                        continue;
                    }
                    let oc = self.curr_comp_id[o];
                    if loads[oc].is_some_and(|l| l.balloons & side != 0) {
                        continue;
                    }
                    // Its whole component comes along.
                    for &m in &self.comp_cells[oc] {
                        if !seen[m] {
                            seen[m] = true;
                            stack.push(m);
                        }
                    }
                }
            }
            false
        })
    }

    fn ll_sections(
        &self,
        ci: usize,
        cut: &mut Vec<EdgeId>,
        uncut: &mut Vec<EdgeId>,
        info: &mut SectionInfo,
    ) -> Result<(), ()> {
        let rules = &self.puzzle.rules;
        let cells = &self.comp_cells[ci];
        let in_comp = |c: CellId| self.grid.cell_exists[c] && self.curr_comp_id[c] == ci;
        let etched = |c: CellId| self.puzzle.is_etched(c);
        // Groups: (cells, open).
        let mut group_of: std::collections::HashMap<CellId, usize> = Default::default();
        let mut groups: Vec<(Vec<CellId>, bool)> = Vec::new();
        for &s in cells {
            if group_of.contains_key(&s) {
                continue;
            }
            let g = groups.len();
            group_of.insert(s, g);
            let mut members = vec![s];
            let mut open = false;
            let mut i = 0;
            while i < members.len() {
                let c = members[i];
                i += 1;
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if !self.grid.cell_exists[o] || etched(o) != etched(s) {
                        continue;
                    }
                    if in_comp(o) {
                        if let std::collections::hash_map::Entry::Vacant(v) = group_of.entry(o) {
                            v.insert(g);
                            members.push(o);
                        }
                    } else if self.edges[e] != EdgeState::Cut {
                        open = true;
                    }
                }
            }
            groups.push((members, open));
        }
        let closed = groups.iter().filter(|(_, open)| !open).count();
        let any_open = groups.iter().any(|(_, open)| *open);
        let mut sum = SectionSum {
            closed,
            any_open,
            finished: None,
            max_open: 0,
        };
        for (g, open) in &groups {
            let (mut r0, mut r1, mut c0, mut c1) = (usize::MAX, 0, usize::MAX, 0);
            for &c in g {
                let (r, col) = self.grid.cell_pos(c);
                (r0, r1, c0, c1) = (r0.min(r), r1.max(r), c0.min(col), c1.max(col));
            }
            for &c in g {
                info.group[c] = Some((g.len(), (r0, r1, c0, c1)));
            }
            if *open {
                sum.max_open = sum.max_open.max(g.len());
            } else if rules.submatch && sum.finished.is_none() {
                sum.finished = Some((self.submatch_key(g), g.len()));
            }
        }
        info.sums[ci] = Some(sum);

        if let Some(n) = rules.sectioned {
            if closed + usize::from(any_open) > n {
                return Err(());
            }
            if closed == n {
                // Complete: whatever joins it would be another section.
                for &c in cells {
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        let (a, b) = self.grid.edge_cells(e);
                        let o = if a == c { b } else { a };
                        if self.grid.cell_exists[o]
                            && !in_comp(o)
                            && self.edges[e] == EdgeState::Unknown
                        {
                            cut.push(e);
                        }
                    }
                }
            }
        }

        if rules.submatch {
            if let Some((first, _)) = groups.iter().find(|(_, open)| !open) {
                let key = self.submatch_key(first);
                let size = first.len();
                for (g, open) in &groups {
                    if g.len() > size || (!open && self.submatch_key(g) != key) {
                        return Err(());
                    }
                    if *open && g.len() == size {
                        // Full size: no same-kind cell may join it.
                        for &c in g {
                            for e in self.grid.cell_edges(c).into_iter().flatten() {
                                let (a, b) = self.grid.edge_cells(e);
                                let o = if a == c { b } else { a };
                                if self.grid.cell_exists[o]
                                    && !in_comp(o)
                                    && etched(o) == etched(c)
                                    && self.edges[e] == EdgeState::Unknown
                                {
                                    cut.push(e);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Under submatch a piece of area A is k sections of A / k cells. With
        // two sections or more they have at most d cells, the largest
        // proper divisor of A: a group of d cells is a full section, and a
        // bigger group leaves the piece one section, of one kind.
        let area = (self.prop.curr_min_area.len() > ci
            && self.prop.curr_min_area[ci] == self.prop.curr_max_area[ci])
            .then(|| self.prop.curr_min_area[ci]);
        if let Some(a) = area.filter(|&a| rules.submatch && a >= 2 && self.bridges.is_empty()) {
            let d = a / (2..=a).find(|p| a.is_multiple_of(*p)).unwrap();
            let biggest = groups.iter().map(|(g, _)| g.len()).max().unwrap_or(0);
            let multi = groups.len() >= 2;
            if biggest > d && multi {
                return Err(());
            }
            for (g, open) in &groups {
                // A finished section has A / k cells (alone, it has to be the
                // whole piece or there will be other sections).
                if !open && !a.is_multiple_of(g.len()) {
                    return Err(());
                }
                // Full: no cell of its kind may join it. One kind only: no
                // cell of the other kind may.
                let same = if multi && g.len() == d {
                    true
                } else if biggest > d {
                    false
                } else {
                    continue;
                };
                for &c in g {
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        let (x, y) = self.grid.edge_cells(e);
                        let o = if x == c { y } else { x };
                        if self.grid.cell_exists[o]
                            && !in_comp(o)
                            && (etched(o) == etched(c)) == same
                            && self.edges[e] == EdgeState::Unknown
                        {
                            cut.push(e);
                        }
                    }
                }
            }
        }

        for (g, open) in &groups {
            let er = if etched(g[0]) {
                &rules.etched_rules
            } else {
                &rules.pristine_rules
            };
            if !er.boxy && !er.non_boxy {
                continue;
            }
            let (h, w) = self.bbox_dims(g);
            let rect = h * w == g.len();
            if !open && ((er.boxy && !rect) || (er.non_boxy && rect)) {
                return Err(());
            }
            if er.boxy && !rect {
                // The section is a rectangle around the group: every cell of
                // its bounding box is of that kind and in this piece.
                let (mut r0, mut c0) = (usize::MAX, usize::MAX);
                for &c in g {
                    let (r, col) = self.grid.cell_pos(c);
                    r0 = r0.min(r);
                    c0 = c0.min(col);
                }
                for r in r0..r0 + h {
                    for col in c0..c0 + w {
                        let c = self.grid.cell_id(r, col);
                        if !self.grid.cell_exists[c] || etched(c) != etched(g[0]) {
                            return Err(());
                        }
                        for e in self.grid.cell_edges(c).into_iter().flatten() {
                            let (a, b) = self.grid.edge_cells(e);
                            let o = if a == c { b } else { a };
                            let (orow, ocol) = self.grid.cell_pos(o);
                            let inside =
                                (r0..r0 + h).contains(&orow) && (c0..c0 + w).contains(&ocol);
                            if inside
                                && self.grid.cell_exists[o]
                                && self.edges[e] != EdgeState::Uncut
                            {
                                uncut.push(e);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// What `ll_sections` found of a component's sections.
#[derive(Clone)]
struct SectionSum {
    /// Finished sections (no edge to a cell of their kind left to join).
    closed: usize,
    any_open: bool,
    /// Under submatch, the shape and size of a finished section.
    finished: Option<(crate::types::Shape, usize)>,
    /// Size of the largest unfinished section.
    max_open: usize,
}

/// Rows, then columns, inclusive.
type Bbox = (usize, usize, usize, usize);

struct SectionInfo {
    sums: Vec<Option<SectionSum>>,
    /// Size and bounding box (rows, then columns) of each cell's section.
    group: Vec<Option<(usize, Bbox)>>,
}
