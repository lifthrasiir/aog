//! Propagation of the LL (first DLC) clues and rules over components.
//!
//! A component (cells joined by Uncut edges) lies inside one piece, and the
//! cells reachable from it across edges that are not Cut hold that piece.
//! So its etched and pristine counts are lower bounds of the piece's, and
//! those of its region upper bounds. This rules out components whose clues
//! can no longer hold, checks sealed components in full, and cuts edges
//! whose merge would exceed a bound that only grows with the piece.

use crate::solver::Solver;
use crate::types::*;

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
    /// Replica letter (`u8::MAX`: none).
    replica: u8,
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
            };
            region[s] = id;
            stack.clear();
            stack.push(s);
            while let Some(c) = stack.pop() {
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
                for e in self.grid.cell_edges(c).into_iter().flatten() {
                    if self.edges[e] == EdgeState::Cut {
                        continue;
                    }
                    let (a, b) = self.grid.edge_cells(e);
                    let o = if a == c { b } else { a };
                    if self.grid.cell_exists[o] && region[o] == usize::MAX {
                        region[o] = id;
                        stack.push(o);
                    }
                }
            }
            region_load.push(acc);
        }
        self.stack_buf = stack;
        let res = self.propagate_ll_comps(num_comp, &region, &region_load);
        self.prop.ll_region = region;
        self.prop.ll_region_load = region_load;
        res
    }

    fn propagate_ll_comps(
        &mut self,
        num_comp: usize,
        region: &[usize],
        region_load: &[RegionLoad],
    ) -> Result<bool, ()> {
        let counts = self.ll_counts;
        // A region holds whole pieces: some number k of them must fit its
        // etched, pristine and cell counts at once, that is k * lo <= v <=
        // k * hi for each.
        for rl in region_load {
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
            if klo > khi {
                return Err(());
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
                replica: u8::MAX,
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
                        }
                        CellClue::Balloon { dir, .. } => ld.balloons |= dir_bit(*dir),
                        CellClue::Calipers { kind, .. } => {
                            let (h, w) = self.bbox_dims(cells);
                            let ok = match kind {
                                CalipersKind::Tall => rh > w,
                                CalipersKind::Wide => rw > h,
                                CalipersKind::Square => h.max(w) <= rh.min(rw),
                            };
                            if !ok {
                                return Err(());
                            }
                        }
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
            if ld.etched > ld.etched_max
                || ld.pristine > ld.pristine_max
                || ld.balloons & ld.touches != 0
            {
                return Err(());
            }
            loads.push(Some(ld));
        }

        // Merges that would break a bound which only grows with the piece.
        let mut cut = Vec::new();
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
                || (x.balloons | y.balloons) & (x.touches | y.touches) != 0
                || (x.replica != u8::MAX && y.replica != u8::MAX && x.replica != y.replica);
            if bad {
                cut.push(e);
            }
        }
        for &e in &cut {
            if !self.set_edge(e, EdgeState::Cut) {
                return Err(());
            }
        }
        if !cut.is_empty() {
            tracing::debug!(cut = cut.len(), "ll merges cut");
        }
        Ok(!cut.is_empty())
    }
}
