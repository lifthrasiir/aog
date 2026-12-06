//! Cut capacity reasoning for rose puzzles.
//!
//! Every piece holds exactly one gem (rose cell) of each symbol. Take a set
//! S of gems: every piece holding one of them still needs the symbols S
//! lacks, so it must reach a gem of those symbols (a sink). The pieces are
//! disjoint, so if `need` pieces must touch S, there are `need` vertex-
//! disjoint paths from S to the sinks, and the min vertex cut separating
//! them is at least `need` (Menger). When it is exactly `need` the cut is
//! saturated: each of its cells belongs to one of those pieces, and so does
//! every cell sealed behind it.
//!
//! Gem sets of two symbols that are sealed off this way are the areas of
//! the puzzle; the search first decides, for each label and symbol, which
//! area provides the gem (see `area_branch`). Together with the matching of
//! each symbol to the labels, this finds the parity arguments people use
//! ("every area gives each of its pieces two gems, so ...") by search over
//! a handful of cases instead of over cells.

use super::{Labeling, NIL};
use crate::types::*;

/// A set of gems whose pieces must leave through a narrow vertex cut to
/// reach the gems of the other symbols.
pub(super) struct CutSet {
    src: Vec<CellId>,
    /// Symbols present in `src`.
    syms: u8,
    /// Most gems of one symbol in `src`: that many pieces at least.
    max_same: usize,
    /// Gems of the symbols absent from `src`.
    sinks: Vec<CellId>,
}

/// Cut sets of a labelling and the state to evaluate them.
pub(super) struct Cuts {
    sets: Vec<CutSet>,
    /// Indices of the area sets to branch on, largest first.
    areas: Vec<usize>,
    flow: std::cell::RefCell<VFlow>,
    /// Per set: (evaluations, saturations or failures), for scheduling.
    activity: std::cell::RefCell<Vec<(usize, usize)>>,
    tick: std::cell::Cell<usize>,
}

/// Sets that never saturated in this many evaluations are tried only now
/// and then (skipping a propagator is always sound).
const IDLE_EVALS: usize = 1000;
const IDLE_PERIOD: usize = 32;

/// Outcome of one cut set on the current domains.
struct CutEval {
    /// Pieces that must touch the gems.
    need: usize,
    /// Max flow (= min cut), at most need + 1.
    flow: usize,
    /// Labels of those pieces (when saturated).
    labels: u64,
    /// Cut cells, and the cells sealed behind them (when saturated).
    cut: Vec<CellId>,
    inside: Vec<CellId>,
    /// The region behind the min cut holds no other gem (when asked).
    closed: bool,
}

impl Cuts {
    pub(super) fn area_count(&self) -> usize {
        self.areas.len()
    }
}

impl Labeling {
    /// Cut sets around each gem, grown by symbol pair and radius, that are
    /// within one of saturation on the initial domains; None without rose.
    pub(super) fn find_cuts(&self, dom: &[u64]) -> Option<Cuts> {
        let n = dom.len();
        let gems: Vec<CellId> = self
            .cells
            .iter()
            .copied()
            .filter(|&c| self.sym[c] != u8::MAX)
            .collect();
        if gems.is_empty() {
            return None;
        }
        let all_syms = gems.iter().fold(0u8, |m, &c| m | 1 << self.sym[c]);
        let mut cuts = Cuts {
            sets: Vec::new(),
            areas: Vec::new(),
            flow: std::cell::RefCell::new(VFlow::new(n)),
            activity: std::cell::RefCell::new(Vec::new()),
            tick: std::cell::Cell::new(0),
        };
        let mut seen: std::collections::HashSet<Vec<CellId>> = Default::default();
        let mut closed: Vec<bool> = Vec::new();
        let mut dist = vec![usize::MAX; n];
        let mut queue = std::collections::VecDeque::new();
        for &g in &gems {
            dist.iter_mut().for_each(|d| *d = usize::MAX);
            dist[g] = 0;
            queue.push_back(g);
            while let Some(c) = queue.pop_front() {
                for &o in &self.adj[c] {
                    if dist[o] == usize::MAX {
                        dist[o] = dist[c] + 1;
                        queue.push_back(o);
                    }
                }
            }
            for other in 0..8u8 {
                let pair = (1u8 << self.sym[g]) | (1 << other);
                if all_syms >> other & 1 == 0 || pair == all_syms {
                    continue;
                }
                for radius in 1..=8 {
                    let src: Vec<CellId> = gems
                        .iter()
                        .copied()
                        .filter(|&c| pair >> self.sym[c] & 1 == 1 && dist[c] <= radius)
                        .collect();
                    if !seen.insert(src.clone()) {
                        continue;
                    }
                    let mut count = [0usize; 8];
                    for &c in &src {
                        count[self.sym[c] as usize] += 1;
                    }
                    let syms = src.iter().fold(0u8, |m, &c| m | 1 << self.sym[c]);
                    let sinks = gems
                        .iter()
                        .copied()
                        .filter(|&c| syms >> self.sym[c] & 1 == 0)
                        .collect();
                    let set = CutSet {
                        src,
                        syms,
                        max_same: *count.iter().max().unwrap(),
                        sinks,
                    };
                    let ev = self.eval_cut(&cuts.flow, dom, &set, true);
                    if ev.need >= 2 && ev.flow <= ev.need + 1 {
                        cuts.sets.push(set);
                        closed.push(ev.closed);
                    }
                }
            }
        }
        // Areas: sealed two-symbol sets not inside a larger one.
        let sets = &cuts.sets;
        let is_area = |i: usize| closed[i] && sets[i].syms.count_ones() == 2;
        let mut areas: Vec<usize> = (0..sets.len())
            .filter(|&i| is_area(i))
            .filter(|&i| {
                !(0..sets.len()).any(|j| {
                    is_area(j)
                        && sets[j].src.len() > sets[i].src.len()
                        && sets[i].src.iter().all(|c| sets[j].src.contains(c))
                })
            })
            .collect();
        areas.sort_by_key(|&i| std::cmp::Reverse(sets[i].src.len()));
        cuts.areas = areas;
        *cuts.activity.borrow_mut() = vec![(0, 0); cuts.sets.len()];
        tracing::info!(
            sets = cuts.sets.len(),
            areas = cuts.areas.len(),
            "labeling cut sets"
        );
        Some(cuts)
    }

    fn eval_cut(
        &self,
        flow: &std::cell::RefCell<VFlow>,
        dom: &[u64],
        cs: &CutSet,
        want_closed: bool,
    ) -> CutEval {
        let mut fl = flow.borrow_mut();
        let fl = &mut *fl;
        let lmask = cs.src.iter().fold(0u64, |m, &c| m | dom[c]);
        for &c in &cs.src {
            fl.src[c] = true;
        }
        // Labels that must touch the gems: all their candidates of one of
        // its symbols lie in src.
        let mut must = 0u64;
        let mut rest = lmask;
        while rest != 0 {
            let bit = rest.isolate_lowest_one();
            rest &= rest - 1;
            for s in 0..8 {
                if cs.syms >> s & 1 == 0 {
                    continue;
                }
                let mut any = false;
                let mut all_in = true;
                for &c in &self.gems_by_sym[s] {
                    if dom[c] & bit != 0 {
                        any = true;
                        if !fl.src[c] {
                            all_in = false;
                            break;
                        }
                    }
                }
                if any && all_in {
                    must |= bit;
                    break;
                }
            }
        }
        let need = cs.max_same.max(must.count_ones() as usize);
        // The paths belong to pieces with labels of src: only their cells.
        for &c in &self.cells {
            fl.active[c] = dom[c] & lmask != 0;
        }
        for &c in &cs.sinks {
            fl.sink[c] = true;
        }
        let flow = fl.run(&self.adj, &cs.src, need);
        let mut ev = CutEval {
            need,
            flow,
            labels: 0,
            cut: Vec::new(),
            inside: Vec::new(),
            closed: false,
        };
        if flow <= need {
            // The last search failed: `reached` is the residual reach.
            if want_closed {
                let gems_in = self
                    .cells
                    .iter()
                    .filter(|&&c| fl.reached(2 * c) && self.sym[c] != u8::MAX)
                    .count();
                ev.closed = gems_in == cs.src.len();
            }
            if flow == need {
                self.saturated(fl, dom, cs, lmask, must, &mut ev);
            }
        }
        for &c in &cs.src {
            fl.src[c] = false;
        }
        for &c in &cs.sinks {
            fl.sink[c] = false;
        }
        ev
    }

    /// Exactly `need` pieces touch src, each through its own cut cell.
    fn saturated(
        &self,
        fl: &VFlow,
        dom: &[u64],
        cs: &CutSet,
        lmask: u64,
        must: u64,
        ev: &mut CutEval,
    ) {
        let need = ev.need;
        let mut labels = lmask;
        if must.count_ones() as usize == need {
            labels &= must;
        }
        if cs.max_same == need {
            for s in 0..8u8 {
                let (mut k, mut m) = (0, 0u64);
                for &c in &cs.src {
                    if self.sym[c] == s {
                        k += 1;
                        m |= dom[c];
                    }
                }
                if k == need {
                    labels &= m;
                }
            }
        }
        ev.labels = labels;
        let n = dom.len();
        let mut in_cut = vec![false; n];
        let mut side = vec![false; n];
        let mut inside = Vec::new();
        for &c in &self.cells {
            if fl.reached(2 * c) {
                if fl.reached(2 * c + 1) {
                    side[c] = true;
                    inside.push(c);
                } else {
                    ev.cut.push(c);
                    in_cut[c] = true;
                }
            }
        }
        // Cells behind the cut, if no other piece can get in: sealed in the
        // full graph (no gem of the missing symbols is in there).
        if inside
            .iter()
            .all(|&c| self.adj[c].iter().all(|&o| side[o] || in_cut[o]))
        {
            ev.inside = inside;
        }
    }

    /// Saturated cuts: their cells, the cells sealed behind them and the
    /// gems belong to the pieces of the gems. Returns whether domains
    /// changed, or Err on a cut smaller than the pieces needing it.
    pub(super) fn cut_propagate(&self, cuts: &Cuts, dom: &mut [u64]) -> Result<bool, ()> {
        let mut changed = false;
        let tick = cuts.tick.get() + 1;
        cuts.tick.set(tick);
        for (i, cs) in cuts.sets.iter().enumerate() {
            let (evals, hits) = cuts.activity.borrow()[i];
            if hits == 0 && evals >= IDLE_EVALS && !(tick + i).is_multiple_of(IDLE_PERIOD) {
                continue;
            }
            let ev = self.eval_cut(&cuts.flow, dom, cs, false);
            {
                let mut act = cuts.activity.borrow_mut();
                act[i].0 += 1;
                if ev.flow <= ev.need {
                    act[i].1 += 1;
                }
            }
            if ev.flow < ev.need {
                return Err(());
            }
            if ev.flow != ev.need {
                continue;
            }
            for &c in ev.cut.iter().chain(&ev.inside).chain(&cs.src) {
                let d = dom[c] & ev.labels;
                if d != dom[c] {
                    if d == 0 {
                        return Err(());
                    }
                    dom[c] = d;
                    changed = true;
                }
            }
        }
        Ok(changed)
    }

    /// Where does a label take one symbol: inside an area or outside it?
    /// Returns (label, candidates inside, candidates outside).
    pub(super) fn area_branch(
        &self,
        cuts: &Cuts,
        dom: &[u64],
    ) -> Option<(usize, Vec<CellId>, Vec<CellId>)> {
        for &i in &cuts.areas {
            let cs = &cuts.sets[i];
            for s in 0..8 {
                if cs.syms >> s & 1 == 0 {
                    continue;
                }
                for l in 0..self.labels {
                    let bit = 1u64 << l;
                    let (mut inside, mut outside) = (Vec::new(), Vec::new());
                    for &g in &self.gems_by_sym[s] {
                        if dom[g] & bit != 0 {
                            if cs.src.contains(&g) {
                                inside.push(g);
                            } else {
                                outside.push(g);
                            }
                        }
                    }
                    if !inside.is_empty() && !outside.is_empty() {
                        return Some((l, inside, outside));
                    }
                }
            }
        }
        None
    }
}

/// Vertex-disjoint augmenting paths on the cell graph without building it:
/// unit capacity per cell, unlimited into sinks; states in(c) = 2c and
/// out(c) = 2c + 1.
pub(super) struct VFlow {
    active: Vec<bool>,
    src: Vec<bool>,
    sink: Vec<bool>,
    /// A path goes through the cell.
    used: Vec<bool>,
    /// For used cells: the previous cell on the path (FROM_SRC at its start).
    pred: Vec<usize>,
    vis: Vec<u32>,
    par: Vec<usize>,
    epoch: u32,
    queue: Vec<usize>,
}

const FROM_SRC: usize = usize::MAX - 1;

impl VFlow {
    fn new(n: usize) -> Self {
        VFlow {
            active: vec![false; n],
            src: vec![false; n],
            sink: vec![false; n],
            used: vec![false; n],
            pred: vec![NIL; n],
            vis: vec![0; 2 * n],
            par: vec![NIL; 2 * n],
            epoch: 0,
            queue: Vec::with_capacity(2 * n),
        }
    }

    fn reached(&self, state: usize) -> bool {
        self.vis[state] == self.epoch
    }

    /// Max flow from `srcs` to the sinks, stopping once it exceeds `limit`.
    /// When it returns at most `limit`, `reached` gives the residual reach.
    fn run(&mut self, adj: &[Vec<CellId>], srcs: &[CellId], limit: usize) -> usize {
        self.used.iter_mut().for_each(|x| *x = false);
        let mut f = 0;
        loop {
            self.epoch += 1;
            let ep = self.epoch;
            self.queue.clear();
            for &s in srcs {
                if self.active[s] && self.vis[2 * s] != ep {
                    self.vis[2 * s] = ep;
                    self.par[2 * s] = FROM_SRC;
                    self.queue.push(2 * s);
                }
            }
            let mut end = NIL;
            let mut qi = 0;
            'bfs: while qi < self.queue.len() {
                let u = self.queue[qi];
                qi += 1;
                let c = u / 2;
                // Visit state v from u; true when v reaches a sink.
                let visit = |v: usize, me: &mut Self| -> bool {
                    if me.vis[v] == ep {
                        return false;
                    }
                    me.vis[v] = ep;
                    me.par[v] = u;
                    me.queue.push(v);
                    v.is_multiple_of(2) && me.sink[v / 2]
                };
                if u.is_multiple_of(2) {
                    if !self.used[c] {
                        visit(2 * c + 1, self);
                    } else if self.pred[c] != FROM_SRC {
                        // Back along the path into c.
                        visit(2 * self.pred[c] + 1, self);
                    }
                } else {
                    for &o in &adj[c] {
                        if self.active[o] && visit(2 * o, self) {
                            end = 2 * o;
                            break 'bfs;
                        }
                    }
                    if self.used[c] {
                        visit(2 * c, self);
                    }
                }
            }
            if end == NIL {
                return f;
            }
            f += 1;
            if f > limit {
                return f;
            }
            let mut path = vec![end];
            let mut v = end;
            while self.par[v] != FROM_SRC {
                v = self.par[v];
                path.push(v);
            }
            path.reverse();
            self.pred[path[0] / 2] = FROM_SRC;
            for w in path.windows(2) {
                let (a, b) = (w[0], w[1]);
                let (ca, cb) = (a / 2, b / 2);
                match (a % 2, b % 2) {
                    (0, 1) if ca == cb => self.used[ca] = true,
                    (1, 0) if ca == cb => self.used[ca] = false,
                    // Backwards along cb -> ca: cancelled, ca gets a new pred
                    // from the step that entered it.
                    (0, 1) => {}
                    _ => {
                        if !self.sink[cb] {
                            self.pred[cb] = ca;
                        }
                    }
                }
            }
        }
    }
}
