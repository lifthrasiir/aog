//! Search for the "same-area-groups" case: the distinct area clue values sum to
//! the total cell count, so every distinct value is exactly one piece and all
//! clue cells with that value lie in it.
//!
//! Groups are placed one at a time (smallest area first). Each placement is
//! enumerated lazily (Redelmeier) inside the cells still free, and after every
//! placement the free region is checked: each connected component of free
//! cells must be exactly covered by the remaining groups anchored in it. The
//! last group is simply the complement.

use super::Solver;
use crate::polyomino::{self, canonical};
use crate::types::*;

struct Group {
    area: usize,
    anchors: Vec<CellId>,
}

struct GroupedSearch {
    groups: Vec<Group>,
    /// Adjacency over existing cells, not crossing Cut edges.
    adj: Vec<Vec<CellId>>,
    /// Neighbours across already-decided Uncut edges (same piece).
    uncut_adj: Vec<Vec<CellId>>,
    /// Edge states before the search; leaves overwrite `Solver::edges`.
    init_edges: Vec<EdgeState>,
    /// Owning group of each cell, `usize::MAX` if free.
    owner: Vec<usize>,
    /// For each cell, the group whose anchor it is (`usize::MAX` otherwise).
    anchor_of: Vec<usize>,
    existing: Vec<CellId>,
    pos: Vec<(usize, usize)>,
    // Per-growth scratch.
    cur: Vec<CellId>,
    /// Redelmeier "seen" marks, one layer per group being grown.
    seen: Vec<Vec<bool>>,
    // Free-region check scratch.
    comp: Vec<usize>,
    stack: Vec<CellId>,
}

impl Solver {
    pub(crate) fn solve_grouped_areas(&mut self) {
        let mut groups: Vec<Group> = Vec::new();
        for clue in &self.puzzle.cell_clues {
            if let CellClue::Area { cell, value } = *clue {
                match groups.iter_mut().find(|g| g.area == value) {
                    Some(g) => g.anchors.push(cell),
                    None => groups.push(Group {
                        area: value,
                        anchors: vec![cell],
                    }),
                }
            }
        }
        if groups.iter().any(|g| g.anchors.len() > g.area) {
            return;
        }
        groups.sort_by_key(|g| g.area);

        let n = self.grid.num_cells();
        // Respect the edges decided by the initial propagation (which may
        // encode clues, e.g. single-piece watchtowers).
        let mut adj = vec![Vec::new(); n];
        let mut uncut_adj = vec![Vec::new(); n];
        let mut existing = Vec::new();
        for c in 0..n {
            if !self.grid.cell_exists[c] {
                continue;
            }
            existing.push(c);
            for eid in self.grid.cell_edges(c).into_iter().flatten() {
                if self.edges[eid] == EdgeState::Cut {
                    continue;
                }
                let (c1, c2) = self.grid.edge_cells(eid);
                let other = if c1 == c { c2 } else { c1 };
                if self.grid.cell_exists[other] {
                    adj[c].push(other);
                    if self.edges[eid] == EdgeState::Uncut {
                        uncut_adj[c].push(other);
                    }
                }
            }
        }
        let mut anchor_of = vec![usize::MAX; n];
        for (gi, g) in groups.iter().enumerate() {
            for &a in &g.anchors {
                anchor_of[a] = gi;
            }
        }

        let ng = groups.len();
        let mut s = GroupedSearch {
            groups,
            adj,
            uncut_adj,
            init_edges: self.edges.clone(),
            owner: vec![usize::MAX; n],
            anchor_of,
            existing,
            pos: (0..n).map(|c| self.grid.cell_pos(c)).collect(),
            cur: Vec::new(),
            seen: vec![vec![false; n]; ng],
            comp: vec![usize::MAX; n],
            stack: Vec::new(),
        };
        if s.groups.is_empty() || !s.free_region_ok(0) {
            return;
        }
        self.grouped_place(&mut s, 0);
    }

    fn grouped_place(&mut self, s: &mut GroupedSearch, gi: usize) {
        if self.solution_count >= 2 {
            return;
        }
        if gi + 1 == s.groups.len() {
            // The last group takes every free cell; free_region_ok already
            // verified it is one component containing all its anchors.
            for &c in &s.existing {
                if s.owner[c] == usize::MAX {
                    s.owner[c] = gi;
                }
            }
            self.grouped_leaf(s);
            for &c in &s.existing {
                if s.owner[c] == gi {
                    s.owner[c] = usize::MAX;
                }
            }
            return;
        }

        self.node_count += 1;
        self.report_progress();
        let start = s.groups[gi].anchors[0];
        s.cur.clear();
        s.cur.push(start);
        s.owner[start] = gi;
        s.seen[gi][start] = true;
        let mut untried = Vec::new();
        for i in 0..s.adj[start].len() {
            let nb = s.adj[start][i];
            if s.can_take(nb, gi) {
                s.seen[gi][nb] = true;
                untried.push(nb);
            }
        }
        self.grouped_grow(s, gi, untried);
        for i in 0..s.adj[start].len() {
            s.seen[gi][s.adj[start][i]] = false;
        }
        s.seen[gi][start] = false;
        s.owner[start] = usize::MAX;
        s.cur.clear();
    }

    fn grouped_grow(&mut self, s: &mut GroupedSearch, gi: usize, mut untried: Vec<CellId>) {
        let area = s.groups[gi].area;
        if s.cur.len() == area {
            if s.groups[gi].anchors.iter().all(|&a| s.owner[a] == gi)
                && s.closed_under_uncut(gi)
                && s.free_region_ok(gi + 1)
            {
                let saved = std::mem::take(&mut s.cur);
                self.grouped_place(s, gi + 1);
                s.cur = saved;
            }
            return;
        }
        let left = area - s.cur.len();
        if !s.anchors_reachable(gi, left) {
            return;
        }

        let mut added: Vec<CellId> = Vec::new();
        while let Some(v) = untried.pop() {
            s.cur.push(v);
            s.owner[v] = gi;
            let mut next = untried.clone();
            added.clear();
            for i in 0..s.adj[v].len() {
                let nb = s.adj[v][i];
                if !s.seen[gi][nb] && s.can_take(nb, gi) {
                    s.seen[gi][nb] = true;
                    next.push(nb);
                    added.push(nb);
                }
            }
            let added_now = std::mem::take(&mut added);
            self.grouped_grow(s, gi, next);
            for &a in &added_now {
                s.seen[gi][a] = false;
            }
            added = added_now;
            s.owner[v] = usize::MAX;
            s.cur.pop();
            if self.solution_count >= 2 {
                break;
            }
        }
        // Cells popped from `untried` at this level stay `seen` until the
        // caller unmarks them, which is what makes the enumeration unique.
    }

    fn grouped_leaf(&mut self, s: &GroupedSearch) {
        let ng = s.groups.len();
        let mut cells_of: Vec<Vec<CellId>> = vec![Vec::new(); ng];
        for &c in &s.existing {
            cells_of[s.owner[c]].push(c);
        }
        let mut edges = s.init_edges.clone();
        for &c in &s.existing {
            for eid in self.grid.cell_edges(c).into_iter().flatten() {
                let (c1, c2) = self.grid.edge_cells(eid);
                let other = if c1 == c { c2 } else { c1 };
                let want = if !self.grid.cell_exists[other] || s.owner[other] != s.owner[c] {
                    EdgeState::Cut
                } else {
                    EdgeState::Uncut
                };
                // A Cut edge decided before the search (pre-cut or
                // propagated) cannot lie inside a piece.
                if s.init_edges[eid] != EdgeState::Unknown && s.init_edges[eid] != want {
                    return;
                }
                edges[eid] = want;
            }
        }
        self.edges = edges;
        self.uncut_epoch += 1;
        let pieces: Vec<Piece> = cells_of
            .into_iter()
            .zip(&s.groups)
            .map(|(cells, g)| {
                let sc: Vec<(i32, i32)> = cells
                    .iter()
                    .map(|&c| {
                        let (r, col) = self.grid.cell_pos(c);
                        (r as i32, col as i32)
                    })
                    .collect();
                Piece {
                    cells,
                    area: g.area,
                    canonical: canonical(&polyomino::make_shape(&sc)),
                }
            })
            .collect();
        if self.validate(&pieces) {
            self.save_solution(pieces);
        }
    }
}

impl GroupedSearch {
    fn can_take(&self, c: CellId, gi: usize) -> bool {
        self.owner[c] == usize::MAX && (self.anchor_of[c] == usize::MAX || self.anchor_of[c] == gi)
    }

    /// Every anchor of `gi` not yet taken must be within `left` steps
    /// (Manhattan lower bound) of the current partial piece.
    fn anchors_reachable(&self, gi: usize, left: usize) -> bool {
        let mut unreached = 0;
        for &a in &self.groups[gi].anchors {
            if self.owner[a] == gi {
                continue;
            }
            unreached += 1;
            let (ar, ac) = self.pos[a];
            let d = self
                .cur
                .iter()
                .map(|&c| {
                    let (r, col) = self.pos[c];
                    r.abs_diff(ar) + col.abs_diff(ac)
                })
                .min()
                .unwrap_or(usize::MAX);
            if d > left {
                return false;
            }
        }
        unreached <= left
    }

    /// Every Uncut edge leaving the current piece must stay inside it.
    fn closed_under_uncut(&self, gi: usize) -> bool {
        self.cur
            .iter()
            .all(|&c| self.uncut_adj[c].iter().all(|&o| self.owner[o] == gi))
    }

    /// Check that the free cells can still be covered by groups `from..`:
    /// each component of free cells must contain all anchors of the groups
    /// anchored in it, and its size must equal their total area.
    fn free_region_ok(&mut self, from: usize) -> bool {
        for &c in &self.existing {
            self.comp[c] = usize::MAX;
        }
        let mut ncomp = 0;
        // (size, area sum) per component.
        let mut stats: Vec<(usize, usize)> = Vec::new();
        for gi in from..self.groups.len() {
            let a0 = self.groups[gi].anchors[0];
            if self.owner[a0] != usize::MAX {
                return false;
            }
            if self.comp[a0] == usize::MAX {
                let id = ncomp;
                ncomp += 1;
                let mut size = 0;
                self.comp[a0] = id;
                self.stack.push(a0);
                while let Some(v) = self.stack.pop() {
                    size += 1;
                    for &nb in &self.adj[v] {
                        if self.owner[nb] == usize::MAX && self.comp[nb] == usize::MAX {
                            self.comp[nb] = id;
                            self.stack.push(nb);
                        }
                    }
                }
                stats.push((size, 0));
            }
            let id = self.comp[a0];
            if self.groups[gi].anchors.iter().any(|&a| self.comp[a] != id) {
                return false;
            }
            stats[id].1 += self.groups[gi].area;
        }
        if stats.iter().any(|&(size, sum)| size != sum) {
            return false;
        }
        // Free cells outside every anchored component cannot be covered.
        self.existing
            .iter()
            .all(|&c| self.owner[c] != usize::MAX || self.comp[c] != usize::MAX)
    }
}
