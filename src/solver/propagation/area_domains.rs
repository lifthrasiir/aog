//! Area domains (Fillomino-style): every component gets the set of areas its
//! piece can still have, as a bitmask, instead of only an interval.
//!
//! Domains start from the area bounds, clues and growth potential and are
//! narrowed to a fixpoint by
//! - size separation: a piece of known area v rules v out for every piece it
//!   touches across a Cut edge;
//! - inequality, difference and gemini clues between two components, and
//!   replica clues of one letter;
//! - reach: the components allowing v that are joined by Unknown edges must
//!   hold at least v cells, or none of them can have area v.
//!
//! Deductions: an Unknown edge between components with disjoint domains is
//! Cut; under size separation, two components that both need area v and
//! touch over an Unknown edge must merge; a component that needs area v and
//! whose v-group holds exactly v cells is that whole group.

use super::super::{EdgeForcer, Solver};
use crate::types::*;

type Mask = u128;
const MAX_AREA: usize = 127;

fn range_mask(lo: usize, hi: usize) -> Mask {
    if lo > hi || lo > MAX_AREA {
        return 0;
    }
    let hi = hi.min(MAX_AREA);
    let width = hi - lo + 1;
    let ones = if width >= 128 {
        Mask::MAX
    } else {
        (1 << width) - 1
    };
    ones << lo
}

/// Areas x with x + d or x - d in `m` (and x >= 1).
fn shift_both(m: Mask, d: usize) -> Mask {
    if d >= 128 {
        return 0;
    }
    ((m >> d) | (m << d)) & !1
}

impl Solver {
    /// Solitude: an unclued component joins the piece of exactly one clue.
    /// For area v it must be reachable from a clued component allowing v
    /// through unclued v-compatible components, with the clued component and
    /// every component on the way (whole) adding up to at most v cells.
    fn narrow_by_clue_distance(
        &self,
        dom: &mut [Mask],
        open: &[Vec<(usize, EdgeId)>],
        all: Mask,
        changed: &mut bool,
    ) -> Result<(), ()> {
        let nc = dom.len();
        let clued = |ci: usize| self.prop.comp_clue_cells[ci] > 0;
        let mut dist = vec![usize::MAX; nc];
        let mut allowed = vec![false; nc];
        let mut queue = std::collections::VecDeque::new();
        let mut bits = all;
        while bits != 0 {
            let v = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let vbit: Mask = 1 << v;
            allowed.fill(false);
            for k in 0..nc {
                if !clued(k) || dom[k] & vbit == 0 {
                    continue;
                }
                dist.fill(usize::MAX);
                dist[k] = self.curr_comp_sz[k];
                queue.push_back(k);
                while let Some(ci) = queue.pop_front() {
                    allowed[ci] = true;
                    for &(cj, _) in &open[ci] {
                        if clued(cj) || dom[cj] & vbit == 0 {
                            continue;
                        }
                        let d = dist[ci] + self.curr_comp_sz[cj];
                        if d <= v && d < dist[cj] {
                            dist[cj] = d;
                            queue.push_back(cj);
                        }
                    }
                }
            }
            for ci in 0..nc {
                if !clued(ci) && dom[ci] & vbit != 0 && !allowed[ci] {
                    dom[ci] &= !vbit;
                    if dom[ci] == 0 {
                        return Err(());
                    }
                    *changed = true;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn area_domains_apply(&self) -> bool {
        self.eff_max_area <= MAX_AREA
            && (self.puzzle.rules.size_separation
                || self.puzzle.rules.solitude
                || !self.puzzle.edge_clues.is_empty()
                || !self.prop.replica_classes.is_empty()
                || self
                    .puzzle
                    .cell_clues
                    .iter()
                    .any(|cl| matches!(cl, CellClue::Area { .. })))
    }

    pub(crate) fn propagate_area_domains(&mut self) -> Result<bool, ()> {
        let nc = self.curr_comp_sz.len();
        if nc == 0 {
            return Ok(false);
        }
        let mut dom: Vec<Mask> = vec![0; nc];
        for ci in 0..nc {
            let sz = self.curr_comp_sz[ci];
            let (lo, hi) = if self.is_sealed(ci) {
                (sz, sz)
            } else {
                let lo = self.prop.curr_min_area[ci].max(sz).max(self.eff_min_area);
                let hi = self.prop.curr_max_area[ci].min(self.growth_potential(ci));
                (lo, hi)
            };
            let (lo, hi) = match self.curr_target_area[ci] {
                Some(t) => (lo.max(t), hi.min(t)),
                None => (lo, hi),
            };
            dom[ci] = range_mask(lo, hi);
            if dom[ci] == 0 {
                return Err(());
            }
        }

        // Neighbouring components over Unknown and over Cut edges.
        let mut open: Vec<Vec<(usize, EdgeId)>> = vec![Vec::new(); nc];
        let mut cut_nb: Vec<Vec<usize>> = vec![Vec::new(); nc];
        for e in 0..self.grid.num_edges() {
            let (c1, c2) = self.grid.edge_cells(e);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                continue;
            }
            let (a, b) = (self.curr_comp_id[c1], self.curr_comp_id[c2]);
            if a == b {
                continue;
            }
            match self.edges[e] {
                EdgeState::Unknown => {
                    open[a].push((b, e));
                    open[b].push((a, e));
                }
                EdgeState::Cut => {
                    cut_nb[a].push(b);
                    cut_nb[b].push(a);
                }
                EdgeState::Uncut => {}
            }
        }
        // Clue relations between distinct components.
        let mut lt: Vec<(usize, usize)> = Vec::new();
        let mut diff: Vec<(usize, usize, usize)> = Vec::new();
        let mut same: Vec<(usize, usize)> = Vec::new();
        for cl in &self.puzzle.edge_clues {
            let (c1, c2) = self.grid.edge_cells(cl.edge);
            if !self.grid.cell_exists[c1] || !self.grid.cell_exists[c2] {
                continue;
            }
            let (a, b) = (self.curr_comp_id[c1], self.curr_comp_id[c2]);
            if a == b {
                continue;
            }
            match cl.kind {
                EdgeClueKind::Inequality {
                    smaller_first: true,
                } => lt.push((a, b)),
                EdgeClueKind::Inequality {
                    smaller_first: false,
                } => lt.push((b, a)),
                EdgeClueKind::Diff { value } => diff.push((a, b, value)),
                EdgeClueKind::Gemini => same.push((a, b)),
                EdgeClueKind::Delta => {}
            }
        }
        // Pieces of one replica letter have one shape, hence one area.
        for (_, seeds) in &self.prop.replica_classes {
            let a = self.curr_comp_id[seeds[0]];
            for &c in &seeds[1..] {
                let b = self.curr_comp_id[c];
                if a != b {
                    same.push((a, b));
                }
            }
        }

        let size_sep = self.puzzle.rules.size_separation;
        let solitude = self.puzzle.rules.solitude && self.prop.comp_clue_cells.len() == nc;
        let mut changed = true;
        while changed {
            changed = false;
            let mut narrow = |dom: &mut Vec<Mask>, ci: usize, m: Mask| -> Result<(), ()> {
                let nm = dom[ci] & m;
                if nm == 0 {
                    return Err(());
                }
                if nm != dom[ci] {
                    dom[ci] = nm;
                    changed = true;
                }
                Ok(())
            };
            if size_sep {
                for ci in 0..nc {
                    if dom[ci].count_ones() == 1 {
                        let bit = dom[ci];
                        for &cj in &cut_nb[ci] {
                            narrow(&mut dom, cj, !bit)?;
                        }
                    }
                }
            }
            for &(s, l) in &lt {
                // area(s) < area(l)
                let below_max_l =
                    range_mask(1, (127 - dom[l].leading_zeros() as usize).saturating_sub(1));
                let above_min_s = range_mask(dom[s].trailing_zeros() as usize + 1, MAX_AREA);
                narrow(&mut dom, s, below_max_l)?;
                narrow(&mut dom, l, above_min_s)?;
            }
            for &(a, b, d) in &diff {
                let (ma, mb) = (dom[a], dom[b]);
                narrow(&mut dom, a, shift_both(mb, d))?;
                narrow(&mut dom, b, shift_both(ma, d))?;
            }
            for &(a, b) in &same {
                let m = dom[a] & dom[b];
                narrow(&mut dom, a, m)?;
                narrow(&mut dom, b, m)?;
            }
            // Reach: per area v, groups of v-compatible components over
            // Unknown edges must hold at least v cells.
            let all: Mask = dom.iter().fold(0, |acc, &m| acc | m);
            let mut group = vec![usize::MAX; nc];
            let mut stack = Vec::new();
            let mut bits = all;
            while bits != 0 {
                let v = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let vbit: Mask = 1 << v;
                group.fill(usize::MAX);
                for start in 0..nc {
                    if dom[start] & vbit == 0 || group[start] != usize::MAX {
                        continue;
                    }
                    let mut members = vec![start];
                    group[start] = start;
                    stack.push(start);
                    let mut total = 0usize;
                    while let Some(ci) = stack.pop() {
                        total += self.curr_comp_sz[ci];
                        for &(cj, _) in &open[ci] {
                            if dom[cj] & vbit != 0 && group[cj] == usize::MAX {
                                group[cj] = start;
                                members.push(cj);
                                stack.push(cj);
                            }
                        }
                    }
                    // Solitude: every piece holds one clue, so a piece of area
                    // v needs a clued component allowing v, and the clues
                    // that need v are separate pieces of v cells each.
                    let (clued, need_v) = if solitude {
                        let clued = members.iter().any(|&ci| self.prop.comp_clue_cells[ci] > 0);
                        let need_v = members
                            .iter()
                            .filter(|&&ci| self.prop.comp_clue_cells[ci] > 0 && dom[ci] == vbit)
                            .count();
                        (clued, need_v)
                    } else {
                        (true, 0)
                    };
                    if need_v * v > total {
                        return Err(());
                    }
                    if total < v || !clued {
                        for &ci in &members {
                            narrow(&mut dom, ci, !vbit)?;
                        }
                    }
                }
            }
            if solitude {
                self.narrow_by_clue_distance(&mut dom, &open, all, &mut changed)?;
            }
        }

        let mut ef = EdgeForcer::new();
        for ci in 0..nc {
            for &(cj, e) in &open[ci] {
                if cj < ci {
                    continue;
                }
                if dom[ci] & dom[cj] == 0 {
                    ef.force_cut(e);
                } else if size_sep && dom[ci] == dom[cj] && dom[ci].count_ones() == 1 {
                    let v = dom[ci].trailing_zeros() as usize;
                    if self.curr_comp_sz[ci] + self.curr_comp_sz[cj] > v {
                        return Err(());
                    }
                    ef.force_uncut(e);
                }
            }
        }
        // A component that needs area v and whose v-group holds exactly v
        // cells is that whole group.
        let mut in_group = vec![false; nc];
        for ci in 0..nc {
            if dom[ci].count_ones() != 1 || self.is_sealed(ci) {
                continue;
            }
            let v = dom[ci].trailing_zeros() as usize;
            let vbit: Mask = 1 << v;
            in_group.fill(false);
            in_group[ci] = true;
            let mut members = vec![ci];
            let mut i = 0;
            let mut total = 0usize;
            while i < members.len() {
                let cur = members[i];
                i += 1;
                total += self.curr_comp_sz[cur];
                for &(cj, _) in &open[cur] {
                    if dom[cj] & vbit != 0 && !in_group[cj] {
                        in_group[cj] = true;
                        members.push(cj);
                    }
                }
            }
            if total == v {
                for &m in &members {
                    for &(cj, e) in &open[m] {
                        if in_group[cj] {
                            ef.force_uncut(e);
                        } else {
                            ef.force_cut(e);
                        }
                    }
                }
            }
        }
        ef.apply(self)
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::test_helpers::make_solver;
    use crate::types::*;

    #[test]
    fn size_separation_rules_out_a_known_neighbour_area() {
        // a1 is a monomino, so a2 cannot be one: it must join a3. (Older
        // propagators find this too; this checks the domains agree.)
        let mut s = make_solver(
            "\
size separation
maximum 2
+---+---+---+
| 1 . _ . _ |
+---+---+---+
",
        );
        s.total_cells = s.grid.total_existing_cells();
        s.compute_area_bounds();
        assert!(s.propagate().is_ok());
        assert_eq!(s.edges[s.grid.v_edge(0, 1)], EdgeState::Uncut);
    }

    #[test]
    fn gemini_areas_agree_across_a_class() {
        // a1 is a monomino; a2 and then a3 are too, through two gemini
        // edges, so a3 cannot join a4.
        let mut s = make_solver(
            "\
+---+---+---+---+
| 1 g _ g _ . _ |
+---+---+---+---+
",
        );
        s.total_cells = s.grid.total_existing_cells();
        s.compute_area_bounds();
        assert!(s.propagate().is_ok());
        assert_eq!(s.edges[s.grid.v_edge(0, 2)], EdgeState::Cut);
    }
}
