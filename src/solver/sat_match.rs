//! Congruence of all pieces for the SAT backend (match with a fixed area).
//!
//! With k pieces of a known area, every cell gets one of k labels, tied to
//! the edge variables (an edge is Cut exactly when its cells' labels
//! differ). Label 0 is the piece of the first cell and serves as the
//! template; every other label is the image of the template under a rigid
//! motion chosen by the solver, built in three cheap stages over an L x L
//! box (L the larger grid side): one of 8 orientations, then a row shift,
//! then a column shift, each a one-hot choice. The pieces then match by
//! construction, instead of being checked on finished models only, which
//! cannot cope with large pieces. The template is kept connected by a
//! rooted spanning tree, and parts of the region sealed off by one or two
//! cells and too small for a piece force their pieces through those cells
//! (the bottleneck arguments the solver would otherwise rediscover slowly).

use super::sat::Sat;
use super::Solver;

/// More labels than this make the encoding too large to pay off.
const MAX_LABELS: usize = 12;

impl Solver {
    pub(super) fn sat_match_clauses(&self, sat: &mut Sat) {
        if !self.puzzle.rules.match_all || self.eff_min_area != self.eff_max_area {
            return;
        }
        let area = self.eff_min_area;
        if area < 2 || !self.total_cells.is_multiple_of(area) {
            return;
        }
        let k = self.total_cells / area;
        if !(2..=MAX_LABELS).contains(&k) {
            return;
        }
        let (rows, cols) = (self.grid.rows, self.grid.cols);
        let l = rows.max(cols);
        let n = self.grid.num_cells();
        let cells: Vec<usize> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        let exists = |r: isize, c: isize| -> Option<usize> {
            if r < 0 || c < 0 || r as usize >= rows || c as usize >= cols {
                return None;
            }
            let id = self.grid.cell_id(r as usize, c as usize);
            self.grid.cell_exists[id].then_some(id)
        };
        tracing::info!(labels = k, area, "sat match: rigid motion encoding");
        let li = l as isize;
        let orient = |o: usize, r: isize, c: isize| -> (isize, isize) {
            let (r, c) = if o & 4 != 0 { (r, li - 1 - c) } else { (r, c) };
            match o & 3 {
                0 => (r, c),
                1 => (c, li - 1 - r),
                2 => (li - 1 - r, li - 1 - c),
                _ => (li - 1 - c, r),
            }
        };

        // Labels: x[i][c], exactly one per existing cell.
        let mut x = vec![vec![0i32; n]; k];
        for xi in x.iter_mut() {
            for &c in &cells {
                xi[c] = sat.new_var();
            }
        }
        for &c in &cells {
            sat.solver.add_clause((0..k).map(|i| x[i][c]));
            for i in 0..k {
                for j in i + 1..k {
                    sat.solver.add_clause([-x[i][c], -x[j][c]]);
                }
            }
        }
        // Edges: Cut exactly when the labels differ.
        for &e in &sat.real.clone() {
            let (a, b) = self.grid.edge_cells(e);
            let cut = sat.lit(e, true);
            for xi in &x {
                sat.solver.add_clause([-xi[a], -xi[b], -cut]);
                sat.solver.add_clause([cut, -xi[a], xi[b]]);
                sat.solver.add_clause([cut, xi[a], -xi[b]]);
            }
        }
        // Label 0 holds the first cell and `area` cells; label i > 0 first
        // appears (in reading order) after label i - 1 does.
        sat.solver.add_clause([x[0][cells[0]]]);
        for xi in &x {
            let lits: Vec<i32> = cells.iter().map(|&c| xi[c]).collect();
            sat.cardinality(&lits, area, area, false);
        }
        let mut seen_prev: Vec<i32> = Vec::new();
        for (i, xi) in x.iter().enumerate() {
            // seen[t]: label i appears among cells[..=t].
            let mut seen = Vec::with_capacity(cells.len());
            for (t, &c) in cells.iter().enumerate() {
                let s = sat.new_var();
                sat.solver.add_clause([-xi[c], s]);
                if t > 0 {
                    let p: i32 = seen[t - 1];
                    sat.solver.add_clause([-p, s]);
                    sat.solver.add_clause([-s, p, xi[c]]);
                } else {
                    sat.solver.add_clause([-s, xi[c]]);
                }
                if i > 0 {
                    if t == 0 {
                        sat.solver.add_clause([-xi[c]]);
                    } else {
                        sat.solver.add_clause([-xi[c], seen_prev[t - 1]]);
                    }
                }
                seen.push(s);
            }
            seen_prev = seen;
        }

        // A piece meeting a part sealed off by a vertex separator of one
        // or two cells, too small to hold the piece, holds a separator cell.
        let mut sealed = 0usize;
        for (sep, part) in self.small_sealed_parts(area) {
            for xi in &x {
                for &c in &part {
                    let mut cl = vec![-xi[c]];
                    cl.extend(sep.iter().map(|&s| xi[s]));
                    sat.solver.add_clause(cl);
                }
            }
            sealed += 1;
        }
        tracing::debug!(sealed, "sat match: sealed parts");

        // Label 0 is connected: every cell but the first has a label-0
        // neighbour of lower rank as its parent. The other labels are rigid
        // images of it, hence connected too.
        let bits = (usize::BITS - area.leading_zeros()) as usize;
        let rank: Vec<Vec<i32>> = (0..n)
            .map(|c| {
                if self.grid.cell_exists[c] {
                    (0..bits).map(|_| sat.new_var()).collect()
                } else {
                    Vec::new()
                }
            })
            .collect();
        for &rb in &rank[cells[0]] {
            sat.solver.add_clause([-rb]);
        }
        for &c in &cells[1..] {
            let mut parent = vec![-x[0][c]];
            for e in self.grid.cell_edges(c).into_iter().flatten() {
                if sat.var[e] == 0 {
                    continue;
                }
                let (a, b) = self.grid.edge_cells(e);
                let o = if a == c { b } else { a };
                let p = sat.new_var();
                parent.push(p);
                sat.solver.add_clause([-p, x[0][o]]);
                // p => rank[c] > rank[o], compared from the lowest bit up:
                // gt_b says the bits up to b compare greater.
                let mut prev = 0;
                for t in 0..bits {
                    let (rc, ro) = (rank[c][t], rank[o][t]);
                    let gt = if t + 1 == bits { p } else { sat.new_var() };
                    if t == 0 {
                        sat.solver.add_clause([-gt, rc]);
                        sat.solver.add_clause([-gt, -ro]);
                    } else {
                        sat.solver.add_clause([-gt, rc, -ro]);
                        sat.solver.add_clause([-gt, rc, prev]);
                        sat.solver.add_clause([-gt, -ro, prev]);
                    }
                    prev = gt;
                }
            }
            sat.solver.add_clause(parent);
        }

        // Constant false for template cells outside the grid.
        let f = sat.new_var();
        sat.solver.add_clause([-f]);
        // Template over the L x L box.
        let p: Vec<i32> = (0..l * l)
            .map(|u| exists((u / l) as isize, (u % l) as isize).map_or(f, |c| x[0][c]))
            .collect();
        let shifts: Vec<isize> = (-(li - 1)..li).collect();
        for xi in x.iter().skip(1) {
            // Orientation: q[O(u)] = p[u].
            let q: Vec<i32> = (0..l * l).map(|_| sat.new_var()).collect();
            let sel_o = one_hot(sat, 8);
            for (o, &s) in sel_o.iter().enumerate() {
                for u in 0..l * l {
                    let (r, c) = orient(o, (u / l) as isize, (u % l) as isize);
                    let v = r as usize * l + c as usize;
                    sat.solver.add_clause([-s, -q[v], p[u]]);
                    sat.solver.add_clause([-s, q[v], -p[u]]);
                }
            }
            // Row shift: rs[(a, b)] = q[(a - dy, b)] for a < rows.
            let rs: Vec<i32> = (0..rows * l).map(|_| sat.new_var()).collect();
            let sel_dy = one_hot(sat, shifts.len());
            for (&dy, &s) in shifts.iter().zip(&sel_dy) {
                for a in 0..rows as isize {
                    for b in 0..l {
                        let w = rs[a as usize * l + b];
                        let src = a - dy;
                        if (0..li).contains(&src) {
                            let v = q[src as usize * l + b];
                            sat.solver.add_clause([-s, -w, v]);
                            sat.solver.add_clause([-s, w, -v]);
                        } else {
                            sat.solver.add_clause([-s, -w]);
                        }
                    }
                }
                // Template rows shifted off the grid hold nothing.
                for src in 0..li {
                    if !(0..rows as isize).contains(&(src + dy)) {
                        for b in 0..l {
                            sat.solver.add_clause([-s, -q[src as usize * l + b]]);
                        }
                    }
                }
            }
            // Column shift: x[(a, b)] = rs[(a, b - dx)].
            let sel_dx = one_hot(sat, shifts.len());
            for (&dx, &s) in shifts.iter().zip(&sel_dx) {
                for a in 0..rows as isize {
                    for b in 0..cols as isize {
                        if let Some(c) = exists(a, b) {
                            let src = b - dx;
                            if (0..li).contains(&src) {
                                let v = rs[a as usize * l + src as usize];
                                sat.solver.add_clause([-s, -xi[c], v]);
                                sat.solver.add_clause([-s, xi[c], -v]);
                            } else {
                                sat.solver.add_clause([-s, -xi[c]]);
                            }
                        }
                    }
                    // Template cells landing off the grid or on a missing
                    // cell hold nothing.
                    for src in 0..li {
                        if exists(a, src + dx).is_none() {
                            sat.solver
                                .add_clause([-s, -rs[a as usize * l + src as usize]]);
                        }
                    }
                }
            }
        }
    }
}

impl Solver {
    /// Parts of the region cut off by removing one or two cells, with fewer
    /// than `area` cells: (the removed cells next to the part, the part).
    /// Cells connect across edges that are not Cut. Each part is listed once.
    fn small_sealed_parts(&self, area: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
        let n = self.grid.num_cells();
        let mut adj = vec![Vec::new(); n];
        for e in 0..self.grid.num_edges() {
            let (a, b) = self.grid.edge_cells(e);
            if self.grid.cell_exists[a]
                && self.grid.cell_exists[b]
                && self.edges[e] != crate::types::EdgeState::Cut
            {
                adj[a].push(b);
                adj[b].push(a);
            }
        }
        let cells: Vec<usize> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        let mut seen_parts = std::collections::HashSet::new();
        let mut out = Vec::new();
        let mut mark = vec![usize::MAX; n];
        let mut stamp = 0;
        let mut removed = vec![false; n];
        let mut explore = |sep: &[usize], removed: &[bool], out: &mut Vec<_>| {
            stamp += 1;
            let mut parts: Vec<Vec<usize>> = Vec::new();
            for &start in &cells {
                if removed[start] || mark[start] == stamp {
                    continue;
                }
                mark[start] = stamp;
                let mut part = vec![start];
                let mut i = 0;
                while i < part.len() {
                    for &o in &adj[part[i]] {
                        if !removed[o] && mark[o] != stamp {
                            mark[o] = stamp;
                            part.push(o);
                        }
                    }
                    i += 1;
                }
                parts.push(part);
            }
            if parts.len() < 2 {
                return;
            }
            for mut part in parts {
                if part.len() >= area {
                    continue;
                }
                part.sort_unstable();
                if !seen_parts.insert(part.clone()) {
                    continue;
                }
                let touching: Vec<usize> = sep
                    .iter()
                    .copied()
                    .filter(|&s| adj[s].iter().any(|o| part.binary_search(o).is_ok()))
                    .collect();
                out.push((touching, part));
            }
        };
        for (i, &s1) in cells.iter().enumerate() {
            removed[s1] = true;
            explore(&[s1], &removed, &mut out);
            for &s2 in &cells[i + 1..] {
                removed[s2] = true;
                explore(&[s1, s2], &removed, &mut out);
                removed[s2] = false;
            }
            removed[s1] = false;
        }
        out
    }
}

/// `m` fresh variables, exactly one of them true.
fn one_hot(sat: &mut Sat, m: usize) -> Vec<i32> {
    let v: Vec<i32> = (0..m).map(|_| sat.new_var()).collect();
    sat.solver.add_clause(v.iter().copied());
    // Sequential at-most-one.
    let mut prev = 0;
    for (t, &vi) in v.iter().enumerate() {
        if t + 1 < m {
            let s = sat.new_var();
            sat.solver.add_clause([-vi, s]);
            if prev != 0 {
                sat.solver.add_clause([-prev, s]);
                sat.solver.add_clause([-prev, -vi]);
            }
            prev = s;
        } else if prev != 0 {
            sat.solver.add_clause([-prev, -vi]);
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::Parser;
    use crate::types::EdgeState;

    /// Solve `sample` with the SAT backend alone for pieces of `area`
    /// cells (a precision rule fixes the area, so the congruence encoding
    /// applies); returns the solution count and whether the first solution
    /// agrees with the one written in the file.
    fn fixed_area_sat(sample: &str, area: usize) -> (usize, bool) {
        let sample = std::fs::read_to_string(sample).unwrap();
        let text = format!("precision {area}\n{sample}");
        let mut p = Parser::new();
        p.parse(text.as_bytes()).unwrap();
        let known = p.parse_solution_edges().unwrap();
        let mut s = Solver::new(p.puzzle, p.grid);
        for e in p.pre_cut_edges {
            s.mark_pre_cut(e);
        }
        s.only_sat = true;
        let count = s.solve();
        let agrees = count >= 1
            && known
                .iter()
                .zip(s.get_first_edges())
                .all(|(k, f)| *k == EdgeState::Unknown || k == f);
        (count, agrees)
    }

    #[test]
    fn nine_congruent_pieces() {
        assert_eq!(fixed_area_sat("samples/54-match-watch.txt", 6), (1, true));
    }

    #[test]
    fn two_congruent_pieces() {
        assert_eq!(fixed_area_sat("samples/42-rose-match21.txt", 21), (1, true));
    }

    #[test]
    fn no_five_congruent_pieces() {
        // 115 cells also split into 5 pieces of 23, but not congruently.
        assert_eq!(fixed_area_sat("samples/115-loopy-match.txt", 23).0, 0);
    }

    #[test]
    fn sealed_parts_behind_bridge() {
        // Two 2x2 blocks joined through c2: each block is sealed off by c2
        // alone, and with a2/b2 removed the corners become small parts too.
        let s = crate::solver::test_helpers::make_solver(
            "\
+---+---+---+
| _ . _ |   |
+ . + . +---+
| _ . _ |   |
+---+ . +---+
    | _ |
+---+ . +---+
| _ . _ |   |
+ . + . +---+
| _ . _ |   |
+---+---+---+
",
        );
        let parts = s.small_sealed_parts(5);
        let c = |r: usize, col: usize| s.grid.cell_id(r, col);
        let top: Vec<usize> = {
            let mut v = vec![c(0, 0), c(0, 1), c(1, 0), c(1, 1)];
            v.sort_unstable();
            v
        };
        assert!(parts.contains(&(vec![c(2, 1)], top)), "{parts:?}");
        assert!(parts.iter().all(|(_, part)| part.len() < 5));
    }
}
