//! `sectioned N` for the SAT backend, encoded up front.
//!
//! Every cell carries two binary labels, one for its piece and one for its
//! section: cells linked by an uncut edge or a crossbridge share the piece
//! label, and those of the same kind also the section label. A cell whose
//! label is its own index is the root of its piece (section). Every cell but
//! a piece root has a parent of lower rank across such a link, inside its
//! own section unless it is a section root; so each label class is a tree
//! that reaches the one cell named by the label, and each piece and each
//! section has exactly one root. A unary counter in every cell sums the
//! section roots of its subtree, and the piece root's counter is N.
//!
//! Any solution admits such labels: take a spanning tree of the sections of
//! each piece, and root every section at the cell where its link to its
//! parent section ends.

use super::sat::Sat;
use super::sat_match::sat_rank_greater;
use super::Solver;

impl Solver {
    pub(super) fn sat_section_count_clauses(&self, sat: &mut Sat) {
        let Some(want) = self.puzzle.rules.sectioned else {
            return;
        };
        if want == 0 {
            return;
        }
        let n = self.grid.num_cells();
        let cells: Vec<usize> = (0..n).filter(|&c| self.grid.cell_exists[c]).collect();
        let bits = (usize::BITS - n.leading_zeros()) as usize;
        let fresh =
            |sat: &mut Sat, k: usize| -> Vec<i32> { (0..k).map(|_| sat.new_var()).collect() };
        let (mut piece, mut section, mut rank) = (
            vec![Vec::new(); n],
            vec![Vec::new(); n],
            vec![Vec::new(); n],
        );
        for &c in &cells {
            piece[c] = fresh(sat, bits);
            section[c] = fresh(sat, bits);
            rank[c] = fresh(sat, bits);
        }
        // Links: (a, b, the literal that the link holds, 0 if always).
        let mut links: Vec<(usize, usize, i32)> = Vec::new();
        for &e in &sat.real {
            let (a, b) = self.grid.edge_cells(e);
            links.push((a, b, sat.lit(e, false)));
        }
        for &(a, b) in &self.bridges {
            links.push((a, b, 0));
        }
        let etched = |c: usize| self.puzzle.is_etched(c);
        let equal = |sat: &mut Sat, u: i32, x: &[i32], y: &[i32]| {
            for (&x, &y) in x.iter().zip(y) {
                for (p, q) in [(x, y), (y, x)] {
                    if u == 0 {
                        sat.solver.add_clause([-p, q]);
                    } else {
                        sat.solver.add_clause([-u, -p, q]);
                    }
                }
            }
        };
        for &(a, b, u) in &links {
            equal(sat, u, &piece[a], &piece[b]);
            if etched(a) == etched(b) {
                equal(sat, u, &section[a], &section[b]);
            }
        }
        // Roots: the label is the cell's own index.
        let own = |sat: &mut Sat, v: &[i32], c: usize| -> i32 {
            let r = sat.new_var();
            let lits: Vec<i32> = (0..bits)
                .map(|i| if c >> i & 1 == 1 { v[i] } else { -v[i] })
                .collect();
            for &l in &lits {
                sat.solver.add_clause([-r, l]);
            }
            sat.solver.add_clause(lits.iter().map(|&l| -l).chain([r]));
            r
        };
        // The piece root is the piece's first cell: no label exceeds the
        // cell's own index.
        for &c in &cells {
            at_most(sat, &piece[c], c);
        }
        let mut proot = vec![0; n];
        let mut sroot = vec![0; n];
        for &c in &cells {
            proot[c] = own(sat, &piece[c], c);
            sroot[c] = own(sat, &section[c], c);
            sat.solver.add_clause([-proot[c], sroot[c]]);
        }
        // Parents: children[c] lists (child, the child's parent variable).
        let mut children: Vec<Vec<(usize, i32)>> = vec![Vec::new(); n];
        for &c in &cells {
            let mut pars = Vec::new();
            for &(a, b, u) in &links {
                let o = if a == c {
                    b
                } else if b == c {
                    a
                } else {
                    continue;
                };
                let p = sat.new_var();
                if u != 0 {
                    sat.solver.add_clause([-p, u]);
                }
                if etched(o) != etched(c) {
                    sat.solver.add_clause([-p, sroot[c]]);
                }
                sat_rank_greater(sat, p, &rank[c], &rank[o]);
                sat.solver.add_clause([-p, -proot[c]]);
                children[o].push((c, p));
                pars.push(p);
            }
            for (i, &p) in pars.iter().enumerate() {
                for &q in &pars[i + 1..] {
                    sat.solver.add_clause([-p, -q]);
                }
            }
            sat.solver
                .add_clause(pars.iter().copied().chain([proot[c]]));
        }
        // Subtree counts of section roots, capped at `want`.
        let count: Vec<Vec<i32>> = (0..n)
            .map(|c| {
                if self.grid.cell_exists[c] {
                    fresh(sat, want)
                } else {
                    Vec::new()
                }
            })
            .collect();
        for &c in &cells {
            let mut sum = vec![sroot[c]];
            for &(o, p) in &children[c] {
                let term: Vec<i32> = count[o]
                    .iter()
                    .map(|&s| {
                        let w = sat.new_var();
                        sat.solver.add_clause([-w, p]);
                        sat.solver.add_clause([-w, s]);
                        sat.solver.add_clause([-p, -s, w]);
                        w
                    })
                    .collect();
                sum = unary_add(sat, &sum, &term, want);
            }
            for (t, &s) in count[c].iter().enumerate() {
                match sum.get(t) {
                    Some(&r) => {
                        sat.solver.add_clause([-s, r]);
                        sat.solver.add_clause([s, -r]);
                    }
                    None => sat.solver.add_clause([-s]),
                }
            }
            sat.solver.add_clause([-proot[c], count[c][want - 1]]);
        }
        if want >= 2 {
            self.sat_sections_touch(sat, &links);
        }
        tracing::info!(sections = want, "sat sectioned: counting encoding");
    }
}

impl Solver {
    /// With two sections or more, every section borders one of the other
    /// kind in its piece: each cell has an uncut link to a cell of the
    /// other kind, or a parent of its own kind and lower rank across an
    /// uncut link, so a chain of parents reaches such a border. Implied by
    /// the count, but not found from it.
    fn sat_sections_touch(&self, sat: &mut Sat, links: &[(usize, usize, i32)]) {
        let n = self.grid.num_cells();
        let etched = |c: usize| self.puzzle.is_etched(c);
        let bits = (usize::BITS - n.leading_zeros()) as usize;
        let rank: Vec<Vec<i32>> = (0..n)
            .map(|c| {
                if self.grid.cell_exists[c] {
                    (0..bits).map(|_| sat.new_var()).collect()
                } else {
                    Vec::new()
                }
            })
            .collect();
        let mut options: Vec<Vec<i32>> = vec![Vec::new(); n];
        for &(a, b, u) in links {
            if etched(a) != etched(b) {
                // A border: the link itself (always there for a bridge).
                if u == 0 {
                    options[a].push(0);
                    options[b].push(0);
                } else {
                    options[a].push(u);
                    options[b].push(u);
                }
                continue;
            }
            for (c, o) in [(a, b), (b, a)] {
                let p = sat.new_var();
                if u != 0 {
                    sat.solver.add_clause([-p, u]);
                }
                sat_rank_greater(sat, p, &rank[c], &rank[o]);
                options[c].push(p);
            }
        }
        for c in (0..n).filter(|&c| self.grid.cell_exists[c]) {
            if !options[c].contains(&0) {
                sat.solver.add_clause(options[c].clone());
            }
        }
    }
}

/// The binary number `v` (lowest bit first) is at most `k`.
fn at_most(sat: &mut Sat, v: &[i32], k: usize) {
    // Larger means: at some 0 bit of k a 1, with all higher bits as in k.
    for i in 0..v.len() {
        if k >> i & 1 == 1 {
            continue;
        }
        let mut cl = vec![-v[i]];
        for (j, &x) in v.iter().enumerate().skip(i + 1) {
            cl.push(if k >> j & 1 == 1 { -x } else { x });
        }
        sat.solver.add_clause(cl);
    }
}

/// The unary sum of `a` and `b` (`v[k]`: at least k + 1), which must not
/// exceed `cap`.
fn unary_add(sat: &mut Sat, a: &[i32], b: &[i32], cap: usize) -> Vec<i32> {
    let (p, q) = (a.len(), b.len());
    let m = (p + q).min(cap);
    let r: Vec<i32> = (0..m).map(|_| sat.new_var()).collect();
    for i in 0..=p {
        for j in 0..=q {
            // At least i of a and j of b: at least i + j.
            if i + j > 0 {
                let mut cl: Vec<i32> = Vec::new();
                if i > 0 {
                    cl.push(-a[i - 1]);
                }
                if j > 0 {
                    cl.push(-b[j - 1]);
                }
                if i + j <= m {
                    cl.push(r[i + j - 1]);
                }
                sat.solver.add_clause(cl);
            }
            // At most i of a and j of b: at most i + j.
            if i + j < m {
                let mut cl: Vec<i32> = vec![-r[i + j]];
                if i < p {
                    cl.push(a[i]);
                }
                if j < q {
                    cl.push(b[j]);
                }
                sat.solver.add_clause(cl);
            }
        }
    }
    r
}
