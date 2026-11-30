use super::{Snapshot, Solver};
use crate::types::*;

/// Collects forced edge assignments (cut/uncut) and applies them in batch.
/// Replaces the repeated pattern of local `Vec<EdgeId>` / `Vec<(EdgeId, EdgeState)>`
/// creation, population, and manual apply loops.
pub(crate) struct EdgeForcer {
    edges: Vec<(EdgeId, EdgeState)>,
}

impl EdgeForcer {
    pub(crate) fn new() -> Self {
        Self { edges: Vec::new() }
    }

    pub(crate) fn force_cut(&mut self, e: EdgeId) {
        self.edges.push((e, EdgeState::Cut));
    }

    pub(crate) fn force_uncut(&mut self, e: EdgeId) {
        self.edges.push((e, EdgeState::Uncut));
    }

    pub(crate) fn force(&mut self, e: EdgeId, s: EdgeState) {
        self.edges.push((e, s));
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    #[expect(unused)]
    pub(crate) fn has_cuts(&self) -> bool {
        self.edges.iter().any(|&(_, s)| s == EdgeState::Cut)
    }

    /// Apply all collected forced edges to the solver, then clear the buffer.
    /// Returns Ok(progress) or Err(()) on contradiction.
    pub(crate) fn apply(&mut self, solver: &mut Solver) -> Result<bool, ()> {
        let progress = solver.apply_forced_edges(&self.edges)?;
        self.edges.clear();
        Ok(progress)
    }
}

impl Solver {
    pub(crate) fn set_edge(&mut self, e: EdgeId, s: EdgeState) -> bool {
        if self.edges[e] == s {
            return true;
        }
        if self.edges[e] != EdgeState::Unknown {
            return false;
        }
        // Debug: detect when we're forcing an edge to a value that contradicts
        // the known correct solution while still on the solution path.
        if !self.debug_known_solution.is_empty()
            && e < self.debug_known_solution.len()
            && self.debug_current_prop != "branch"
            && self.debug_current_prop != "probe_try"
        {
            let known = self.debug_known_solution[e];
            if known != EdgeState::Unknown && known != s {
                // Check if all currently-set edges are consistent with known solution.
                // If yes, this set_edge is the first kill of the solution path.
                if self.on_solution_path() {
                    let (c1, c2) = self.grid.edge_cells(e);
                    tracing::warn!(
                        prop = self.debug_current_prop,
                        edge = e,
                        cell_from = ?self.grid.cell_pos(c1),
                        cell_to = ?self.grid.cell_pos(c2),
                        forced = ?s,
                        known = ?known,
                        depth = self.search_depth,
                        probing = self.in_probing,
                        unknown = self.curr_unknown,
                        "SOLUTION_KILL"
                    );
                }
            }
        }
        self.edges[e] = s;
        self.curr_unknown -= 1;
        if s == EdgeState::Uncut {
            self.uncut_epoch += 1;
        }
        self.changed.push((e, EdgeState::Unknown));
        tracing::trace!(
            edge = e,
            state = ?s,
            prop = self.debug_current_prop,
            depth = self.search_depth,
            unk = self.curr_unknown,
            "set_edge"
        );
        true
    }

    pub(crate) fn apply_forced_edges(
        &mut self,
        forced: &[(EdgeId, EdgeState)],
    ) -> Result<bool, ()> {
        let mut progress = false;
        for &(e, state) in forced {
            if self.edges[e] == EdgeState::Unknown {
                if !self.set_edge(e, state) {
                    return Err(());
                }
                progress = true;
            }
        }
        Ok(progress)
    }

    pub(crate) fn set_edges_from_pieces(
        &mut self,
        pieces: &[crate::types::Piece],
        cell_to_piece: &[usize],
    ) {
        let grid = &self.grid;
        // Collect edges to set first, then apply (avoids borrow conflict with set_edge).
        let mut to_set: Vec<(EdgeId, EdgeState)> = Vec::new();
        for piece in pieces {
            for &cid in &piece.cells {
                for eid in grid.cell_edges(cid).into_iter().flatten() {
                    let (c1, c2) = grid.edge_cells(eid);
                    let other = if c1 == cid { c2 } else { c1 };
                    let state =
                        if !grid.cell_exists[other] || cell_to_piece[other] != cell_to_piece[cid] {
                            EdgeState::Cut
                        } else {
                            EdgeState::Uncut
                        };
                    to_set.push((eid, state));
                }
            }
        }
        let prev_prop = self.debug_begin_candidate(&to_set);
        for (eid, state) in to_set {
            self.set_edge(eid, state);
        }
        self.debug_current_prop = prev_prop;
    }

    pub(crate) fn restore(&mut self, snap: Snapshot) {
        self.debug_off_path = snap.debug_off_path;
        // Undoing any edge (even a Cut, which may have sealed a component)
        // invalidates components built since the snapshot.
        if self.changed.len() > snap.edges {
            self.uncut_epoch += 1;
        }
        while self.changed.len() > snap.edges {
            let (e, old_state) = self.changed.pop().unwrap();
            if self.edges[e] != EdgeState::Unknown && old_state == EdgeState::Unknown {
                self.curr_unknown += 1;
            }
            self.edges[e] = old_state;
        }
        // Remove pairs added after the snapshot by popping from the Vec
        // and removing from the HashSet (O(1) per element).
        while self.pair_branch.diffs.len() > snap.diffs {
            let pair = self.pair_branch.diffs.pop().unwrap();
            self.pair_branch.diff_set.remove(&pair);
        }
    }

    /// Debug bookkeeping before trying a candidate assignment: it is a
    /// decision, not a deduction, so label it "branch"; and if it disagrees
    /// with the known solution, nothing below it is on the solution path.
    /// Returns the previous label; `restore` resets `debug_off_path`.
    pub(crate) fn debug_begin_candidate(&mut self, assign: &[(EdgeId, EdgeState)]) -> &'static str {
        if !self.debug_known_solution.is_empty()
            && assign.iter().any(|&(e, s)| {
                let k = self.debug_known_solution[e];
                k != EdgeState::Unknown && k != s
            })
        {
            self.debug_off_path = true;
        }
        std::mem::replace(&mut self.debug_current_prop, "branch")
    }

    /// Run `setup` to modify edge state. If setup returns true, propagate.
    /// Always restores state afterward. Returns true if setup succeeded AND propagation succeeded.
    ///
    /// This encapsulates the repeated `snapshot → set edges → propagate → restore` pattern.
    pub(crate) fn probe(&mut self, setup: impl FnOnce(&mut Self) -> bool) -> bool {
        let snap = self.snapshot();
        self.debug_current_prop = "probe_try";
        let ok = setup(self) && self.propagate().is_ok();
        self.restore(snap);
        self.debug_current_prop = "probe";
        ok
    }

    /// Whether the component data (`curr_comp_id`, `comp_cells`,
    /// `growth_edges`, ...) still describes the current Uncut edges.
    /// Extra Cut edges since the build only make the data conservative.
    #[inline]
    pub(crate) fn comps_fresh(&self) -> bool {
        self.prop.comp_epoch == self.uncut_epoch
    }

    // Component sealed/growing helpers (reads can_grow_buf directly)

    #[inline]
    pub(crate) fn is_sealed(&self, ci: usize) -> bool {
        ci < self.can_grow_buf.len() && !self.can_grow_buf[ci]
    }

    #[inline]
    pub(crate) fn is_growing(&self, ci: usize) -> bool {
        ci < self.can_grow_buf.len() && self.can_grow_buf[ci]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::test_helpers::make_solver;

    #[test]
    fn set_edge_and_restore() {
        let mut s = make_solver(
            "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
",
        );
        let e = s.grid.v_edge(0, 0);
        assert_eq!(s.edges[e], EdgeState::Unknown);

        // Set to Cut
        assert!(s.set_edge(e, EdgeState::Cut));
        assert_eq!(s.edges[e], EdgeState::Cut);
        let snap = s.snapshot();

        // Set another edge
        let e2 = s.grid.h_edge(0, 0);
        let _ = s.set_edge(e2, EdgeState::Uncut);
        assert_eq!(s.edges[e2], EdgeState::Uncut);

        // Restore to before e2
        s.restore(snap);
        assert_eq!(s.edges[e], EdgeState::Cut);
        assert_eq!(s.edges[e2], EdgeState::Unknown);
    }

    #[test]
    fn set_edge_idempotent() {
        let mut s = make_solver(
            "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
",
        );
        let e = s.grid.v_edge(0, 0);
        s.edges[e] = EdgeState::Cut;
        // Setting same state returns true without pushing to changed
        let snap = s.snapshot();
        assert!(s.set_edge(e, EdgeState::Cut));
        assert_eq!(s.changed.len(), snap.edges);
    }

    #[test]
    fn set_edge_conflict_returns_false() {
        let mut s = make_solver(
            "\
+---+---+
| _ . _ |
+ . + . +
| _ . _ |
+---+---+
",
        );
        let e = s.grid.v_edge(0, 0);
        s.edges[e] = EdgeState::Cut;
        // Trying to set to Uncut when already Cut should fail
        assert!(!s.set_edge(e, EdgeState::Uncut));
    }
}
