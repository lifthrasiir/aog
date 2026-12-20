mod area;
mod area_domains;
mod bricky_loopy;
mod compass;
mod delta_gemini;
mod dual;
mod gemini;
pub(crate) mod ll;
mod loop_closure;
mod palisade;
mod placements;
mod rose;
mod shape;
mod watchtower;

use super::Solver;
use crate::types::*;
pub(crate) use placements::ClueTable;

/// State and reusable buffers used exclusively within the propagation subsystem.
#[derive(Clone)]
pub(crate) struct PropagationState {
    /// Whether any palisade cell clue is present (pre-computed once in new()).
    pub(crate) has_palisade_clue: bool,
    /// Pre-extracted diff clues: (edge_id, value). Consumed by `propagate_diff_clues`.
    pub(crate) diff_clues: Vec<(EdgeId, usize)>,
    /// When sum of distinct area values equals total_cells, all same-area cells
    /// must share a piece — enables grouped-area search path.
    pub(crate) same_area_groups: bool,
    /// Exact piece count deduced from rose window (None if undetermined or absent).
    pub(crate) exact_piece_count: Option<usize>,
    /// Per-component minimum area (updated each propagation round).
    pub(crate) curr_min_area: Vec<usize>,
    /// Per-component maximum area (updated each propagation round).
    pub(crate) curr_max_area: Vec<usize>,
    /// Growth edges per component (populated by build_components).
    pub(crate) growth_edges: Vec<Vec<EdgeId>>,
    /// Number of clue cells per component (populated by build_components, solitude only).
    pub(crate) comp_clue_cells: Vec<usize>,
    /// Rose symbol bitmask per component (reusable buffer, populated by build_components).
    pub(crate) comp_rose: Vec<u8>,
    /// Pre-computed indices into puzzle.cell_clues for compass clues with existing cells.
    pub(crate) compass_clue_indices: Vec<usize>,
    /// Reusable buffer for component traversal.
    pub(crate) comp_buf: Vec<usize>,
    /// `propagate_ll`: region of every cell, what each region holds, and
    /// the sides of the glass each cell touches.
    pub(crate) ll_region: Vec<usize>,
    pub(crate) ll_region_load: Vec<ll::RegionLoad>,
    /// Cells of `ll_region`, region by region.
    pub(crate) ll_region_cells: Vec<CellId>,
    pub(crate) ll_glass: Vec<u8>,
    /// Secondary reusable traversal buffer (ID mapping etc.).
    pub(crate) comp_buf2: Vec<usize>,
    /// Precomputed list of growing component indices (populated by build_components).
    pub(crate) growing_list: Vec<usize>,
    /// Precomputed list of sealed component indices (populated by build_components).
    pub(crate) sealed_list: Vec<usize>,
    /// `uncut_epoch` at the time components were last built.
    pub(crate) comp_epoch: u64,
    /// Classes of cells joined by gemini edges: their pieces are congruent.
    pub(crate) gemini_classes: Vec<Vec<CellId>>,
    /// Replica letters and the cells holding them (`replica_classes`).
    pub(crate) replica_classes: Vec<(u8, Vec<CellId>)>,
    /// Interior vertices and their allowed Cut patterns under boxy
    /// (`boxy_vertex_masks`).
    pub(crate) boxy_vertex_masks: Vec<(usize, usize, u16)>,
    /// Fixed polyominoes (normalized cells) by area, filled on demand.
    pub(crate) fixed_polyominoes: Vec<Vec<Vec<(i32, i32)>>>,
}

impl PropagationState {
    pub(crate) fn new(
        has_palisade_clue: bool,
        diff_clues: Vec<(EdgeId, usize)>,
        same_area_groups: bool,
        exact_piece_count: Option<usize>,
        nc: usize,
    ) -> Self {
        Self {
            has_palisade_clue,
            diff_clues,
            same_area_groups,
            exact_piece_count,
            curr_min_area: Vec::new(),
            curr_max_area: Vec::new(),
            growth_edges: Vec::new(),
            comp_clue_cells: Vec::new(),
            comp_rose: Vec::new(),
            compass_clue_indices: Vec::new(),
            comp_buf: vec![usize::MAX; nc],
            ll_region: Vec::new(),
            ll_region_load: Vec::new(),
            ll_region_cells: Vec::new(),
            ll_glass: Vec::new(),
            comp_buf2: Vec::new(),
            growing_list: Vec::new(),
            sealed_list: Vec::new(),
            comp_epoch: u64::MAX,
            gemini_classes: Vec::new(),
            replica_classes: Vec::new(),
            boxy_vertex_masks: Vec::new(),
            fixed_polyominoes: Vec::new(),
        }
    }
}

impl Solver {
    /// Check if all currently-decided edges, and the DIFF pairs from
    /// branching, are consistent with the known solution.
    /// Used for debug tracing of false contradictions. This includes probe
    /// assignments, so a probe of the wrong value is never on the path.
    pub(crate) fn on_solution_path(&self) -> bool {
        if self.debug_known_solution.is_empty() || self.debug_off_path {
            return false;
        }
        let edges_ok = self.edges.iter().enumerate().all(|(i, &curr)| {
            if curr == EdgeState::Unknown {
                return true;
            }
            if i >= self.debug_known_solution.len() {
                return true;
            }
            let k = self.debug_known_solution[i];
            k == EdgeState::Unknown || curr == k
        });
        if !edges_ok {
            return false;
        }
        if self.pair_branch.diffs.is_empty() {
            return true;
        }
        // Pieces of the known solution, joined over its Uncut edges.
        let mut uf = crate::uf::ParityUF::new(self.grid.num_cells());
        for (e, &k) in self.debug_known_solution.iter().enumerate() {
            if k == EdgeState::Uncut {
                let (a, b) = self.grid.edge_cells(e);
                let _ = uf.union(a, b, 0);
            }
        }
        let same = |a: CellId, b: CellId| uf.find(a).0 == uf.find(b).0;
        self.pair_branch.diffs.iter().all(|&(a, b)| !same(a, b))
    }

    pub(crate) fn propagate(&mut self) -> Result<bool, ()> {
        let _prop_span = tracing::debug_span!(
            "propagate",
            depth = self.search_depth,
            probe = self.in_probing
        )
        .entered();

        loop {
            let mut progress = false;

            macro_rules! run_prop {
                ($name:literal, $cond:expr, $call:expr) => {
                    if $cond {
                        self.debug_current_prop = $name;
                        let r = $call;
                        if r.is_err() && self.on_solution_path() {
                            tracing::warn!(
                                prop = $name,
                                depth = self.search_depth,
                                probing = self.in_probing,
                                unknown = self.curr_unknown,
                                "FALSE_ERR"
                            );
                        }
                        let made = r?;
                        if made {
                            tracing::trace!(
                                prop = $name,
                                depth = self.search_depth,
                                unk = self.curr_unknown,
                                "propagator made progress"
                            );
                        }
                        progress |= made;
                    }
                };
            }

            run_prop!(
                "bricky_loopy",
                self.puzzle.rules.bricky || self.puzzle.rules.loopy || self.inner_loopy,
                self.propagate_bricky_loopy()
            );
            run_prop!(
                "boxy_vertices",
                !self.prop.boxy_vertex_masks.is_empty(),
                self.propagate_boxy_vertices()
            );
            run_prop!(
                "vertex_edge_parity",
                !self.puzzle.vertex_clues.is_empty(),
                self.propagate_vertex_edge_parity()
            );
            run_prop!(
                "loop_closure",
                !self.in_probing
                    && self.rose_bits_all != 0
                    && self.prop.exact_piece_count.is_some_and(|p| p >= 2),
                self.propagate_loop_closure()
            );
            run_prop!(
                "delta_gemini",
                !self.puzzle.edge_clues.is_empty(),
                self.propagate_delta_gemini_interaction()
            );
            run_prop!(
                "clue_placements",
                !self.clue_tables.is_empty(),
                self.propagate_clue_placements()
            );
            run_prop!("area_bounds", true, self.propagate_area_bounds());
            run_prop!(
                "area_domains",
                !self.in_probing && self.comps_fresh() && self.area_domains_apply(),
                self.propagate_area_domains()
            );
            // Propagators below read the components built by `area_bounds`.
            // They are skipped while stale: staleness means an Uncut edge was
            // set since the build, so this round made progress and repeats.
            run_prop!(
                "dual_conn",
                self.comps_fresh()
                    && self.rose_bits_all != 0
                    && self.prop.exact_piece_count.is_some_and(|p| p >= 2),
                self.propagate_dual_connectivity()
            );
            run_prop!("rose_parity", self.comps_fresh(), self.propagate_parity());
            run_prop!(
                "rose_sep",
                self.comps_fresh(),
                self.propagate_rose_separation()
            );
            run_prop!(
                "rose_phase3",
                self.comps_fresh(),
                self.propagate_rose_phase3()
            );
            run_prop!(
                "same_area_reach",
                self.comps_fresh() && self.prop.same_area_groups,
                self.propagate_same_area_reachability()
            );
            run_prop!(
                "palisade",
                self.prop.has_palisade_clue,
                self.propagate_palisade_constraints()
            );
            run_prop!(
                "compass_basic",
                self.comps_fresh() && self.has_compass_clue,
                self.propagate_compass()
            );
            run_prop!(
                "gemini_shapes",
                self.comps_fresh()
                    && !(self.prop.gemini_classes.is_empty()
                        && self.prop.replica_classes.is_empty()),
                self.propagate_gemini_shapes()
            );
            run_prop!(
                "watchtower",
                self.comps_fresh(),
                self.propagate_watchtower()
            );

            if !progress {
                // Failed literal detection (probing): probe each unknown edge
                // to see if one value causes contradiction. in_probing guard
                // prevents recursion when called from within a probe.
                if !self.in_probing && self.curr_unknown > 0 && self.curr_unknown <= 256 {
                    self.in_probing = true;
                    self.debug_current_prop = "probe";
                    let r = self.probe_rounds();
                    // Must be restored on the error path too; a leaked flag
                    // silently disables probing for the rest of the search.
                    self.in_probing = false;
                    progress |= r?;
                }

                if !progress {
                    // Probes leave components describing the last probed
                    // state (possibly half-built by a failed probe); rebuild
                    // them so callers such as edge selection see this state.
                    if !self.comps_fresh() {
                        self.debug_current_prop = "area_bounds";
                        if self.propagate_area_bounds()? {
                            continue;
                        }
                    }
                    return Ok(true);
                }
            }
        }
    }

    /// Single-edge probing, followed by pair probing if that made no progress.
    /// Must be called with `in_probing` set.
    fn probe_rounds(&mut self) -> Result<bool, ()> {
        if self.probe_one_round()? {
            return Ok(true);
        }
        // Pair probing: probe pairs of edges sharing a vertex.
        // Higher threshold for loopy+watchtower where vertex-local
        // constraints make two-edge contradictions common.
        let pair_threshold: usize =
            if self.puzzle.rules.loopy && !self.puzzle.vertex_clues.is_empty() {
                20
            } else {
                10
            };
        if self.curr_unknown <= pair_threshold {
            return self.probe_pair_round();
        }
        Ok(false)
    }

    /// Single round of failed literal detection: for each unknown edge,
    /// temporarily assign Cut and Uncut, run propagation, and if one causes
    /// contradiction, force the opposite value. Literals implied by both probes
    /// are forced as well. Forced edges are propagated in place and the scan
    /// continues; returns whether anything was forced.
    fn probe_one_round(&mut self) -> Result<bool, ()> {
        const CUT: u8 = 1;
        const UNCUT: u8 = 2;
        fn bit(s: EdgeState) -> u8 {
            if s == EdgeState::Cut {
                CUT
            } else {
                UNCUT
            }
        }
        let num_edges = self.grid.num_edges();
        let mut forced = false;
        // Literals implied by some successful probe in this round. Probing such a
        // literal cannot fail (its consequences are a subset), so skip it.
        let mut implied = vec![0u8; num_edges];
        let mut cut_cons: Vec<(EdgeId, EdgeState)> = Vec::new();
        let mut uncut_cons: Vec<(EdgeId, EdgeState)> = Vec::new();
        let mut cut_mark = vec![0u8; num_edges];

        for e in 0..num_edges {
            if self.edges[e] != EdgeState::Unknown {
                continue;
            }
            // A racing backend may have finished: stopping early only
            // makes the round weaker.
            if self.halted() {
                return Ok(forced);
            }

            let skip_cut = implied[e] & CUT != 0;
            let cut_ok = skip_cut || self.probe_collect(e, EdgeState::Cut, &mut cut_cons);
            if !cut_ok {
                // Cut contradicts -> force Uncut, propagate in place and keep scanning
                if !self.set_edge(e, EdgeState::Uncut) {
                    return Err(());
                }
                self.propagate()?;
                forced = true;
                continue;
            }
            if !skip_cut {
                for &(f, v) in &cut_cons {
                    implied[f] |= bit(v);
                }
            }

            let skip_uncut = implied[e] & UNCUT != 0;
            let uncut_ok = skip_uncut || self.probe_collect(e, EdgeState::Uncut, &mut uncut_cons);
            if !uncut_ok {
                // Uncut contradicts -> force Cut
                if !self.set_edge(e, EdgeState::Cut) {
                    return Err(());
                }
                self.propagate()?;
                forced = true;
                continue;
            }
            if skip_uncut || skip_cut {
                if !skip_uncut {
                    for &(f, v) in &uncut_cons {
                        implied[f] |= bit(v);
                    }
                }
                continue;
            }
            // Both probes succeeded: anything implied by both is forced.
            for &(f, v) in &cut_cons {
                cut_mark[f] = bit(v);
            }
            let mut any = false;
            for &(f, v) in &uncut_cons {
                implied[f] |= bit(v);
                if f != e && cut_mark[f] == bit(v) && self.edges[f] == EdgeState::Unknown {
                    if !self.set_edge(f, v) {
                        return Err(());
                    }
                    any = true;
                }
            }
            for &(f, _) in &cut_cons {
                cut_mark[f] = 0;
            }
            if any {
                self.propagate()?;
                forced = true;
            }
        }

        Ok(forced)
    }

    /// Like `probe`, but records the edges decided by the probe (including `e`
    /// itself) into `out` when it succeeds.
    fn probe_collect(
        &mut self,
        e: EdgeId,
        val: EdgeState,
        out: &mut Vec<(EdgeId, EdgeState)>,
    ) -> bool {
        out.clear();
        let snap = self.snapshot();
        self.debug_current_prop = "probe_try";
        let ok = self.set_edge(e, val) && self.propagate().is_ok();
        if ok {
            for &(f, _) in &self.changed[snap.edges..] {
                out.push((f, self.edges[f]));
            }
        }
        self.restore(snap);
        self.debug_current_prop = "probe";
        tracing::trace!(edge = e, val = ?val, ok, unk = self.curr_unknown, "probe result");
        ok
    }

    /// Probe pairs of edges sharing a vertex. For each pair (e1, e2),
    /// try all 4 combinations. If 3 contradict, force the 4th.
    /// Only probes pairs where both edges are Unknown and share a vertex.
    fn probe_pair_round(&mut self) -> Result<bool, ()> {
        // Collect unknown edges
        let unknowns: Vec<EdgeId> = (0..self.grid.num_edges())
            .filter(|&e| self.edges[e] == EdgeState::Unknown)
            .collect();

        if unknowns.len() < 2 || unknowns.len() > 30 {
            return Ok(false);
        }

        // Build vertex-to-edge mapping for pairing
        let mut vert_edges: Vec<Vec<EdgeId>> = Vec::new();
        for e in &unknowns {
            let (is_h, r, c) = self.grid.decode_edge(*e);
            let v1 = self.grid.vertex(r, c);
            let v2 = if is_h {
                self.grid.vertex(r + 1, c)
            } else {
                self.grid.vertex(r, c + 1)
            };
            while vert_edges.len() <= v1 {
                vert_edges.push(Vec::new());
            }
            while vert_edges.len() <= v2 {
                vert_edges.push(Vec::new());
            }
            vert_edges[v1].push(*e);
            vert_edges[v2].push(*e);
        }

        // Probe pairs of edges sharing a vertex
        let vals = [EdgeState::Cut, EdgeState::Uncut];
        for v_edges in &vert_edges {
            if v_edges.len() < 2 {
                continue;
            }
            for i in 0..v_edges.len() {
                let e1 = v_edges[i];
                if self.edges[e1] != EdgeState::Unknown {
                    continue;
                }
                for j in (i + 1)..v_edges.len() {
                    let e2 = v_edges[j];
                    if self.edges[e2] != EdgeState::Unknown {
                        continue;
                    }

                    let mut ok_count = 0usize;
                    let mut last_ok = (EdgeState::Cut, EdgeState::Cut);

                    for &v1 in &vals {
                        for &v2 in &vals {
                            let ok = self.probe(|s| s.set_edge(e1, v1) && s.set_edge(e2, v2));

                            if ok {
                                ok_count += 1;
                                last_ok = (v1, v2);
                            }
                        }
                    }

                    if ok_count == 1 {
                        // Only one combination works — force it
                        let (v1, v2) = last_ok;
                        if self.edges[e1] == EdgeState::Unknown {
                            let _ = self.set_edge(e1, v1);
                        }
                        if self.edges[e2] == EdgeState::Unknown {
                            let _ = self.set_edge(e2, v2);
                        }
                        return Ok(true);
                    }
                    if ok_count == 0 {
                        // All combinations contradict — current state is invalid
                        return Err(());
                    }

                    if self.edges[e1] != EdgeState::Unknown {
                        break; // e1 was forced by a previous pair probe
                    }
                }
            }
        }

        Ok(false)
    }
}
