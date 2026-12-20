mod clue_placements;
mod edge_state;
mod edges;
mod grouped;
mod hybrid;
mod k_pieces;
mod labeling;
pub(crate) mod ll;
mod ll_derive;
mod match_anchor;
mod match_coupled;
mod match_solver;
mod pair;
mod pieces;
mod progress;
mod propagation;
mod sat;
mod sat_anchor;
mod sat_ll;
mod sat_match;
mod sat_place;
mod sat_section;
pub(crate) mod shapes;
mod two_piece;
mod validation;

pub(crate) use edge_state::EdgeForcer;
pub use validation::validate_parsed_solution;

use crate::grid::Grid;
use crate::types::*;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug)]
pub struct Snapshot {
    pub edges: usize,
    pub diffs: usize,
    pub debug_off_path: bool,
}

#[derive(Clone)]
pub struct Solver {
    pub(crate) puzzle: Puzzle,
    pub(crate) grid: Grid,
    pub(crate) edges: Vec<EdgeState>,
    pub(crate) solution_count: usize,
    pub(crate) first_pieces: Vec<Piece>,
    pub(crate) first_edges: Vec<EdgeState>,
    pub(crate) best_pieces: Vec<Piece>,
    pub(crate) best_edges: Vec<EdgeState>,
    pub(crate) changed: Vec<(EdgeId, EdgeState)>,
    /// Bumped whenever an edge becomes Uncut or edges are restored, i.e.
    /// whenever previously built components may have merged or split.
    pub(crate) uncut_epoch: u64,
    /// Static `(min, max, exact)` area bounds per compass clue (by clue index).
    pub(crate) compass_bounds: Vec<(usize, Option<usize>, Option<usize>)>,
    pub(crate) is_pre_cut: Vec<bool>,
    pub(crate) eff_min_area: usize,
    pub(crate) eff_max_area: usize,
    // Piece-based search state
    pub(crate) total_cells: usize,
    pub(crate) shape_search: shapes::ShapeSearchState,
    // Progress tracking
    pub(crate) node_count: u64,
    pub(crate) total_unknown: usize,
    pub(crate) curr_unknown: usize,
    pub(crate) progress: progress::Progress,
    // Cached component info from last propagate()
    pub(crate) curr_comp_id: Vec<usize>,
    pub(crate) curr_comp_sz: Vec<usize>,
    pub(crate) curr_target_area: Vec<Option<usize>>,
    // Reusable buffers shared outside propagation
    pub(crate) stack_buf: Vec<usize>,
    pub(crate) can_grow_buf: Vec<bool>,
    pub(crate) prop: propagation::PropagationState,
    pub(crate) match_coupled: match_coupled::MatchCoupledState,
    // Pre-calculated cell clue info
    pub(crate) cell_clues_indexed: Vec<Vec<usize>>, // indices into self.puzzle.cell_clues
    pub(crate) has_any_clue: Vec<bool>,
    pub(crate) edge_selection: edges::EdgeSelectionCache,
    // Bitset of rose window symbols present in the puzzle (bit i = symbol i exists)
    pub(crate) rose_bits_all: u8,
    // Pre-computed rose symbol per cell (u8::MAX = no rose symbol, static)
    pub(crate) cell_rose_sym: Vec<u8>,
    // Reusable traversal buffers for rose propagation
    pub(crate) rose_visited: Vec<bool>,
    // Cells per component (populated by build_components, used by sub-propagators)
    pub(crate) comp_cells: Vec<Vec<CellId>>,
    // Recursion guard: prevents probing from running inside a probe's propagation
    pub(crate) in_probing: bool,
    /// Conflict activity per edge (VSIDS-style): bumped for every edge
    /// decided in a propagation that failed, decayed geometrically.
    pub(crate) activity: Vec<f64>,
    pub(crate) activity_inc: f64,
    pub(crate) activity_max: f64,
    /// Weight of the activity term in `select_edge` (`AOG_WDEG`, 0: off).
    /// Static scores stay below a few hundred, so activity mostly decides
    /// and the static score breaks ties.
    pub(crate) activity_weight: f64,
    /// Placement tables of clues, see `propagation::placements`.
    pub(crate) clue_tables: std::sync::Arc<Vec<propagation::ClueTable>>,
    pub(crate) place_cnt_cut: Vec<u32>,
    pub(crate) place_cnt_uncut: Vec<u32>,
    // Pre-computed clue presence flags (set once in new())
    pub(crate) has_compass_clue: bool,
    /// Whether any calipers clue is present.
    pub(crate) has_calipers: bool,
    /// Whether any balance or affinity clue is present.
    pub(crate) has_count_clues: bool,
    /// No interior vertex has exactly three splits (see `set_inner_loopy`).
    pub(crate) inner_loopy: bool,
    /// Under `inner_loopy`, the two areas of the two colours, if they
    /// differ.
    pub(crate) two_color_areas: Option<(usize, usize)>,
    /// Under mismatch, how many shapes of each area pieces may have
    /// (`usize::MAX`: too many to count); empty otherwise.
    pub(crate) mismatch_caps: Vec<usize>,
    // Cell-pair constraint layer (None if no rose symbols)
    pub(crate) pair_layer: Option<pair::CellPairLayer>,
    pub(crate) pair_branch: pair::PairBranchState,
    // Search recursion depth to limit compass branching to top level only
    pub(crate) search_depth: usize,
    // Solver start time for elapsed-time reporting
    pub(crate) start_time: std::time::Instant,
    // Debug: known correct solution edge states (empty = disabled)
    pub(crate) debug_known_solution: Vec<EdgeState>,
    // Debug: name of current propagator (set before each set_edge call)
    pub(crate) debug_current_prop: &'static str,
    // Debug: inside a tried candidate that disagrees with the known solution
    pub(crate) debug_off_path: bool,
    /// Set by a concurrent search that finished first: stop searching.
    pub(crate) stop: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// The SAT backend alone, without racing (default: `AOG_SAT` set).
    pub only_sat: bool,
    /// SAT backend without anchor membership (`sat_anchor`): sometimes far
    /// faster, sometimes far slower. Default: `AOG_SAT=plain`.
    pub(crate) sat_plain: bool,
    /// The SAT backend counts sections up front (`sat_section`).
    pub(crate) sat_count_sections: bool,
    /// Native search alone (`AOG_NO_SAT`).
    pub(crate) no_sat: bool,
    /// Area, etched and pristine counts every piece must have.
    pub(crate) ll_counts: ll_derive::CountRanges,
    /// The puzzle uses LL clues or rules (`Puzzle::uses_ll`): only the
    /// SAT backend understands them.
    pub(crate) ll: bool,
    /// Some piece is constrained by `piece_ll_ok`.
    pub(crate) has_ll_piece_rules: bool,
    /// `propagate_ll` has something to check.
    pub(crate) ll_prop: bool,
    /// Cell pairs joined by crossbridges, and the same per cell.
    pub(crate) bridges: Vec<(CellId, CellId)>,
    pub(crate) bridge_adj: Vec<Vec<CellId>>,
    /// Disconnected shapes left nothing to match (see
    /// `prefilter_disconnected_shapes`): no solution.
    pub(crate) shapes_infeasible: bool,
}

impl Solver {
    pub fn new(puzzle: Puzzle, grid: Grid) -> Self {
        Self::new_with(puzzle, grid, true)
    }

    /// `derive`: add the area clues the LL clues imply (`ll_derive`); tests
    /// that check the derivation build without it.
    pub(crate) fn new_with(mut puzzle: Puzzle, grid: Grid, derive: bool) -> Self {
        let shapes_infeasible = !shapes::prefilter_disconnected_shapes(&mut puzzle);
        let total_cells = grid.total_existing_cells();
        let ll_etched = (0..grid.num_cells())
            .filter(|&c| grid.cell_exists[c] && puzzle.is_etched(c))
            .count();
        let ll_counts = {
            let r = &puzzle.rules;
            let area = (r.minimum.unwrap_or(1), r.maximum.unwrap_or(total_cells));
            ll_derive::CountRanges::new(r, area, ll_etched, total_cells - ll_etched)
        };
        let implied = if derive {
            ll_derive::add_implied_areas(&mut puzzle, &ll_counts)
        } else {
            0
        };
        if implied > 0 {
            tracing::info!(implied, "area clues implied by LL clues");
        }
        let implied = if derive {
            ll_derive::add_implied_affinities(&mut puzzle, &ll_counts)
        } else {
            0
        };
        if implied > 0 {
            tracing::info!(implied, "affinity clues implied by area clues");
        }
        let implied = if derive {
            ll_derive::add_implied_roses(
                &mut puzzle,
                &ll_counts,
                ll_etched,
                total_cells - ll_etched,
            )
        } else {
            0
        };
        if implied > 0 {
            tracing::info!(implied, "rose clues implied by LL clues");
        }
        let n = grid.num_edges();
        let nc = grid.num_cells();

        let mut cell_clues_indexed = vec![vec![]; nc];
        let mut has_any_clue = vec![false; nc];
        for (i, clue) in puzzle.cell_clues.iter().enumerate() {
            let c = clue.cell();
            cell_clues_indexed[c].push(i);
            has_any_clue[c] = true;
        }

        let diff_clues: Vec<(EdgeId, usize)> = puzzle
            .edge_clues
            .iter()
            .filter_map(|cl| {
                if let EdgeClueKind::Diff { value } = cl.kind {
                    Some((cl.edge, value))
                } else {
                    None
                }
            })
            .collect();

        let clue_cut_edges: Vec<EdgeId> = puzzle.edge_clues.iter().map(|cl| cl.edge).collect();

        let watchtower_vertices: HashSet<VertexId> =
            puzzle.vertex_clues.iter().map(|cl| cl.vertex).collect();

        let mut rose_bits_all: u8 = 0;
        for cl in &puzzle.cell_clues {
            if let CellClue::Rose { symbol, .. } = cl {
                rose_bits_all |= 1 << *symbol;
            }
        }

        // Pre-compute rose symbol per cell (u8::MAX = no rose symbol)
        let mut cell_rose_sym = vec![u8::MAX; nc];
        for c in 0..nc {
            if !grid.cell_exists[c] {
                continue;
            }
            for &clue_idx in &cell_clues_indexed[c] {
                if let CellClue::Rose { symbol, .. } = &puzzle.cell_clues[clue_idx] {
                    cell_rose_sym[c] = *symbol;
                    break;
                }
            }
        }

        let rose_visited = vec![false; nc];

        // Deduce exact piece count from rose window:
        // If all rose types have the same count N, exactly N pieces are needed.
        // If counts differ, no solution exists (some type would be left out).
        let exact_piece_count = if rose_bits_all != 0 {
            let mut type_counts: Vec<usize> = Vec::new();
            for cl in &puzzle.cell_clues {
                if let CellClue::Rose { symbol, .. } = cl {
                    let idx = *symbol as usize;
                    while type_counts.len() <= idx {
                        type_counts.push(0);
                    }
                    type_counts[idx] += 1;
                }
            }
            let nonzero: Vec<usize> = type_counts.iter().copied().filter(|&c| c > 0).collect();
            if nonzero.is_empty() {
                None
            } else if nonzero.iter().all(|&c| c == nonzero[0]) {
                Some(nonzero[0])
            } else {
                // Differing counts → no solution (checked in solve())
                None
            }
        } else {
            None
        };

        // Solitude: exact piece count = number of clue cells (each piece has exactly one)
        let exact_piece_count = if exact_piece_count.is_some() {
            exact_piece_count
        } else if puzzle.rules.solitude {
            let clue_count = has_any_clue.iter().filter(|&&b| b).count();
            if clue_count >= 2 {
                tracing::info!(
                    clue_count,
                    "solitude: deduced exact piece count from clue cells"
                );
                Some(clue_count)
            } else {
                None
            }
        } else {
            None
        };

        let has_palisade_clue = puzzle
            .cell_clues
            .iter()
            .any(|c| matches!(c, CellClue::Palisade { .. }));
        let has_compass_clue = puzzle
            .cell_clues
            .iter()
            .any(|c| matches!(c, CellClue::Compass { .. }));
        let has_calipers = puzzle
            .cell_clues
            .iter()
            .any(|c| matches!(c, CellClue::Calipers { .. }));
        let has_count_clues = puzzle.cell_clues.iter().any(|c| {
            matches!(
                c,
                CellClue::Balance { .. }
                    | CellClue::AreaAffinity { .. }
                    | CellClue::PolyAffinity { .. }
            )
        });

        // Static compass_adjacent: which cells have compass clues (never changes)
        let compass_adjacent = if has_compass_clue {
            let mut adj = vec![false; nc];
            for cl in &puzzle.cell_clues {
                if let CellClue::Compass { cell, .. } = cl {
                    if grid.cell_exists[*cell] {
                        adj[*cell] = true;
                    }
                }
            }
            adj
        } else {
            Vec::new()
        };

        let ll = puzzle.uses_ll();
        let has_ll_piece_rules = puzzle.rules.submatch
            || puzzle.rules.sectioned.is_some()
            || puzzle.rules.etched_rules.any()
            || puzzle.rules.pristine_rules.any()
            || puzzle.cell_clues.iter().any(CellClue::is_ll_piece_clue);
        let bridges = ll::bridge_pairs(&grid, &puzzle.crossbridges);
        let mut bridge_adj = vec![Vec::new(); nc];
        for &(a, b) in &bridges {
            bridge_adj[a].push(b);
            bridge_adj[b].push(a);
        }
        let mut s = Self {
            ll,
            has_ll_piece_rules,
            ll_prop: has_ll_piece_rules
                || puzzle
                    .cell_clues
                    .iter()
                    .any(|c| matches!(c, CellClue::Replica { .. })),
            bridges,
            bridge_adj,
            shapes_infeasible,
            puzzle,
            grid,
            edges: vec![EdgeState::Unknown; n],
            solution_count: 0,
            first_pieces: Vec::new(),
            first_edges: Vec::new(),
            best_pieces: Vec::new(),
            best_edges: Vec::new(),
            changed: Vec::new(),
            uncut_epoch: 0,
            is_pre_cut: vec![false; n],
            eff_min_area: 1,
            eff_max_area: usize::MAX,
            total_cells: 0,
            shape_search: shapes::ShapeSearchState::new(),
            node_count: 0,
            total_unknown: 0,
            progress: progress::Progress::new(),
            curr_unknown: n,
            curr_comp_id: Vec::new(),
            curr_comp_sz: Vec::new(),
            curr_target_area: Vec::new(),
            stack_buf: Vec::with_capacity(nc),
            can_grow_buf: Vec::new(),
            prop: propagation::PropagationState::new(
                has_palisade_clue,
                diff_clues,
                false,
                exact_piece_count,
                nc,
            ),
            match_coupled: match_coupled::MatchCoupledState::new(),
            cell_clues_indexed,
            has_any_clue,
            edge_selection: edges::EdgeSelectionCache::new(
                clue_cut_edges,
                watchtower_vertices,
                compass_adjacent,
            ),
            rose_bits_all,
            cell_rose_sym,
            rose_visited,
            comp_cells: Vec::new(),
            in_probing: false,
            activity: vec![0.0; n],
            activity_inc: 1.0,
            activity_max: 0.0,
            activity_weight: std::env::var("AOG_WDEG")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(1000.0),
            clue_tables: std::sync::Arc::new(Vec::new()),
            place_cnt_cut: Vec::new(),
            place_cnt_uncut: Vec::new(),
            has_compass_clue,
            has_calipers,
            has_count_clues,
            inner_loopy: false,
            two_color_areas: None,
            mismatch_caps: Vec::new(),
            pair_layer: None,
            pair_branch: pair::PairBranchState::new(),
            search_depth: 0,
            start_time: std::time::Instant::now(),
            debug_known_solution: Vec::new(),
            debug_current_prop: "init",
            debug_off_path: false,
            stop: None,
            only_sat: Self::sat_only(),
            sat_plain: std::env::var("AOG_SAT").is_ok_and(|v| v == "plain"),
            sat_count_sections: true,
            no_sat: std::env::var_os("AOG_NO_SAT").is_some(),
            ll_counts,
            compass_bounds: Vec::new(),
        };
        s.compass_bounds = s
            .puzzle
            .cell_clues
            .iter()
            .map(|cl| match cl {
                CellClue::Compass { cell, compass } => s.get_compass_area_bounds(*cell, compass),
                _ => (0, None, None),
            })
            .collect();
        s.prop.gemini_classes = s.gemini_classes();
        s.prop.replica_classes = s.replica_classes();
        s
    }

    pub fn mark_pre_cut(&mut self, e: EdgeId) {
        self.is_pre_cut[e] = true;
        if self.edges[e] == EdgeState::Unknown {
            self.edges[e] = EdgeState::Cut;
            self.changed.push((e, EdgeState::Unknown));
        }
    }

    pub(crate) fn snapshot(&self) -> Snapshot {
        Snapshot {
            edges: self.changed.len(),
            diffs: self.pair_branch.diffs.len(),
            debug_off_path: self.debug_off_path,
        }
    }

    pub fn solve(&mut self) -> usize {
        self.progress.reset(self.start_time);
        if self.shapes_infeasible {
            return 0;
        }
        self.compute_area_bounds();
        self.total_cells = self.grid.total_existing_cells();

        // Detect same-area-groups optimization:
        // If sum of distinct area clue values == total cells, then every distinct
        // area value corresponds to exactly one piece, and all cells with the same
        // area number must be in the same connected piece.
        {
            use std::collections::HashSet;
            let mut seen = HashSet::new();
            let mut distinct_sum = 0usize;
            for clue in &self.puzzle.cell_clues {
                if let CellClue::Area { value, .. } = clue {
                    if seen.insert(*value) {
                        distinct_sum += *value;
                    }
                }
            }
            self.prop.same_area_groups = distinct_sum == self.total_cells;
            if self.prop.same_area_groups {
                tracing::info!(
                    distinct_areas = seen.len(),
                    total_cells = distinct_sum,
                    "same-area-groups optimization active"
                );
            }
        }

        // Initial unknown count
        self.curr_unknown = self
            .edges
            .iter()
            .filter(|&&e| e == EdgeState::Unknown)
            .count();

        // Rose exact piece count: if type counts differ, no solution.
        if self.rose_bits_all != 0 && self.prop.exact_piece_count.is_none() {
            return 0;
        }

        // Area bounds alone may fix the piece count (always for precision),
        // and so may the bounds of the etched and pristine counts.
        if self.prop.exact_piece_count.is_none() {
            let etched = (0..self.grid.num_cells())
                .filter(|&c| self.grid.cell_exists[c] && self.puzzle.is_etched(c))
                .count();
            let r = self.ll_counts;
            let (mut fewest, mut most) = (1, self.total_cells);
            for (have, (lo, hi)) in [
                (self.total_cells, (self.eff_min_area, self.eff_max_area)),
                (etched, r.etched),
                (self.total_cells - etched, r.pristine),
            ] {
                if have > 0 {
                    fewest = fewest.max(have.div_ceil(hi.max(1)));
                }
                if lo >= 1 {
                    most = most.min(have / lo);
                }
            }
            if fewest == most {
                tracing::info!(pieces = most, "piece count fixed by count bounds");
                self.prop.exact_piece_count = Some(most);
            }
        }

        // Exactly two pieces with a Gemini edge means both pieces have the same shape.
        if self.prop.exact_piece_count == Some(2)
            && !self.puzzle.rules.match_all
            && self
                .puzzle
                .edge_clues
                .iter()
                .any(|cl| matches!(cl.kind, EdgeClueKind::Gemini))
        {
            tracing::info!("exact 2 pieces + gemini edge: deduced match rule");
            self.puzzle.rules.match_all = true;
        }

        // Set pre-cut edges for missing cells
        for e in 0..self.grid.num_edges() {
            let (c1, c2) = self.grid.edge_cells(e);
            if (!self.grid.cell_exists[c1] || !self.grid.cell_exists[c2])
                && self.edges[e] == EdgeState::Unknown
            {
                self.set_edge(e, EdgeState::Cut);
            }
        }
        // Set edge clues to CUT
        let edge_clues_to_set: Vec<EdgeId> = self
            .puzzle
            .edge_clues
            .iter()
            .map(|clue| clue.edge)
            .filter(|&e| self.edges[e] == EdgeState::Unknown)
            .collect();
        for eid in edge_clues_to_set {
            self.set_edge(eid, EdgeState::Cut);
        }
        self.propagate_palisade();
        match ll_derive::section_tilings(&self.grid, &self.puzzle, &self.edges) {
            Ok(forced) => {
                if !forced.is_empty() {
                    tracing::info!(edges = forced.len(), "edges fixed by section tilings");
                }
                for (e, state) in forced {
                    self.set_edge(e, state);
                }
            }
            Err(()) => {
                tracing::info!("no section tiling");
                return 0;
            }
        }

        self.apply_watchtower_value_one_optimization();

        // Propagation and the native searches know nothing of crossbridges
        // (pieces connect through edges only there), and they take shapes
        // without etching as different under delta, mingle shape and
        // mismatch, wrongly so under meticulous: leave it all to SAT.
        if !self.bridges.is_empty() || self.puzzle.rules.meticulous {
            tracing::info!(
                bridges = self.bridges.len(),
                meticulous = self.puzzle.rules.meticulous,
                "SAT backend only"
            );
            if self.only_sat || self.puzzle.rules.sectioned.is_none() {
                self.solve_sat();
            } else {
                self.solve_racing_sat(&[(false, false), (false, true)], false);
            }
            progress::Progress::clear_line();
            if self.solution_count >= 1 {
                self.report_solution(1, &self.first_edges, &self.first_pieces);
            }
            if self.solution_count >= 2 {
                self.report_solution(2, &self.best_edges, &self.best_pieces);
            }
            return self.solution_count;
        }

        // Initialize pair layer for rose puzzles
        if self.rose_bits_all != 0 {
            self.pair_layer = Some(pair::CellPairLayer::new(
                self.grid.num_cells(),
                self.rose_bits_all,
                &self.cell_rose_sym,
            ));
        }

        self.set_inner_loopy();
        self.prop.boxy_vertex_masks = self.boxy_vertex_masks();
        self.mismatch_caps = self.mismatch_shape_caps();
        if self.propagate().is_err() {
            return 0;
        }

        // Vertex-level watchtower config probing: for watchtower vertices,
        // enumerate valid Cut/Uncut configurations. If only one survives, force it.
        // Iterates until no more progress.
        if !self.puzzle.vertex_clues.is_empty() {
            let n_forced = self.probe_watchtower_vertex_configs();
            if n_forced > 0 && self.propagate().is_err() {
                return 0;
            }
        }

        // Pre-compute compass clue indices for fast iteration during propagation.
        if self.has_compass_clue {
            self.prop.compass_clue_indices = self
                .puzzle
                .cell_clues
                .iter()
                .enumerate()
                .filter_map(|(i, cl)| {
                    if let CellClue::Compass { cell, .. } = cl {
                        if self.grid.cell_exists[*cell] {
                            return Some(i);
                        }
                    }
                    None
                })
                .collect();
        }

        // Pre-search compass incompatibility: detect incompatible compass pairs
        // and force edge cuts or add diffs before search begins.
        if self.has_compass_clue {
            let n_incompat = self.init_compass_incompatibility();
            if n_incompat > 0 {
                tracing::info!(
                    pairs = n_incompat,
                    "compass incompatibility: pairs forced DIFF"
                );
                if self.propagate().is_err() {
                    return 0;
                }
            }
        }

        self.log_propagation_state();

        // Count remaining unknown edges for progress display
        self.total_unknown = self.curr_unknown;

        // For precision puzzles without explicit shape bank, auto-populate
        // with all free polyominoes of the required size (much faster piece-based search)
        self.auto_populate_shape_bank();
        // The shapes just listed may allow only two.
        if self.set_inner_loopy() {
            self.prop.boxy_vertex_masks = self.boxy_vertex_masks();
            if self.propagate().is_err() {
                return 0;
            }
        }

        if std::env::var_os("AOG_NO_PLACE").is_none() {
            self.init_clue_placement_tables();
            if !self.clue_tables.is_empty() && self.propagate().is_err() {
                return 0;
            }
        }

        // AOG_NO_SAT: without the SAT backend; AOG_SAT: with it alone.
        if self.no_sat {
            if self.puzzle.rules.match_all {
                self.solve_match();
            } else {
                self.solve_normal();
            }
        } else if self.only_sat {
            self.solve_sat();
        } else if self.puzzle.rules.sectioned.is_some() {
            self.solve_racing_sat(&[(false, false), (true, false), (false, true)], true);
        } else {
            self.solve_racing_sat(&[(false, false), (true, false)], true);
        }

        // Clear the progress line
        progress::Progress::clear_line();
        if self.solution_count >= 1 {
            self.report_solution(1, &self.first_edges, &self.first_pieces);
        }
        if self.solution_count >= 2 {
            self.report_solution(2, &self.best_edges, &self.best_pieces);
        }

        self.solution_count
    }

    /// Run SAT encodings, given as (plain, counting sections), in threads
    /// next to the other methods (when `main`); whichever finishes first
    /// stops the others, and its solutions are kept.
    fn solve_racing_sat(&mut self, configs: &[(bool, bool)], main: bool) {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::Arc;
        const NONE: usize = usize::MAX;
        let stop_main = Arc::new(AtomicBool::new(false));
        let stop_sat = Arc::new(AtomicBool::new(false));
        // Index of the first SAT encoding to finish.
        let winner = Arc::new(AtomicUsize::new(NONE));
        let handles: Vec<_> = configs
            .iter()
            .enumerate()
            .map(|(i, &(plain, count))| {
                let mut twin = self.clone();
                twin.sat_plain = plain;
                twin.sat_count_sections = count;
                twin.stop = Some(stop_sat.clone());
                let (stop_main, stop_sat, winner) =
                    (stop_main.clone(), stop_sat.clone(), winner.clone());
                std::thread::spawn(move || {
                    if twin.solve_sat()
                        && winner
                            .compare_exchange(NONE, i, Ordering::AcqRel, Ordering::Acquire)
                            .is_ok()
                    {
                        stop_main.store(true, Ordering::Relaxed);
                        stop_sat.store(true, Ordering::Relaxed);
                    }
                    twin
                })
            })
            .collect();
        // Without a search of its own, wait for the first twin to finish.
        if main {
            let outer = self.stop.replace(stop_main);
            if self.puzzle.rules.match_all {
                self.solve_match();
            } else {
                self.solve_normal();
            }
            self.stop = outer;
            stop_sat.store(true, Ordering::Relaxed);
        }
        let twins: Vec<Solver> = handles
            .into_iter()
            .map(|h| h.join().expect("SAT thread panicked"))
            .collect();
        let won = winner.load(Ordering::Acquire);
        if won != NONE {
            let twin = twins.into_iter().nth(won).unwrap();
            tracing::info!(
                solutions = twin.solution_count,
                plain = twin.sat_plain,
                "SAT backend finished first"
            );
            self.solution_count = twin.solution_count;
            self.first_pieces = twin.first_pieces;
            self.first_edges = twin.first_edges;
            self.best_pieces = twin.best_pieces;
            self.best_edges = twin.best_edges;
        }
    }

    /// Whether to stop searching: two solutions are known, or a concurrent
    /// search has finished.
    pub(crate) fn halted(&self) -> bool {
        self.solution_count >= 2
            || self
                .stop
                .as_ref()
                .is_some_and(|s| s.load(std::sync::atomic::Ordering::Relaxed))
    }

    /// Watchtower !(value=1) replacement on 4-cell vertices:
    /// Every cell must belong to a piece, so value=1 always means 0 cut edges.
    /// Force all 4 surrounding edges to Uncut and drop the clue from edge
    /// selection. The clue itself stays for validation: paths that build
    /// pieces directly do not go through these edges.
    /// (For border vertices with fewer cells, keep the clue for proper propagation.)
    fn apply_watchtower_value_one_optimization(&mut self) {
        let cell_pair_indices: [(usize, usize); 4] = [(0, 1), (0, 2), (1, 3), (2, 3)];
        let mut remove_indices = Vec::new();
        let mut edges_to_uncut: Vec<EdgeId> = Vec::new();
        for (idx, clue) in self.puzzle.vertex_clues.iter().enumerate() {
            if clue.value != 1 {
                continue;
            }
            let (vi, vj) = self.grid.vertex_pos(clue.vertex);
            let cell_opts = self.grid.vertex_cells(vi, vj);
            let n = cell_opts
                .iter()
                .copied()
                .flatten()
                .filter(|&cid| self.grid.cell_exists[cid])
                .count();
            if n == 4 {
                for &(a_idx, b_idx) in &cell_pair_indices {
                    if let (Some(a), Some(b)) = (cell_opts[a_idx], cell_opts[b_idx]) {
                        if self.grid.cell_exists[a] && self.grid.cell_exists[b] {
                            if let Some(eid) = self.grid.edge_between(a, b) {
                                edges_to_uncut.push(eid);
                            }
                        }
                    }
                }
                remove_indices.push(idx);
            }
        }
        for eid in edges_to_uncut {
            if self.edges[eid] == EdgeState::Unknown {
                let _ = self.set_edge(eid, EdgeState::Uncut);
            }
        }
        for &idx in &remove_indices {
            let v = self.puzzle.vertex_clues[idx].vertex;
            self.edge_selection.watchtower_vertices.remove(&v);
        }
    }

    fn log_propagation_state(&self) {
        let n_cut = self.edges.iter().filter(|&&e| e == EdgeState::Cut).count();
        let n_uncut = self
            .edges
            .iter()
            .filter(|&&e| e == EdgeState::Uncut)
            .count();
        let n_unknown = self
            .edges
            .iter()
            .filter(|&&e| e == EdgeState::Unknown)
            .count();
        tracing::info!(
            cut = n_cut,
            uncut = n_uncut,
            unknown = n_unknown,
            total = n_cut + n_uncut + n_unknown,
            "after propagation"
        );

        tracing::info!(shapes = self.puzzle.rules.shape_bank.len(), "shape bank");
        for (i, s) in self.puzzle.rules.shape_bank.iter().enumerate() {
            tracing::debug!(index = i, cells = s.cells.len(), "shape bank entry");
        }

        tracing::info!(
            rows = self.grid.rows,
            cols = self.grid.cols,
            "grid dimensions"
        );
        for r in 0..self.grid.rows {
            let mut row_str = String::new();
            for c in 0..self.grid.cols {
                let cid = self.grid.cell_id(r, c);
                if self.grid.cell_exists[cid] {
                    let rose = self
                        .puzzle
                        .cell_clues
                        .iter()
                        .find(|cl| matches!(cl, CellClue::Rose { cell, .. } if *cell == cid));
                    row_str.push(if rose.is_some() { 'A' } else { '_' });
                } else {
                    row_str.push(' ');
                }
            }
            tracing::debug!(row = r, layout = %row_str, "grid row");
        }
    }

    fn report_progress(&mut self) {
        if let Some(elapsed_secs) = self.progress.should_report(self.node_count) {
            self.progress.print(
                elapsed_secs,
                self.node_count,
                self.curr_unknown,
                self.total_unknown,
            );
        }
    }

    /// Record a solution. Saves the first solution to first_*, and always updates best_*.
    pub(crate) fn save_solution(&mut self, pieces: Vec<Piece>) {
        if self.solution_count == 0 {
            self.first_pieces = pieces.clone();
            self.first_edges = self.edges.clone();
        }
        self.solution_count += 1;
        self.best_pieces = pieces;
        self.best_edges = self.edges.clone();
    }

    #[cfg(test)]
    pub(crate) fn get_best_pieces(&self) -> &[Piece] {
        &self.best_pieces
    }
    #[cfg(test)]
    pub(crate) fn get_best_edges(&self) -> &[EdgeState] {
        &self.best_edges
    }
    #[cfg(test)]
    pub(crate) fn get_first_pieces(&self) -> &[Piece] {
        &self.first_pieces
    }
    #[cfg(test)]
    pub(crate) fn get_first_edges(&self) -> &[EdgeState] {
        &self.first_edges
    }
    #[cfg(test)]
    pub(crate) fn get_grid(&self) -> &Grid {
        &self.grid
    }
    #[cfg(test)]
    pub(crate) fn get_crossbridges(&self) -> &[crate::types::Crossbridge] {
        &self.puzzle.crossbridges
    }

    /// Print a solution with a header, once the search is over.
    fn report_solution(&self, which: usize, edges: &[EdgeState], pieces: &[Piece]) {
        // Clear the progress line on stderr
        progress::Progress::clear_line();
        let elapsed = self.start_time.elapsed().as_secs_f64();
        let header = match which {
            1 => format!("First solution found ({:.1}s):", elapsed),
            2 => format!("Second solution found ({:.1}s):", elapsed),
            _ => format!("Solution found ({:.1}s):", elapsed),
        };
        println!("{}", header);
        print!(
            "{}",
            crate::formatter::format_solution(&self.grid, &self.puzzle.crossbridges, edges, pieces)
        );
    }
}

#[cfg(test)]
pub(crate) mod test_helpers {
    use super::*;
    use crate::parser::Parser;

    pub fn make_solver(input: &str) -> Solver {
        make_solver_with(input, true)
    }

    /// `make_solver`, with or without the implied area clues.
    pub fn make_solver_with(input: &str, derive: bool) -> Solver {
        let mut p = Parser::new();
        p.parse(input.as_bytes()).unwrap();
        let mut s = Solver::new_with(p.puzzle, p.grid, derive);
        for e in p.pre_cut_edges {
            s.mark_pre_cut(e);
        }
        s
    }

    /// Solutions of `input` by brute force over the Unknown edges (at most
    /// 2, as `solve` counts them).
    #[cfg(test)]
    pub fn brute_count(input: &str) -> usize {
        brute_solutions(input).len().min(2)
    }

    /// Every solution of `input` by brute force, as the states of all edges.
    #[cfg(test)]
    pub fn brute_solutions(input: &str) -> Vec<Vec<EdgeState>> {
        // Without derived clues, so that it checks them too.
        let base = make_solver_with(input, false);
        let unk: Vec<usize> = (0..base.grid.num_edges())
            .filter(|&e| base.edges[e] == EdgeState::Unknown)
            .collect();
        let mut found = Vec::new();
        for mask in 0u32..1 << unk.len() {
            let mut s = base.clone();
            for (i, &e) in unk.iter().enumerate() {
                s.edges[e] = if mask >> i & 1 == 1 {
                    EdgeState::Cut
                } else {
                    EdgeState::Uncut
                };
            }
            let pieces = s.compute_pieces();
            let mut of = vec![usize::MAX; s.grid.num_cells()];
            for (i, p) in pieces.iter().enumerate() {
                for &c in &p.cells {
                    of[c] = i;
                }
            }
            // A Cut edge inside a piece is no partition.
            let split = unk.iter().all(|&e| {
                let (a, b) = s.grid.edge_cells(e);
                (s.edges[e] == EdgeState::Cut) == (of[a] != of[b])
            });
            if split && s.validate(&pieces) {
                found.push(s.edges.clone());
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::test_helpers::make_solver;

    #[test]
    fn piece_count_from_exact_area() {
        let mut s = make_solver(
            "\
precision 3
+---+---+---+
| _ . _ . _ |
+ . + . + . +
| _ . _ . _ |
+---+---+---+
",
        );
        s.solve();
        assert_eq!(s.prop.exact_piece_count, Some(2));
    }
}
