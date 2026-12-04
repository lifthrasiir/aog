//! Clue placements as a propagator: the piece of a polyomino clue (and of an
//! area or compass clue with few enough placements) is one of the pieces
//! `generate_clue_placements` lists. Placements that contradict a decided
//! edge are dead; with none left the state is contradictory, and an edge
//! that every live placement decides the same way is forced.

use super::super::Solver;
use crate::types::*;

/// Area and compass clues with more placements than this are left alone:
/// checking them on every propagation costs more than it prunes.
const MAX_TRACKED: usize = 1000;

/// Placements of one clue, each as the edges it decides (`true` for Cut,
/// `false` for Uncut), along with its cell list and canonical shape.
#[derive(Debug)]
pub(crate) struct ClueTable {
    pub(crate) placements: Vec<Vec<(EdgeId, bool)>>,
    pub(crate) cell_sets: Vec<Vec<CellId>>,
    pub(crate) canonicals: Vec<Shape>,
}

impl Solver {
    /// Build the placement tables; called once before search.
    pub(crate) fn init_clue_placement_tables(&mut self) {
        let has_clue = self.puzzle.cell_clues.iter().any(|c| {
            matches!(
                c,
                CellClue::Polyomino { .. } | CellClue::Area { .. } | CellClue::Compass { .. }
            )
        });
        if !has_clue {
            return;
        }
        let cp = self.generate_clue_placements();
        let num_clues = self.puzzle.cell_clues.len();
        let mut per_clue: Vec<Vec<&Piece>> = vec![Vec::new(); num_clues];
        for (i, piece) in &cp.placements {
            per_clue[*i].push(piece);
        }
        let n = self.grid.num_cells();
        let mut inside = vec![false; n];
        let mut tables = Vec::new();
        for (i, pieces) in per_clue.iter().enumerate() {
            if !cp.enumerated[i] {
                continue;
            }
            let poly = matches!(self.puzzle.cell_clues[i], CellClue::Polyomino { .. });
            if !poly && pieces.len() > MAX_TRACKED {
                continue;
            }
            let mut placements = Vec::with_capacity(pieces.len());
            let mut cell_sets = Vec::with_capacity(pieces.len());
            let mut canonicals = Vec::with_capacity(pieces.len());
            for piece in pieces {
                for &c in &piece.cells {
                    inside[c] = true;
                }
                let mut decided = Vec::new();
                for &c in &piece.cells {
                    for e in self.grid.cell_edges(c).into_iter().flatten() {
                        let (a, b) = self.grid.edge_cells(e);
                        let o = if a == c { b } else { a };
                        if !self.grid.cell_exists[o] {
                            continue;
                        }
                        if !inside[o] {
                            decided.push((e, true));
                        } else if c < o {
                            decided.push((e, false));
                        }
                    }
                }
                for &c in &piece.cells {
                    inside[c] = false;
                }
                // A placement already contradicting a decided edge never revives.
                if decided
                    .iter()
                    .all(|&(e, cut)| self.placement_edge_ok(e, cut))
                {
                    placements.push(decided);
                    cell_sets.push(piece.cells.clone());
                    canonicals.push(piece.canonical.clone());
                }
            }
            tables.push(ClueTable {
                placements,
                cell_sets,
                canonicals,
            });
        }
        tracing::info!(
            clues = tables.len(),
            placements = tables.iter().map(|t| t.placements.len()).sum::<usize>(),
            "clue placement tables"
        );
        self.clue_tables = std::sync::Arc::new(tables);
    }

    fn placement_edge_ok(&self, e: EdgeId, cut: bool) -> bool {
        match self.edges[e] {
            EdgeState::Unknown => true,
            EdgeState::Cut => cut,
            EdgeState::Uncut => !cut,
        }
    }

    /// Kill placements contradicting decided edges; fail when a clue has
    /// none left, and force the edges all live placements agree on.
    pub(crate) fn propagate_clue_placements(&mut self) -> Result<bool, ()> {
        let tables = self.clue_tables.clone();
        let ne = self.grid.num_edges();
        let mut progress = false;
        let mut cnt_cut = std::mem::take(&mut self.place_cnt_cut);
        let mut cnt_uncut = std::mem::take(&mut self.place_cnt_uncut);
        cnt_cut.resize(ne, 0);
        cnt_uncut.resize(ne, 0);
        let mut touched: Vec<EdgeId> = Vec::new();
        let mut result = Ok(());
        'tables: for table in tables.iter() {
            let mut live = 0u32;
            for p in &table.placements {
                if !p.iter().all(|&(e, cut)| self.placement_edge_ok(e, cut)) {
                    continue;
                }
                live += 1;
                for &(e, cut) in p {
                    if self.edges[e] != EdgeState::Unknown {
                        continue;
                    }
                    if cnt_cut[e] == 0 && cnt_uncut[e] == 0 {
                        touched.push(e);
                    }
                    if cut {
                        cnt_cut[e] += 1;
                    } else {
                        cnt_uncut[e] += 1;
                    }
                }
            }
            if live == 0 {
                result = Err(());
            }
            for &e in &touched {
                if result.is_ok() {
                    let force = if cnt_cut[e] == live {
                        Some(EdgeState::Cut)
                    } else if cnt_uncut[e] == live {
                        Some(EdgeState::Uncut)
                    } else {
                        None
                    };
                    if let Some(s) = force {
                        if self.edges[e] == EdgeState::Unknown {
                            tracing::debug!(edge = e, state = ?s, "clue placement forced");
                            if !self.set_edge(e, s) {
                                result = Err(());
                            }
                            progress = true;
                        }
                    }
                }
                cnt_cut[e] = 0;
                cnt_uncut[e] = 0;
            }
            touched.clear();
            if result.is_err() {
                break 'tables;
            }
        }
        self.place_cnt_cut = cnt_cut;
        self.place_cnt_uncut = cnt_uncut;
        result.map(|()| progress)
    }
}
