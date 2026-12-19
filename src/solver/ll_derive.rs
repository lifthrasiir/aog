//! Consequences of the LL count rules and clues that the rest of the solver
//! understands: every piece has `area = etched + pristine` cells, so the
//! etched/pristine rules bound the area and the other way round, and a
//! clue that fixes one count of its piece may fix the area as well (which
//! is then added as an area clue, used by every strategy).
//!
//! Under submatch and sectioned 2 a piece is two congruent sections, one of
//! each kind, so every piece is as much etched as pristine: an area clue
//! then fixes both counts (added as area affinity clues).

use crate::types::*;

/// Ranges (inclusive) of the area, etched and pristine cell counts every
/// piece must have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CountRanges {
    pub(crate) area: (usize, usize),
    pub(crate) etched: (usize, usize),
    pub(crate) pristine: (usize, usize),
    /// Every piece has as many etched as pristine cells.
    pub(crate) half: bool,
}

impl CountRanges {
    /// Tighten `area` (from the area rules) with the etched/pristine rules,
    /// sectioned and the numbers of etched and pristine cells there are.
    pub(crate) fn new(
        rules: &GlobalRules,
        area: (usize, usize),
        etched: usize,
        pristine: usize,
    ) -> Self {
        let range = |er: &EtchRules, have: usize| {
            (
                er.minimum.unwrap_or(0),
                er.maximum.unwrap_or(have).min(have),
            )
        };
        let mut r = CountRanges {
            area,
            etched: range(&rules.etched_rules, etched),
            pristine: range(&rules.pristine_rules, pristine),
            half: rules.submatch && rules.sectioned == Some(2),
        };
        // Two sections or more: both kinds, and a cell per section.
        if let Some(n) = rules.sectioned.filter(|&n| n >= 2) {
            r.etched.0 = r.etched.0.max(1);
            r.pristine.0 = r.pristine.0.max(1);
            r.area.0 = r.area.0.max(n);
        }
        loop {
            let old = r;
            r.area.0 = r.area.0.max(r.etched.0 + r.pristine.0);
            r.area.1 = r.area.1.min(r.etched.1 + r.pristine.1);
            r.etched.0 = r.etched.0.max(r.area.0.saturating_sub(r.pristine.1));
            r.etched.1 = r.etched.1.min(r.area.1.saturating_sub(r.pristine.0));
            r.pristine.0 = r.pristine.0.max(r.area.0.saturating_sub(r.etched.1));
            r.pristine.1 = r.pristine.1.min(r.area.1.saturating_sub(r.etched.0));
            if r.half {
                let lo = r.etched.0.max(r.pristine.0).max(r.area.0.div_ceil(2));
                let hi = r.etched.1.min(r.pristine.1).min(r.area.1 / 2);
                r.etched = (lo, hi);
                r.pristine = (lo, hi);
                r.area = (r.area.0.max(2 * lo), r.area.1.min(2 * hi));
            }
            if r == old {
                return r;
            }
        }
    }

    /// The area of the piece holding `clue`, if the clue and the ranges fix it.
    pub(crate) fn clue_area(&self, clue: &CellClue) -> Option<usize> {
        let other = |etched: bool| if etched { self.pristine } else { self.etched };
        let (lo, hi) = match clue {
            CellClue::AreaAffinity { value, .. } if self.half => (2 * value, 2 * value),
            CellClue::PolyAffinity { shape, .. } if self.half => {
                (2 * shape.cells.len(), 2 * shape.cells.len())
            }
            CellClue::AreaAffinity { etched, value, .. } => {
                let o = other(*etched);
                (value + o.0, value + o.1)
            }
            CellClue::PolyAffinity { etched, shape, .. } => {
                let o = other(*etched);
                (shape.cells.len() + o.0, shape.cells.len() + o.1)
            }
            CellClue::Balance {
                kind: BalanceKind::Half,
                ..
            } => {
                // As many of each: twice a count both ranges admit.
                let lo = self.etched.0.max(self.pristine.0);
                let hi = self.etched.1.min(self.pristine.1);
                (2 * lo, 2 * hi)
            }
            _ => return None,
        };
        let (lo, hi) = (lo.max(self.area.0), hi.min(self.area.1));
        (lo == hi).then_some(lo)
    }
}

/// Add an area clue for every LL clue whose piece area `ranges` fix.
/// Returns how many were added.
pub(crate) fn add_implied_areas(puzzle: &mut Puzzle, ranges: &CountRanges) -> usize {
    let has_area: std::collections::HashSet<CellId> = puzzle
        .cell_clues
        .iter()
        .filter(|c| matches!(c, CellClue::Area { .. }))
        .map(|c| c.cell())
        .collect();
    let implied: Vec<CellClue> = puzzle
        .cell_clues
        .iter()
        .filter(|c| !has_area.contains(&c.cell()))
        .filter_map(|c| {
            ranges.clue_area(c).map(|value| CellClue::Area {
                cell: c.cell(),
                value,
            })
        })
        .collect();
    let added = implied.len();
    puzzle.cell_clues.extend(implied);
    added
}

/// Under `ranges.half`, add area affinity clues of both kinds (half the
/// area each) for every area clue. Returns how many were added.
pub(crate) fn add_implied_affinities(puzzle: &mut Puzzle, ranges: &CountRanges) -> usize {
    if !ranges.half {
        return 0;
    }
    let have: std::collections::HashSet<(CellId, bool)> = puzzle
        .cell_clues
        .iter()
        .filter_map(|c| match c {
            CellClue::AreaAffinity { cell, etched, .. } => Some((*cell, *etched)),
            _ => None,
        })
        .collect();
    let mut implied = Vec::new();
    for c in &puzzle.cell_clues {
        if let CellClue::Area { cell, value } = *c {
            // An odd area has no solution: these two then disagree.
            for (etched, value) in [(true, value / 2), (false, value - value / 2)] {
                if !have.contains(&(cell, etched)) {
                    implied.push(CellClue::AreaAffinity {
                        cell,
                        etched,
                        value,
                    });
                }
            }
        }
    }
    let added = implied.len();
    puzzle.cell_clues.extend(implied);
    added
}
