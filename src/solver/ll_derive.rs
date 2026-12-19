//! Consequences of the LL count rules and clues that the rest of the solver
//! understands: every piece has `area = etched + pristine` cells, so the
//! etched/pristine rules bound the area and the other way round, and a
//! clue that fixes one count of its piece may fix the area as well (which
//! is then added as an area clue, used by every strategy).
//!
//! Under submatch and sectioned 2 a piece is two congruent sections, one of
//! each kind, so every piece is as much etched as pristine: an area clue
//! then fixes both counts (added as area affinity clues).
//!
//! Affinity clues of one kind with distinct counts that add up to every
//! cell of that kind put exactly one of them in every piece (added as a
//! rose symbol); under sectioned 2 and the boxy rule of that kind, their
//! counts are also the sizes of the rectangles that tile those cells.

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

/// Every piece holds an etched (pristine) cell when `ranges` say so. If the
/// etched (pristine) counts the clues give are all different, no two of
/// them share a piece; if they also add up to every etched (pristine) cell
/// there is, a piece without one would leave too few cells for the rest.
/// So every piece holds exactly one of them: they act as a rose symbol,
/// which is added on a symbol no rose clue uses. Returns how many rose
/// clues were added.
pub(crate) fn add_implied_roses(
    puzzle: &mut Puzzle,
    ranges: &CountRanges,
    etched: usize,
    pristine: usize,
) -> usize {
    let mut used: u8 = 0;
    let mut rose_cells = std::collections::HashSet::new();
    for c in &puzzle.cell_clues {
        if let CellClue::Rose { cell, symbol } = *c {
            used |= 1 << symbol;
            rose_cells.insert(cell);
        }
    }
    let mut implied = Vec::new();
    for (kind, total, lo) in [
        (true, etched, ranges.etched.0),
        (false, pristine, ranges.pristine.0),
    ] {
        if lo == 0 {
            continue;
        }
        let Some(cells) = exact_affinity_cells(puzzle, kind, total) else {
            continue;
        };
        if cells.iter().any(|c| rose_cells.contains(c)) {
            continue;
        }
        let Some(symbol) = (0..8u8).find(|s| used & (1 << s) == 0) else {
            break;
        };
        used |= 1 << symbol;
        implied.extend(
            cells
                .into_iter()
                .map(|cell| CellClue::Rose { cell, symbol }),
        );
    }
    let added = implied.len();
    puzzle.cell_clues.extend(implied);
    added
}

/// The cells of the affinity clues of one kind and the counts they give,
/// if the counts are all different and add up to every cell of that kind
/// there is: then every piece with a cell of that kind holds exactly one.
fn exact_affinities(puzzle: &Puzzle, kind: bool, total: usize) -> Option<Vec<(CellId, usize)>> {
    let mut at = std::collections::BTreeMap::new();
    for c in &puzzle.cell_clues {
        let value = match c {
            CellClue::AreaAffinity { etched, value, .. } if *etched == kind => *value,
            CellClue::PolyAffinity { etched, shape, .. } if *etched == kind => shape.cells.len(),
            _ => continue,
        };
        if *at.entry(c.cell()).or_insert(value) != value {
            return None;
        }
    }
    let mut values: Vec<usize> = at.values().copied().collect();
    values.sort_unstable();
    let distinct = values.windows(2).all(|w| w[0] != w[1]);
    let exact = !values.is_empty() && distinct && values.iter().sum::<usize>() == total;
    exact.then(|| at.into_iter().collect())
}

fn exact_affinity_cells(puzzle: &Puzzle, kind: bool, total: usize) -> Option<Vec<CellId>> {
    exact_affinities(puzzle, kind, total).map(|v| v.into_iter().map(|(c, _)| c).collect())
}

fn exact_affinity_values(puzzle: &Puzzle, kind: bool, total: usize) -> Option<Vec<usize>> {
    exact_affinities(puzzle, kind, total).map(|v| v.into_iter().map(|(_, v)| v).collect())
}

/// Under sectioned 2 a piece is one etched and one pristine section; when
/// the sections of one kind must be rectangles and the affinity clues give
/// their sizes (as in `add_implied_roses`), those rectangles tile the cells
/// of that kind, one of each size. Every tiling is tried: an edge between
/// two cells of the kind is Uncut if they share a rectangle in all of them
/// and Cut if they share one in none. `Err` if there is no tiling, `Ok`
/// with no edges if there is nothing to tell or too many tilings to try.
pub(crate) fn section_tilings(
    grid: &crate::grid::Grid,
    puzzle: &Puzzle,
    edges: &[EdgeState],
) -> Result<Vec<(EdgeId, EdgeState)>, ()> {
    let mut forced = Vec::new();
    if puzzle.rules.sectioned != Some(2) {
        return Ok(forced);
    }
    for (kind, rules) in [
        (true, &puzzle.rules.etched_rules),
        (false, &puzzle.rules.pristine_rules),
    ] {
        if !rules.boxy {
            continue;
        }
        let is_kind = |c: CellId| grid.cell_exists[c] && puzzle.is_etched(c) == kind;
        let total = (0..grid.num_cells()).filter(|&c| is_kind(c)).count();
        let Some(values) = exact_affinity_values(puzzle, kind, total) else {
            continue;
        };
        let mut t = Tiling {
            grid,
            edges,
            is_kind: &is_kind,
            values: &values,
            used: vec![false; values.len()],
            owner: vec![usize::MAX; grid.num_cells()],
            same: vec![false; grid.num_edges()],
            diff: vec![false; grid.num_edges()],
            tilings: 0,
            steps: 0,
        };
        t.search(0, 0);
        if t.steps > TILING_BUDGET {
            continue;
        }
        if t.tilings == 0 {
            return Err(());
        }
        for e in 0..grid.num_edges() {
            let (a, b) = grid.edge_cells(e);
            if edges[e] != EdgeState::Unknown || !is_kind(a) || !is_kind(b) {
                continue;
            }
            match (t.same[e], t.diff[e]) {
                (true, false) => forced.push((e, EdgeState::Uncut)),
                (false, true) => forced.push((e, EdgeState::Cut)),
                _ => {}
            }
        }
    }
    Ok(forced)
}

/// Search steps `section_tilings` may take for one kind.
const TILING_BUDGET: usize = 1_000_000;

struct Tiling<'a> {
    grid: &'a crate::grid::Grid,
    edges: &'a [EdgeState],
    is_kind: &'a dyn Fn(CellId) -> bool,
    values: &'a [usize],
    used: Vec<bool>,
    /// Rectangle (its first cell) covering each cell.
    owner: Vec<usize>,
    /// Edges seen inside one rectangle, and between two.
    same: Vec<bool>,
    diff: Vec<bool>,
    tilings: usize,
    steps: usize,
}

impl Tiling<'_> {
    /// Cover the cells of the kind from `from` on (row-major), the first
    /// uncovered one being the top left corner of its rectangle.
    fn search(&mut self, from: usize, placed: usize) {
        self.steps += 1;
        if self.steps > TILING_BUDGET {
            return;
        }
        let g = self.grid;
        let Some(c) =
            (from..g.num_cells()).find(|&c| (self.is_kind)(c) && self.owner[c] == usize::MAX)
        else {
            if placed == self.values.len() {
                self.tilings += 1;
                for e in 0..g.num_edges() {
                    let (a, b) = g.edge_cells(e);
                    if (self.is_kind)(a) && (self.is_kind)(b) {
                        if self.owner[a] == self.owner[b] {
                            self.same[e] = true;
                        } else {
                            self.diff[e] = true;
                        }
                    }
                }
            }
            return;
        };
        let (r0, c0) = g.cell_pos(c);
        for i in 0..self.values.len() {
            if self.used[i] {
                continue;
            }
            let v = self.values[i];
            for h in (1..=v).filter(|&h| v.is_multiple_of(h)) {
                let w = v / h;
                if r0 + h > g.rows || c0 + w > g.cols {
                    continue;
                }
                let cells: Vec<CellId> = (r0..r0 + h)
                    .flat_map(|r| (c0..c0 + w).map(move |col| (r, col)))
                    .map(|(r, col)| g.cell_id(r, col))
                    .collect();
                let fits = cells.iter().all(|&x| {
                    let (r, col) = g.cell_pos(x);
                    (self.is_kind)(x)
                        && self.owner[x] == usize::MAX
                        && (r == r0 || self.edges[g.h_edge(r - 1, col)] != EdgeState::Cut)
                        && (col == c0 || self.edges[g.v_edge(r, col - 1)] != EdgeState::Cut)
                });
                if !fits {
                    continue;
                }
                self.used[i] = true;
                for &x in &cells {
                    self.owner[x] = c;
                }
                self.search(c + 1, placed + 1);
                for &x in &cells {
                    self.owner[x] = usize::MAX;
                }
                self.used[i] = false;
            }
        }
    }
}
