pub type CellId = usize;
pub type EdgeId = usize;
pub type VertexId = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeState {
    Unknown,
    Cut,
    Uncut,
}

/// Ordered by (height, width, cells) so canonical forms can be compared.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Shape {
    pub height: i32,
    pub width: i32,
    pub cells: Vec<(i32, i32)>,
}

#[derive(Clone, Debug, Default)]
pub struct Piece {
    pub cells: Vec<CellId>,
    pub area: usize,
    pub canonical: Shape,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CompassData {
    pub e: Option<usize>,
    pub w: Option<usize>,
    pub s: Option<usize>,
    pub n: Option<usize>,
}

/// Palisade clue: how the 4 edges around a cell are cut.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PalisadeKind {
    /// p0: no edges cut
    None,
    /// p1: exactly one edge cut
    One,
    /// p=: two opposite edges cut
    Opposite,
    /// p2: two adjacent edges cut
    Adjacent,
    /// p3: three edges cut
    Three,
    /// p4: all four edges cut
    All,
}

impl PalisadeKind {
    pub fn cut_count(self) -> usize {
        match self {
            Self::None => 0,
            Self::One => 1,
            Self::Opposite | Self::Adjacent => 2,
            Self::Three => 3,
            Self::All => 4,
        }
    }

    /// Returns (expected_cut_count, edge_mask) for a given rotation.
    /// Mask bits follow `News::into_array` order: north=0, south=1, west=2, east=3.
    /// Rotations go clockwise: north → east → south → west, so the cycle in bit positions is
    /// [0, 3, 1, 2] (north=bit0, east=bit3, south=bit1, west=bit2).
    pub fn pattern_at_rotation(self, rot: usize) -> (usize, u8) {
        // Clockwise cycle in News::into_array bit positions: north=0, east=3, south=1, west=2
        const CYCLE: [u8; 4] = [0, 3, 1, 2];
        let bit = |i: usize| -> u8 { 1 << CYCLE[i % 4] };
        match self {
            Self::None => (0, 0),
            Self::One => (1, bit(rot)),
            Self::Opposite => (2, bit(rot) | bit(rot + 2)),
            Self::Adjacent => (2, bit(rot) | bit(rot + 1)),
            Self::Three => (3, 0xF & !bit(rot)),
            Self::All => (4, 0xF),
        }
    }
}

/// Balance clue: etched cells against pristine cells in the piece.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BalanceKind {
    /// `(`: more etched cells
    MoreEtched,
    /// `)`: fewer etched cells
    FewerEtched,
    /// `()`: exactly half etched
    Half,
}

impl BalanceKind {
    pub fn holds(self, etched: usize, area: usize) -> bool {
        let pristine = area - etched;
        match self {
            Self::MoreEtched => etched > pristine,
            Self::FewerEtched => etched < pristine,
            Self::Half => etched == pristine,
        }
    }
}

/// Anchor clue: the side of the glass the piece must touch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Direction {
    North,
    East,
    South,
    West,
}

/// Calipers clue: the aspect of the piece's bounding box.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CalipersKind {
    /// `<!>`: taller than wide
    Tall,
    /// `<->`: wider than tall
    Wide,
    /// `<#>`: square
    Square,
}

impl CalipersKind {
    pub fn holds(self, height: usize, width: usize) -> bool {
        match self {
            Self::Tall => height > width,
            Self::Wide => width > height,
            Self::Square => width == height,
        }
    }
}

#[derive(Clone, Debug)]
pub enum CellClue {
    Area {
        cell: CellId,
        value: usize,
    },
    Rose {
        cell: CellId,
        symbol: u8,
    },
    Polyomino {
        cell: CellId,
        shape: Shape,
    },
    Palisade {
        cell: CellId,
        kind: PalisadeKind,
    },
    Compass {
        cell: CellId,
        compass: CompassData,
    },
    Balance {
        cell: CellId,
        kind: BalanceKind,
    },
    Anchor {
        cell: CellId,
        dir: Direction,
    },
    Calipers {
        cell: CellId,
        kind: CalipersKind,
    },
    /// Replica letter, 0 = `A`.
    Replica {
        cell: CellId,
        letter: u8,
    },
    /// Area affinity: the piece has `value` etched (`N)`) or pristine
    /// (`(N`) cells.
    AreaAffinity {
        cell: CellId,
        etched: bool,
        value: usize,
    },
    /// Polyomino affinity: the etched (`<shape>)`) or pristine (`(<shape>`)
    /// cells of the piece, taken together, form `shape` (possibly
    /// disconnected; rotation and reflection allowed).
    PolyAffinity {
        cell: CellId,
        etched: bool,
        shape: Shape,
    },
    /// Balloon: the piece does not touch the glass on this side.
    Balloon {
        cell: CellId,
        dir: Direction,
    },
}

impl CellClue {
    pub fn cell(&self) -> CellId {
        match self {
            Self::Area { cell, .. }
            | Self::Rose { cell, .. }
            | Self::Polyomino { cell, .. }
            | Self::Palisade { cell, .. }
            | Self::Compass { cell, .. }
            | Self::Balance { cell, .. }
            | Self::Anchor { cell, .. }
            | Self::Calipers { cell, .. }
            | Self::Replica { cell, .. }
            | Self::AreaAffinity { cell, .. }
            | Self::PolyAffinity { cell, .. }
            | Self::Balloon { cell, .. } => *cell,
        }
    }

    /// An LL clue decided by its piece alone (`Solver::ll_clue_holds`).
    pub fn is_ll_piece_clue(&self) -> bool {
        matches!(
            self,
            Self::Balance { .. }
                | Self::Anchor { .. }
                | Self::Calipers { .. }
                | Self::AreaAffinity { .. }
                | Self::PolyAffinity { .. }
                | Self::Balloon { .. }
        )
    }
}

/// Edge clue: semantic meaning of a cut edge.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeClueKind {
    Delta,
    Gemini,
    /// true = cell with smaller row/col index has smaller area
    Inequality {
        smaller_first: bool,
    },
    Diff {
        value: usize,
    },
}

#[derive(Clone, Debug)]
pub struct EdgeClue {
    pub edge: EdgeId,
    pub kind: EdgeClueKind,
}

#[derive(Clone, Debug)]
pub struct VertexClue {
    pub vertex: VertexId,
    pub value: usize,
}

/// Crossbridge at a vertex, joining diagonal cells into one piece.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BridgeKind {
    /// `/`: upper-right and lower-left
    Slash,
    /// `\`: upper-left and lower-right
    Backslash,
    /// `X`: both
    Both,
}

#[derive(Clone, Debug)]
pub struct Crossbridge {
    pub vertex: VertexId,
    pub kind: BridgeKind,
}

/// LL rules on the etched or the pristine cells: every such section is
/// (not) rectangular, and every piece has at least/at most so many such
/// cells in total.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EtchRules {
    pub boxy: bool,
    pub non_boxy: bool,
    pub minimum: Option<usize>,
    pub maximum: Option<usize>,
}

impl EtchRules {
    pub fn any(&self) -> bool {
        *self != Self::default()
    }
}

#[derive(Clone, Debug, Default)]
pub struct GlobalRules {
    pub shape_bank: Vec<Shape>,
    pub minimum: Option<usize>,
    pub maximum: Option<usize>,
    pub mingle_shape: bool,
    pub size_separation: bool,
    pub mismatch: bool,
    pub match_all: bool,
    pub solitude: bool,
    pub boxy: bool,
    pub non_boxy: bool,
    pub bricky: bool,
    pub loopy: bool,
    /// Every section of a piece has the same shape.
    pub submatch: bool,
    /// Every piece consists of exactly this many sections.
    pub sectioned: Option<usize>,
    /// Shape comparisons between pieces also compare etching.
    pub meticulous: bool,
    pub etched_rules: EtchRules,
    pub pristine_rules: EtchRules,
}

#[derive(Clone, Debug, Default)]
pub struct Puzzle {
    pub cell_clues: Vec<CellClue>,
    pub edge_clues: Vec<EdgeClue>,
    pub vertex_clues: Vec<VertexClue>,
    pub crossbridges: Vec<Crossbridge>,
    /// Etched cells (empty when there are none).
    pub etched: Vec<bool>,
    pub rules: GlobalRules,
}

impl Puzzle {
    pub fn is_etched(&self, c: CellId) -> bool {
        self.etched.get(c).copied().unwrap_or(false)
    }

    /// Whether the puzzle uses any clue or rule of the first DLC (LL),
    /// which only some solver paths understand.
    pub fn uses_ll(&self) -> bool {
        !self.crossbridges.is_empty()
            || self.rules.submatch
            || self.rules.sectioned.is_some()
            || self.rules.meticulous
            || self.rules.etched_rules.any()
            || self.rules.pristine_rules.any()
            || self
                .cell_clues
                .iter()
                .any(|c| c.is_ll_piece_clue() || matches!(c, CellClue::Replica { .. }))
    }
}
