//! Converter from the game's native `.puz` format into the solver's text format.
//!
//! A `.puz` file has a header (`VERSION`, `DIFFICULTY`, `SHAPE <id> <height>`
//! followed by the shape rows, `SHAPE_BANK <ids>`, `DIMENSIONS <cols> <rows>`,
//! `AREA_*` bounds and bare rule flags), then a `PUZZLE` grid and optionally a
//! `SOLUTION` grid.  Grid lines alternate between edge lines (vertex char plus
//! a 2-char segment per column) and cell lines (separator char plus a cell
//! token, usually 2 chars wide; compass tokens and `S<nn>` are wider).
//!
//! Token mapping (verified against the solutions shipped with puzzles):
//! `=`/`!` gemini/delta, `^^ vv < >` inequality, digit separators difference,
//! `#` pre-cut, vertex digits watchtower, `P1`-`P5` rose A-E, `S<n>` the
//! polyomino `SHAPE n`, `F0 F1 F2 F3 F4 F7` = `p0 p1 p= p3 p4 p2`, compass
//! `U/D/L/R` = `N/S/W/E`, two digits an area number.  Missing cells are blank.
//!
//! The LL DLC adds a `CELL_TYPES` grid between `PUZZLE` and `SOLUTION` (`#`
//! etched, `.` pristine, blank missing), crossbridges as `X` vertices, and
//! cell tokens `B+ B- B=` balance `( ) ()`, `AV AH AS` calipers `<!> <-> <#>`,
//! `C<letter>` replica, `EU ED EL ER` anchors `^ v < >`, lowercase `Eu Ed El
//! Er` balloons, `<NN>S`/`<NN>U` area affinity `N)`/`(N` and
//! `S<n>S`/`S<n>U` polyomino affinity (etched/pristine); `SHADED` and
//! `UNSHADED` in rule names mean etched and pristine.

use crate::polyomino;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug)]
pub struct PuzError(String);

impl fmt::Display for PuzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid .puz input: {}", self.0)
    }
}

impl std::error::Error for PuzError {}

macro_rules! err {
    ($($arg:tt)*) => { Err(PuzError(format!($($arg)*))) };
}

/// Whether the raw input looks like a `.puz` file: its first non-blank line
/// is `VERSION <n>`, which is never valid in the text format.
pub fn looks_like_puz(bytes: &[u8]) -> bool {
    let text = latin1(bytes);
    let Some(first) = text.lines().map(str::trim).find(|l| !l.is_empty()) else {
        return false;
    };
    let mut w = first.split_whitespace();
    w.next() == Some("VERSION")
        && w.next()
            .is_some_and(|v| v.bytes().all(|b| b.is_ascii_digit()))
        && w.next().is_none()
}

/// The game writes plain ASCII; decode as Latin-1 so stray bytes never fail.
pub fn latin1(bytes: &[u8]) -> String {
    bytes.iter().map(|&b| b as char).collect()
}

const FLAG_RULES: &[(&str, &str)] = &[
    ("ALL_SHAPES_DIFFERENT", "mismatch"),
    ("ALL_SHAPES_SAME", "match"),
    ("ADJACENT_SIZES_DIFFERENT", "size separation"),
    ("NO_4_WAY_INTERSECTIONS", "bricky"),
    ("NO_3_WAY_INTERSECTIONS", "loopy"),
    ("NO_RECTANGLES", "non-boxy"),
    ("ONLY_RECTANGLES", "boxy"),
    ("ONE_SYMBOL_PER_REGION", "solitude"),
    ("ADJACENT_SHAPES_DIFFERENT", "mingle shape"),
    ("PEDANTIC", "meticulous"),
    ("ALL_SUBREGION_SHAPES_SAME", "submatch"),
    ("ONLY_SHADED_RECTANGLES", "etched boxy"),
    ("NO_SHADED_RECTANGLES", "etched non-boxy"),
    ("ONLY_UNSHADED_RECTANGLES", "pristine boxy"),
    ("NO_UNSHADED_RECTANGLES", "pristine non-boxy"),
];

/// Header rules with one numeric argument.
const ARG_RULES: &[(&str, &str)] = &[
    ("SUBREGION_COUNT", "sectioned"),
    ("SHADED_AREA_EQUALS", "etched precision"),
    ("SHADED_AREA_AT_LEAST", "etched minimum"),
    ("SHADED_AREA_AT_MOST", "etched maximum"),
    ("UNSHADED_AREA_EQUALS", "pristine precision"),
    ("UNSHADED_AREA_AT_LEAST", "pristine minimum"),
    ("UNSHADED_AREA_AT_MOST", "pristine maximum"),
];

/// Character at `i`, or a space past the end of the line.
fn at(l: &[char], i: usize) -> char {
    l.get(i).copied().unwrap_or(' ')
}

fn slice(l: &[char], a: usize, b: usize) -> String {
    (a..b).map(|i| at(l, i)).collect()
}

/// Matches `U\d*D\d*L\d*R\d*` at `p`; returns the token length and the four
/// (possibly empty) numbers.
fn match_compass(l: &[char], p: usize) -> Option<(usize, [String; 4])> {
    let mut q = p;
    let mut groups: [String; 4] = Default::default();
    for (k, letter) in ['U', 'D', 'L', 'R'].into_iter().enumerate() {
        if at(l, q) != letter {
            return None;
        }
        q += 1;
        while at(l, q).is_ascii_digit() {
            groups[k].push(at(l, q));
            q += 1;
        }
    }
    Some((q - p, groups))
}

type Cuts = Vec<Vec<bool>>;

struct Puz {
    rows: usize,
    cols: usize,
    difficulty: Option<String>,
    comments: Vec<String>,
    shapes: BTreeMap<usize, Vec<String>>,
    bank: Vec<usize>,
    /// Rules in file order: a bare flag, or an `ARG_RULES` key with its number.
    flags: Vec<(String, Option<usize>)>,
    area_equals: Option<usize>,
    area_at_least: Option<usize>,
    area_at_most: Option<usize>,
    /// Raw cell token, blank for a missing cell.
    cell: Vec<Vec<String>>,
    /// Etched cells (`CELL_TYPES`).
    etched: Vec<Vec<bool>>,
    /// Separator between (r, c-1) and (r, c), c in 0..=cols.
    vsep: Vec<Vec<char>>,
    /// Segment between (r-1, c) and (r, c), r in 0..=rows.
    hsep: Vec<Vec<String>>,
    /// Vertex at grid point (r, c).
    vert: Vec<Vec<char>>,
    /// Solution cuts with the same indexing as `vsep` / `hsep`.
    sol: Option<(Cuts, Cuts)>,
}

impl Puz {
    fn parse(text: &str) -> Result<Puz, PuzError> {
        let lines: Vec<&str> = text.split('\n').map(|l| l.trim_end_matches('\r')).collect();
        let mut p = Puz {
            rows: 0,
            cols: 0,
            difficulty: None,
            comments: vec![],
            shapes: BTreeMap::new(),
            bank: vec![],
            flags: vec![],
            area_equals: None,
            area_at_least: None,
            area_at_most: None,
            cell: vec![],
            etched: vec![],
            vsep: vec![],
            hsep: vec![],
            vert: vec![],
            sol: None,
        };
        let num = |s: Option<&str>, line: &str| -> Result<usize, PuzError> {
            match s.and_then(|s| s.parse().ok()) {
                Some(n) => Ok(n),
                None => err!("bad number in header line {line:?}"),
            }
        };
        let mut have_dims = false;
        let mut i = 0;
        while i < lines.len() && lines[i].trim_end() != "PUZZLE" {
            let line = lines[i].trim_end();
            i += 1;
            let w: Vec<&str> = line.split_whitespace().collect();
            let Some(&k) = w.first() else { continue };
            match k {
                "SHAPE" => {
                    let id = num(w.get(1).copied(), line)?;
                    let h = num(w.get(2).copied(), line)?;
                    if i + h > lines.len() {
                        return err!("truncated SHAPE {id}");
                    }
                    p.shapes
                        .insert(id, lines[i..i + h].iter().map(|s| s.to_string()).collect());
                    i += h;
                }
                "SHAPE_BANK" => {
                    p.bank = w[1..]
                        .iter()
                        .map(|s| num(Some(s), line))
                        .collect::<Result<_, _>>()?;
                }
                "DIMENSIONS" => {
                    p.cols = num(w.get(1).copied(), line)?;
                    p.rows = num(w.get(2).copied(), line)?;
                    have_dims = true;
                }
                "AREA_EQUALS" => p.area_equals = Some(num(w.get(1).copied(), line)?),
                "AREA_AT_LEAST" => p.area_at_least = Some(num(w.get(1).copied(), line)?),
                "AREA_AT_MOST" => p.area_at_most = Some(num(w.get(1).copied(), line)?),
                "DIFFICULTY" => p.difficulty = Some(line[k.len()..].trim().to_string()),
                "COMMENT" => p.comments.push(line[k.len()..].trim().to_string()),
                "VERSION" | "PUZZLE_VERSION" => {}
                _ if ARG_RULES.iter().any(|(r, _)| *r == k) => {
                    p.flags
                        .push((k.to_string(), Some(num(w.get(1).copied(), line)?)));
                }
                _ if w.len() == 1
                    && k.bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') =>
                {
                    p.flags.push((k.to_string(), None));
                }
                _ => return err!("unknown header line {line:?}"),
            }
        }
        if i >= lines.len() {
            return err!("no PUZZLE section");
        }
        if !have_dims || p.rows == 0 || p.cols == 0 {
            return err!("missing or empty DIMENSIONS");
        }
        i += 1;
        let n = 2 * p.rows + 1;
        if i + n > lines.len() {
            return err!("truncated puzzle");
        }
        let grid: Vec<Vec<char>> = lines[i..i + n]
            .iter()
            .map(|l| l.chars().collect())
            .collect();
        i += n;
        while i < lines.len() && lines[i].trim_end().is_empty() {
            i += 1;
        }
        p.parse_grid(&grid)?;
        p.etched = vec![vec![false; p.cols]; p.rows];
        if i < lines.len() && lines[i].trim_end() == "CELL_TYPES" {
            if i + 1 + p.rows > lines.len() {
                return err!("truncated CELL_TYPES");
            }
            for r in 0..p.rows {
                let l: Vec<char> = lines[i + 1 + r].chars().collect();
                for c in 0..p.cols {
                    match at(&l, c) {
                        '#' => p.etched[r][c] = true,
                        '.' | ' ' => {}
                        ch => return err!("unknown cell type {ch:?}"),
                    }
                }
            }
            i += 1 + p.rows;
            while i < lines.len() && lines[i].trim_end().is_empty() {
                i += 1;
            }
        }
        if i < lines.len() && lines[i].trim_end() == "SOLUTION" && i + 1 + n <= lines.len() {
            let sol: Vec<Vec<char>> = lines[i + 1..i + 1 + n]
                .iter()
                .map(|l| l.chars().collect())
                .collect();
            p.parse_solution(&sol);
        }
        Ok(p)
    }

    fn parse_grid(&mut self, pz: &[Vec<char>]) -> Result<(), PuzError> {
        let (rr, cc) = (self.rows, self.cols);
        self.vert = vec![vec![' '; cc + 1]; rr + 1];
        self.hsep = vec![vec![String::new(); cc]; rr + 1];
        for r in 0..=rr {
            let l = &pz[2 * r];
            if l.iter().skip(3 * cc + 1).any(|ch| !ch.is_whitespace()) {
                return err!("edge line {} is too wide", 2 * r);
            }
            for c in 0..=cc {
                self.vert[r][c] = at(l, 3 * c);
            }
            for c in 0..cc {
                self.hsep[r][c] = slice(l, 3 * c + 1, 3 * c + 3);
            }
        }
        self.cell = vec![vec![String::new(); cc]; rr];
        self.vsep = vec![vec![' '; cc + 1]; rr];
        for r in 0..rr {
            let l = &pz[2 * r + 1];
            let mut p = 0;
            for c in 0..=cc {
                // A difference clue following a token that ends in digits
                // (`S<n>`, compass) is prefixed with `-`, as in `S1-018`.
                if at(l, p) == '-' && at(l, p + 1).is_ascii_digit() {
                    p += 1;
                }
                self.vsep[r][c] = at(l, p);
                p += 1;
                if c == cc {
                    break;
                }
                let tok = if let Some((len, _)) = match_compass(l, p) {
                    slice(l, p, p + len)
                } else if at(l, p) == 'S'
                    && at(l, p + 1).is_ascii_digit()
                    && at(l, p + 2).is_ascii_digit()
                    && self
                        .shapes
                        .contains_key(&slice(l, p + 1, p + 3).parse::<usize>().unwrap())
                {
                    slice(l, p, p + 3)
                } else {
                    slice(l, p, p + 2)
                };
                // Affinity suffix: `S<n>S`, `S<n>U`, `<NN>S`, `<NN>U`.
                let tc: Vec<char> = tok.chars().collect();
                let tok = if matches!(at(l, p + tc.len()), 'S' | 'U')
                    && (tc[0] == 'S' || tc[0].is_ascii_digit())
                    && tc[1..].iter().all(char::is_ascii_digit)
                {
                    slice(l, p, p + tc.len() + 1)
                } else {
                    tok
                };
                p += tok.chars().count();
                self.cell[r][c] = tok;
            }
            if l.iter().skip(p).any(|ch| !ch.is_whitespace()) {
                return err!("trailing garbage in cell row {r}");
            }
        }
        Ok(())
    }

    fn parse_solution(&mut self, sol: &[Vec<char>]) {
        let (rr, cc) = (self.rows, self.cols);
        let mut sv = vec![vec![false; cc + 1]; rr];
        let mut sh = vec![vec![false; cc]; rr + 1];
        for r in 0..rr {
            for c in 0..=cc {
                sv[r][c] = at(&sol[2 * r + 1], 3 * c) == '#';
            }
        }
        for r in 0..=rr {
            for c in 0..cc {
                sh[r][c] = slice(&sol[2 * r], 3 * c + 1, 3 * c + 3) == "##";
            }
        }
        self.sol = Some((sv, sh));
    }

    fn exists(&self, r: usize, c: usize) -> bool {
        !self.cell[r][c].trim().is_empty()
    }

    /// Piece id per cell (None for missing cells) under the solution cuts.
    fn pieces(&self) -> Option<Vec<Vec<Option<usize>>>> {
        let (sv, sh) = self.sol.as_ref()?;
        let (rr, cc) = (self.rows, self.cols);
        let mut pid = vec![vec![None; cc]; rr];
        let mut n = 0;
        for r0 in 0..rr {
            for c0 in 0..cc {
                if !self.exists(r0, c0) || pid[r0][c0].is_some() {
                    continue;
                }
                pid[r0][c0] = Some(n);
                let mut st = vec![(r0, c0)];
                while let Some((r, c)) = st.pop() {
                    let mut nbrs = vec![];
                    if c + 1 < cc && !sv[r][c + 1] {
                        nbrs.push((r, c + 1));
                    }
                    if c > 0 && !sv[r][c] {
                        nbrs.push((r, c - 1));
                    }
                    if r + 1 < rr && !sh[r + 1][c] {
                        nbrs.push((r + 1, c));
                    }
                    if r > 0 && !sh[r][c] {
                        nbrs.push((r - 1, c));
                    }
                    // Crossbridges at the four corners.
                    for (dr, dc) in [(-1isize, -1isize), (-1, 1), (1, -1), (1, 1)] {
                        let (vr, vc) = (r + (dr > 0) as usize, c + (dc > 0) as usize);
                        let (r2, c2) = (r as isize + dr, c as isize + dc);
                        if self.vert[vr][vc] == 'X'
                            && r2 >= 0
                            && c2 >= 0
                            && (r2 as usize) < rr
                            && (c2 as usize) < cc
                        {
                            nbrs.push((r2 as usize, c2 as usize));
                        }
                    }
                    for (r2, c2) in nbrs {
                        if self.exists(r2, c2) && pid[r2][c2].is_none() {
                            pid[r2][c2] = Some(n);
                            st.push((r2, c2));
                        }
                    }
                }
                n += 1;
            }
        }
        Some(pid)
    }
}

fn shape_cells(lines: &[String]) -> Vec<(i32, i32)> {
    let mut cells = vec![];
    for (r, l) in lines.iter().enumerate() {
        for (c, ch) in l.chars().enumerate() {
            if ch == '#' {
                cells.push((r as i32, c as i32));
            }
        }
    }
    cells
}

fn shape_text(lines: &[String]) -> Vec<String> {
    let s = polyomino::make_shape(&shape_cells(lines));
    (0..s.height)
        .map(|r| {
            (0..s.width)
                .map(|c| if s.cells.contains(&(r, c)) { '#' } else { '.' })
                .collect()
        })
        .collect()
}

fn addr(r: usize, c: usize) -> String {
    format!("{}{}", (b'a' + r as u8) as char, c + 1)
}

fn center(s: &str, n: usize, fill: char) -> String {
    let len = s.chars().count();
    let left = n.saturating_sub(len) / 2;
    let right = n.saturating_sub(len + left);
    format!(
        "{}{s}{}",
        fill.to_string().repeat(left),
        fill.to_string().repeat(right)
    )
}

/// Converts `.puz` text into the solver's text format.  `src` is shown in
/// the leading comment.  The embedded solution, if any, becomes the usual
/// solution comment block.
pub fn convert(text: &str, src: &str) -> Result<String, PuzError> {
    let p = Puz::parse(text)?;
    let (rr, cc) = (p.rows, p.cols);
    let rows: Vec<usize> = (0..rr)
        .filter(|&r| (0..cc).any(|c| p.exists(r, c)))
        .collect();
    let cols: Vec<usize> = (0..cc)
        .filter(|&c| (0..rr).any(|r| p.exists(r, c)))
        .collect();
    let (Some(&r0), Some(&c0)) = (rows.first(), cols.first()) else {
        return err!("no cells");
    };
    let (nr, nc) = (rows.last().unwrap() + 1 - r0, cols.last().unwrap() + 1 - c0);
    if nr > 26 {
        return err!("too many rows ({nr})");
    }
    let e = |r: isize, c: isize| -> bool {
        r >= 0
            && c >= 0
            && (r as usize) < nr
            && (c as usize) < nc
            && p.exists(r as usize + r0, c as usize + c0)
    };

    // Cell contents.
    let mut supp: Vec<String> = vec![];
    let mut content = vec![vec![String::new(); nc]; nr];
    for r in 0..nr {
        for c in 0..nc {
            if !e(r as isize, c as isize) {
                continue;
            }
            let t = &p.cell[r + r0][c + c0];
            let tc: Vec<char> = t.chars().collect();
            let s = match t.as_str() {
                ".." => "_".to_string(),
                "F0" => "p0".to_string(),
                "F1" => "p1".to_string(),
                "F2" => "p=".to_string(),
                "F3" => "p3".to_string(),
                "F4" => "p4".to_string(),
                "F7" => "p2".to_string(),
                _ if tc.len() == 2 && tc[0] == 'P' && ('1'..='5').contains(&tc[1]) => {
                    ((b'A' + (tc[1] as u8 - b'1')) as char).to_string()
                }
                "B+" => "(".to_string(),
                "B-" => ")".to_string(),
                "B=" => "()".to_string(),
                "AV" => "<!>".to_string(),
                "AH" => "<->".to_string(),
                "AS" => "<#>".to_string(),
                _ if tc.len() == 2 && tc[0] == 'C' && tc[1].is_ascii_uppercase() => {
                    format!("[{}]", tc[1])
                }
                _ if tc.len() == 2 && tc[0] == 'E' && "UDLRudlr".contains(tc[1]) => {
                    let dir = match tc[1].to_ascii_uppercase() {
                        'U' => '^',
                        'D' => 'v',
                        'L' => '<',
                        _ => '>',
                    };
                    if tc[1].is_ascii_lowercase() {
                        format!("!{dir}")
                    } else {
                        dir.to_string()
                    }
                }
                _ if tc.len() == 2 && tc.iter().all(char::is_ascii_digit) => {
                    t.parse::<usize>().unwrap().to_string()
                }
                _ if tc.len() == 3
                    && tc[..2].iter().all(char::is_ascii_digit)
                    && matches!(tc[2], 'S' | 'U') =>
                {
                    let n: usize = t[..2].parse().unwrap();
                    if tc[2] == 'S' {
                        format!("{n})")
                    } else {
                        format!("({n}")
                    }
                }
                _ if tc.len() >= 2
                    && tc[0] == 'S'
                    && tc[1].is_ascii_digit()
                    && tc[1..tc.len() - 1].iter().all(char::is_ascii_digit)
                    && (tc[tc.len() - 1].is_ascii_digit()
                        || matches!(tc[tc.len() - 1], 'S' | 'U')) =>
                {
                    // Plain polyomino, or affinity with an `S`/`U` suffix.
                    let (digits, aff) = match tc[tc.len() - 1] {
                        'S' => (&t[1..t.len() - 1], Some(')')),
                        'U' => (&t[1..t.len() - 1], Some('(')),
                        _ => (&t[1..], None),
                    };
                    let id: usize = digits.parse().unwrap();
                    let Some(lines) = p.shapes.get(&id) else {
                        return err!("cell {} refers to unknown SHAPE {id}", addr(r, c));
                    };
                    let shape = polyomino::make_shape(&shape_cells(lines));
                    if shape.cells.is_empty() {
                        return err!("SHAPE {id} is empty");
                    }
                    let (pre, post) = match aff {
                        Some('(') => ("(", ""),
                        Some(_) => ("", ")"),
                        None => ("", ""),
                    };
                    match polyomino::shape_name(&shape) {
                        Some(name) => format!("{pre}{name}{post}"),
                        None => {
                            supp.push(format!("cell {} {pre}poly{post}", addr(r, c)));
                            supp.extend(shape_text(lines));
                            supp.push(String::new());
                            "_".to_string()
                        }
                    }
                }
                _ => match match_compass(&tc, 0) {
                    Some((len, groups)) if len == tc.len() => {
                        let s: String = ['N', 'S', 'W', 'E']
                            .iter()
                            .zip(&groups)
                            .filter(|(_, v)| !v.is_empty())
                            .map(|(d, v)| format!("{d}{v}"))
                            .collect();
                        if s.is_empty() {
                            "c".to_string()
                        } else {
                            s
                        }
                    }
                    _ => return err!("unknown cell token {t:?}"),
                },
            };
            content[r][c] = if p.etched[r + r0][c + c0] {
                format!("%{s}%")
            } else {
                s
            };
        }
    }

    // Vertical separators: vs[r][c] between (r, c-1) and (r, c).
    let mut vs = vec![vec![" ".to_string(); nc + 1]; nr];
    for r in 0..nr {
        for c in 0..=nc {
            let (a, b) = (e(r as isize, c as isize - 1), e(r as isize, c as isize));
            if !(a || b) {
                continue;
            }
            vs[r][c] = if !(a && b) {
                "|".to_string()
            } else {
                match p.vsep[r + r0][c + c0] {
                    '|' => ".".to_string(),
                    '#' => "|".to_string(),
                    '=' => "g".to_string(),
                    '!' => "d".to_string(),
                    ch @ ('<' | '>') => ch.to_string(),
                    ch if ch.is_ascii_digit() => format!("<{ch}>"),
                    ch => return err!("unknown vertical separator {ch:?}"),
                }
            };
        }
    }
    // Horizontal segments: hs[r][c] between (r-1, c) and (r, c).
    let mut hs: Vec<Vec<Option<String>>> = vec![vec![None; nc]; nr + 1];
    for r in 0..=nr {
        for c in 0..nc {
            let (a, b) = (e(r as isize - 1, c as isize), e(r as isize, c as isize));
            if !(a || b) {
                continue;
            }
            hs[r][c] = Some(if !(a && b) {
                "-".to_string()
            } else {
                let t = &p.hsep[r + r0][c + c0];
                let tc: Vec<char> = t.chars().collect();
                match t.as_str() {
                    "--" => ".".to_string(),
                    "##" => "-".to_string(),
                    "==" => "g".to_string(),
                    "!!" => "d".to_string(),
                    "^^" => "^".to_string(),
                    "vv" => "v".to_string(),
                    _ if tc[0] == '-' && tc[1].is_ascii_digit() => format!("<{}>", tc[1]),
                    _ => return err!("unknown horizontal segment {t:?}"),
                }
            });
        }
    }
    // Vertices.
    let mut vx: Vec<Vec<Option<char>>> = vec![vec![None; nc + 1]; nr + 1];
    for r in 0..=nr {
        for c in 0..=nc {
            let (ri, ci) = (r as isize, c as isize);
            if ![(-1, -1), (-1, 0), (0, -1), (0, 0)]
                .iter()
                .any(|&(dr, dc)| e(ri + dr, ci + dc))
            {
                continue;
            }
            vx[r][c] = Some(match p.vert[r + r0][c + c0] {
                '+' | ' ' => '+',
                '1' => '!',
                '2' => '@',
                '3' => '#',
                '4' => '$',
                'X' => 'X',
                ch => return err!("unknown vertex {ch:?}"),
            });
        }
    }
    for r in 0..=nr {
        for c in 0..=nc {
            // Needed when the vertex terminates a horizontal segment.
            if vx[r][c].is_none()
                && ((c > 0 && hs[r][c - 1].is_some()) || (c < nc && hs[r][c].is_some()))
            {
                vx[r][c] = Some('+');
            }
        }
    }
    // Blank lines would end the grid early (disjoint grids separated by an
    // empty row), so keep the outer frame on such lines.
    for r in 0..nr {
        if !(0..nc).any(|c| e(r as isize, c as isize)) {
            vs[r][0] = "|".to_string();
            vs[r][nc] = "|".to_string();
        }
    }
    for row in &mut vx {
        if row.iter().all(Option::is_none) {
            row[0] = Some('+');
            row[nc] = Some('+');
        }
    }
    // Likewise the grid lines inside a run of empty columns touch no cell, and
    // the parser would merge the run into one column.  Mark them in the gap,
    // on the edge row closest to the vertices flanking the run (the topmost
    // shared row when both sides overlap, else midway between them, next to
    // the frame of an empty row if possible).
    let col_empty = |c: usize| !(0..nr).any(|r| e(r as isize, c as isize));
    let row_empty = |r: usize| !(0..nc).any(|c| e(r as isize, c as isize));
    let by_frame = |r: usize| (r > 0 && row_empty(r - 1)) || (r < nr && row_empty(r));
    let mut x = 1;
    while x < nc {
        if !(col_empty(x - 1) && col_empty(x)) {
            x += 1;
            continue;
        }
        let x0 = x;
        while x + 1 < nc && col_empty(x) && col_empty(x + 1) {
            x += 1;
        }
        let (a, b) = (x0 - 1, x + 1);
        let dist = |line: usize, r: usize| {
            (0..=nr)
                .filter(|&q| vx[q][line].is_some())
                .map(|q| q.abs_diff(r))
                .min()
                .unwrap_or(usize::MAX)
        };
        let r = (0..=nr)
            .min_by_key(|&r| {
                let (da, db) = (dist(a, r), dist(b, r));
                (da.max(db), da.saturating_add(db), !by_frame(r))
            })
            .unwrap();
        for line in x0..=x {
            vx[r][line] = Some('+');
        }
        x += 1;
    }
    // Column widths.
    let mut w = vec![3usize; nc];
    for c in 0..nc {
        for r in 0..nr {
            w[c] = w[c].max(content[r][c].chars().count() + 2);
        }
        for r in 0..=nr {
            if let Some(s) = &hs[r][c] {
                w[c] = w[c].max(s.chars().count() + 2);
            }
        }
    }

    let mut out: Vec<String> = vec![format!(
        "# {src} (difficulty {})",
        p.difficulty.as_deref().unwrap_or("?")
    )];
    for cm in &p.comments {
        out.push(format!("# {cm}"));
    }
    if let Some(n) = p.area_equals {
        out.push(format!("precision {n}"));
    }
    if let Some(n) = p.area_at_least {
        out.push(format!("minimum {n}"));
    }
    if let Some(n) = p.area_at_most {
        out.push(format!("maximum {n}"));
    }
    for (f, arg) in &p.flags {
        let table = if arg.is_some() { ARG_RULES } else { FLAG_RULES };
        match (table.iter().find(|(k, _)| k == f), arg) {
            (Some((_, rule)), Some(n)) => out.push(format!("{rule} {n}")),
            (Some((_, rule)), None) => out.push(rule.to_string()),
            (None, _) => return err!("unknown flag {f}"),
        }
    }
    if !p.bank.is_empty() {
        out.push("shape bank".to_string());
        for (i, b) in p.bank.iter().enumerate() {
            if i > 0 {
                out.push(String::new());
            }
            let Some(lines) = p.shapes.get(b) else {
                return err!("shape bank refers to unknown SHAPE {b}");
            };
            out.extend(shape_text(lines));
        }
    }
    out.push(String::new());

    for r in 0..=nr {
        let mut line = String::new();
        for c in 0..=nc {
            line.push(vx[r][c].unwrap_or(' '));
            if c < nc {
                match hs[r][c].as_deref() {
                    None => line += &" ".repeat(w[c]),
                    Some("-") => line += &"-".repeat(w[c]),
                    Some(".") => line += &center(".", w[c], ' '),
                    Some(seg) => line += &center(seg, w[c], '-'),
                }
            }
        }
        out.push(line.trim_end().to_string());
        if r == nr {
            break;
        }
        let mut line: Vec<char> = vec![];
        for c in 0..=nc {
            let sep: Vec<char> = vs[r][c].chars().collect();
            // Multi-char separators (<N>) straddle the grid column.
            let pad = if sep.len() > 1 {
                let k = (sep.len() - 1) / 2;
                line.truncate(line.len().saturating_sub(k));
                line.extend(&sep);
                sep.len() - 1 - k
            } else {
                line.extend(&sep);
                0
            };
            if c < nc {
                let s = &content[r][c];
                let cell = if s.is_empty() {
                    " ".repeat(w[c])
                } else {
                    center(s, w[c], ' ')
                };
                line.extend(cell.chars().skip(pad));
            }
        }
        out.push(line.into_iter().collect::<String>().trim_end().to_string());
    }
    if !supp.is_empty() {
        out.push(String::new());
        out.extend(supp);
    }

    if let Some(pid) = p.pieces() {
        let mut num: BTreeMap<usize, usize> = BTreeMap::new();
        let mut lab = vec![vec![None; nc]; nr];
        for r in 0..nr {
            for c in 0..nc {
                if let Some(q) = pid[r + r0][c + c0] {
                    let next = num.len() + 1;
                    lab[r][c] = Some(*num.entry(q).or_insert(next));
                }
            }
        }
        let sw = 3.max(num.len().to_string().len() + 2);
        let l = |r: isize, c: isize| -> Option<usize> {
            if r >= 0 && c >= 0 && (r as usize) < nr && (c as usize) < nc {
                lab[r as usize][c as usize]
            } else {
                None
            }
        };
        out.push(String::new());
        out.push("# solution from the game data:".to_string());
        out.push("#".to_string());
        for r in 0..=nr as isize {
            let mut line = String::new();
            for c in 0..=nc as isize {
                let any = [(-1, -1), (-1, 0), (0, -1), (0, 0)]
                    .iter()
                    .any(|&(dr, dc)| l(r + dr, c + dc).is_some());
                line.push(if !any {
                    ' '
                } else if p.vert[r as usize + r0][c as usize + c0] == 'X' {
                    'X'
                } else {
                    '+'
                });
                if c < nc as isize {
                    let (a, b) = (l(r - 1, c), l(r, c));
                    let ch = if (a.is_some() || b.is_some()) && a != b {
                        '-'
                    } else {
                        ' '
                    };
                    line += &ch.to_string().repeat(sw);
                }
            }
            out.push(format!("# {line}").trim_end().to_string());
            if r == nr as isize {
                break;
            }
            let mut line = String::new();
            for c in 0..=nc as isize {
                let (a, b) = (l(r, c - 1), l(r, c));
                line.push(if a != b { '|' } else { ' ' });
                if c < nc as isize {
                    match b {
                        Some(b) => line += &format!("{b:>width$} ", width = sw - 1),
                        None => line += &" ".repeat(sw),
                    }
                }
            }
            out.push(format!("# {line}").trim_end().to_string());
        }
    }
    Ok(out.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::Parser;

    // A hand-made 3x3 puzzle in the game's format: a1 missing, area clues,
    // a compass, a polyomino, a gemini separator and a pre-cut segment.
    const SAMPLE: &str = concat!(
        "VERSION 1\r\n",
        "PUZZLE_VERSION 1\r\n",
        "DIFFICULTY 2\r\n",
        "SHAPE 1 2\r\n",
        "##\r\n",
        "#\r\n",
        "DIMENSIONS 3 3\r\n",
        "PUZZLE\r\n",
        "   +--+--+\r\n",
        "   |03|..|\r\n",
        "+--+--+##+\r\n",
        "|..=S01|..|\r\n",
        "+--+--+--+\r\n",
        "|U1D0L0R1|..|02|\r\n",
        "+--+--+--+\r\n",
        "SOLUTION\r\n",
        "   +##+##+\r\n",
        "   #     #\r\n",
        "+##+  +##+\r\n",
        "#  #  #  #\r\n",
        "+  +##+  +\r\n",
        "#     #  #\r\n",
        "+##+##+##+\r\n",
    );

    #[test]
    fn sniffing() {
        assert!(looks_like_puz(SAMPLE.as_bytes()));
        assert!(looks_like_puz(b"\n  VERSION 12 \nPUZZLE\n"));
        assert!(!looks_like_puz(b"+---+\n| _ |\n+---+\n"));
        assert!(!looks_like_puz(b"VERSION one\n"));
        assert!(!looks_like_puz(b""));
    }

    #[test]
    fn convert_sample() {
        let text = convert(SAMPLE, "sample.puz").unwrap();
        let expected = concat!(
            "# sample.puz (difficulty 2)\n",
            "\n",
            "           +----+---+\n",
            "           | 3  . _ |\n",
            "+----------+ .  +---+\n",
            "|    _     g 8o . _ |\n",
            "+    .     + .  + . +\n",
            "| N1S0W0E1 . _  . 2 |\n",
            "+----------+----+---+\n",
            "\n",
            "# solution from the game data:\n",
            "#\n",
            "#     +---+---+\n",
            "#     | 1   1 |\n",
            "# +---+   +---+\n",
            "# | 2 | 1 | 3 |\n",
            "# +   +---+   +\n",
            "# | 2   2 | 3 |\n",
            "# +---+---+---+\n",
        );
        assert_eq!(text, expected, "\n{text}");

        let mut p = Parser::new();
        p.parse(text.as_bytes()).unwrap();
        let sol = p.parse_solution_edges().expect("solution parsed");
        assert!(crate::solver::validate_parsed_solution(
            &p.puzzle,
            &p.grid,
            &p.pre_cut_edges,
            &sol
        ));
    }

    #[test]
    fn prefixed_vertical_difference() {
        // After a token ending in digits the game writes a vertical
        // difference clue as `-<digit>` to keep the two apart.
        let puz = SAMPLE
            .replace("|..=S01|..|", "|..=S01-2..|")
            .replace("|U1D0L0R1|..|", "|U1D0L0R1-1..|");
        let text = convert(&puz, "sample.puz").unwrap();
        assert!(text.contains("|    _     g 8o<2>_ |\n"), "\n{text}");
        assert!(text.contains("| N1S0W0E1<1>_  . 2 |\n"), "\n{text}");
    }

    fn parse_converted(puz: &str) -> (String, Parser) {
        let text = convert(puz, "gap.puz").unwrap();
        let mut p = Parser::new();
        p.parse(text.as_bytes()).unwrap();
        (text, p)
    }

    #[test]
    fn keeps_consecutive_empty_columns() {
        // Columns 3 and 4 are empty: the grid line between them has no cell
        // around it, yet the parser must still see two columns there.
        let head = "VERSION 1\nDIMENSIONS 7 2\nPUZZLE\n";
        let (text, p) = parse_converted(&format!(
            "{head}\
             +--+--+--+     +--+--+\n\
             |..|..|..|     |..|02|\n\
             +--+--+--+     +--+--+\n\
             |..|..|..|     |..|..|\n\
             +--+--+--+     +--+--+\n"
        ));
        assert_eq!((p.grid.rows, p.grid.cols), (2, 7), "\n{text}");
        assert!(p.grid.cell_exists[p.grid.cell_id(0, 6)]);
        assert!(!p.grid.cell_exists[p.grid.cell_id(0, 4)]);

        // Diagonally apart, with an empty row in between as well.
        let head = "VERSION 1\nDIMENSIONS 7 3\nPUZZLE\n";
        let (text, p) = parse_converted(&format!(
            "{head}\
             +--+--+--+\n\
             |..|..|..|\n\
             +--+--+--+\n\
             \n\
             \x20              +--+--+\n\
             \x20              |..|..|\n\
             \x20              +--+--+\n"
        ));
        assert_eq!((p.grid.rows, p.grid.cols), (3, 7), "\n{text}");
        assert!(p.grid.cell_exists[p.grid.cell_id(2, 5)]);
        assert!(!p.grid.cell_exists[p.grid.cell_id(2, 4)]);

        // Edge rows 2 and 3 are equally far from both sides; the marker goes
        // to row 3, next to the frame of the empty row.
        let head = "VERSION 1\nDIMENSIONS 7 5\nPUZZLE\n";
        let (text, p) = parse_converted(&format!(
            "{head}\
             +--+--+--+\n\
             |..|..|..|\n\
             +--+--+--+\n\
             |..|\n\
             +--+\n\
             |..|\n\
             +--+\n\
             \n\
             \x20              +--+--+\n\
             \x20              |..|..|\n\
             \x20              +--+--+\n"
        ));
        assert_eq!((p.grid.rows, p.grid.cols), (5, 7), "\n{text}");
        // The empty row is the cell row consisting of its frame only.
        let lines: Vec<&str> = text.lines().collect();
        let i = lines
            .iter()
            .position(|l| l.len() > 1 && l.starts_with('|') && l[1..].trim() == "|")
            .unwrap();
        assert_eq!(lines[i - 1].matches('+').count(), 3, "\n{text}");
    }

    #[test]
    fn convert_ll_supported() {
        // Etched cells, a crossbridge joining a1-b2 and a2-b1, and the LL
        // clues and rules the solver knows.
        let puz = concat!(
            "VERSION 1\r\n",
            "DIMENSIONS 2 2\r\n",
            "ALL_SUBREGION_SHAPES_SAME\r\n",
            "SUBREGION_COUNT 1\r\n",
            "PUZZLE\r\n",
            "+--+--+\r\n",
            "|B+#AS|\r\n",
            "+##X##+\r\n",
            "|CA#EU|\r\n",
            "+--+--+\r\n",
            "CELL_TYPES\r\n",
            "#.\r\n",
            ".#\r\n",
            "SOLUTION\r\n",
            "+##+##+\r\n",
            "#  #  #\r\n",
            "+##+##+\r\n",
            "#  #  #\r\n",
            "+##+##+\r\n",
        );
        let text = convert(puz, "ll.puz").unwrap();
        for want in [
            "submatch\n",
            "sectioned 1\n",
            "| %(% | <#> |",
            "X",
            "| [A] | %^% |",
            "# | 1 | 2 |",
        ] {
            assert!(text.contains(want), "missing {want:?} in\n{text}");
        }
        let mut p = Parser::new();
        p.parse(text.as_bytes()).unwrap();
        assert_eq!(p.puzzle.crossbridges.len(), 1);
        assert_eq!(p.puzzle.etched.iter().filter(|&&e| e).count(), 2);
        assert_eq!(p.puzzle.cell_clues.len(), 4);
        let sol = p.parse_solution_edges().expect("solution parsed");
        assert!(crate::solver::validate_parsed_solution(
            &p.puzzle,
            &p.grid,
            &p.pre_cut_edges,
            &sol
        ));
    }

    #[test]
    fn convert_ll_affinity() {
        // Affinity, balloons and the etched/pristine and meticulous rules.
        let puz = concat!(
            "VERSION 1\n",
            "SHAPE 1 1\n",
            "##\n",
            "SHAPE 2 1\n",
            "#  #\n",
            "DIMENSIONS 3 2\n",
            "PEDANTIC\n",
            "NO_SHADED_RECTANGLES\n",
            "SHADED_AREA_EQUALS 2\n",
            "UNSHADED_AREA_AT_MOST 3\n",
            "PUZZLE\n",
            "+--+--+--+\n",
            "|02S|03U|Eu|\n",
            "+--+--+--+\n",
            "|S1S|S2U|El|\n",
            "+--+--+--+\n",
        );
        let text = convert(puz, "ll.puz").unwrap();
        for want in [
            "meticulous\netched non-boxy\netched precision 2\npristine maximum 3\n",
            " 2) ",
            " (3 ",
            " !^ ",
            " !< ",
            " oo) ",
            "cell b2 (poly\n#..#\n",
        ] {
            assert!(text.contains(want), "missing {want:?} in\n{text}");
        }
        let mut p = Parser::new();
        p.parse(text.as_bytes()).unwrap();
        assert_eq!(p.puzzle.cell_clues.len(), 6);
        assert!(p.puzzle.rules.meticulous && p.puzzle.rules.etched_rules.non_boxy);
    }

    #[test]
    fn rejects_unknown_tokens() {
        let bad = SAMPLE.replace("|..|02|", "|..|Q2|");
        assert!(convert(&bad, "bad").is_err());
        let bad = SAMPLE.replace("DIFFICULTY 2", "SOME RANDOM LINE");
        assert!(convert(&bad, "bad").is_err());
        let bad = SAMPLE.replace("DIFFICULTY 2", "MYSTERY_RULE");
        assert!(convert(&bad, "bad").is_err());
    }
}
