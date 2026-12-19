# Puzzle: The Artisan of Glimmith

The goal is to build a solver for a puzzle game called "The Artisan of Glimmith." The puzzle involves dividing a rectangular grid into multiple connected pieces along grid edges. Clues may be given on grid cells, edges, or vertices, or may be global rules that apply to the entire puzzle. The initial large piece may not be square-shaped, and some grid edges may already be split (pre-cut)---in that case, any piece containing a pre-cut edge is not considered a valid answer. For example, given a 2x3 grid with rows a/b and columns 1/2/3, one valid solution with no clues would be splitting into two pieces: {a1, a2, b1, b2} and {a3, b3}. However, if the edge between b1 and b2 is pre-cut, then {a1, a2, b1, b2} is invalid because it would contain that pre-cut edge. Note that if entire grid cells are cut away (as opposed to edges), that is allowed.

Possible global puzzle rules (can be combined):
- shape bank: Every piece must match one of the given shapes. Rotation and reflection are allowed. Shapes are always connected in official puzzles, but disconnected ones (orthogonally, or diagonally too with crossbridges) are allowed since LL, as polyomino affinity needs them. Pieces are always connected, so such a shape never matches a piece and is dropped from the bank with a warning (no solution if none remains, or if a polyomino clue is disconnected). Note that quite large shapes or shapes with holes may appear.
- precision, minimum, maximum: A piece must have exactly N cells, at least N cells, or at most N cells. These can be treated as a range.
- mingle shape: Adjacent pieces (pieces sharing an edge) must have different shapes after rotation and/or reflection---i.e., every split edge acts as a delta clue.
- size separation: Adjacent pieces must have different cell counts.
- mismatch: All pieces must have different shapes from each other after rotation and/or reflection.
- match: All pieces must have identical shapes after rotation and/or reflection.
- solitude: Every piece must contain exactly one clue cell---no more, no less.
- boxy: All pieces must be rectangular.
- non-boxy: All pieces must not be rectangular.
- bricky: No boundary vertex may be in contact with exactly 4 split edges---i.e., no cross-shaped junctions are allowed.
- loopy: No boundary vertex may be in contact with exactly 3 split edges---i.e., no T-shaped junctions are allowed.
- submatch (LL): Within each piece, every section must have the same shape after rotation and/or reflection (rotation alone leaves `9x9m21-etched-submatch-sect3-area` without a solution). A section is a maximal connected group of etched cells, or of pristine cells, inside the piece (see etched cells below). Sections connect through crossbridges.
- sectioned N (LL): Every piece must consist of exactly N sections (etched and pristine sections counted together), with sections as in submatch.
- etched boxy, pristine boxy (LL): Every etched (pristine) section, as in submatch, must be rectangular on its own.
- etched non-boxy, pristine non-boxy (LL): Every etched (pristine) section must not be rectangular on its own (so no single-cell section).
- etched precision, etched minimum, etched maximum N, and the same with pristine (LL): Every piece must have exactly N, at least N, or at most N etched (pristine) cells in total. Unlike the boxy rules these count the whole piece, not each section (every solution in the game agrees only with the total). They can be treated as a range.
- meticulous (LL): Two pieces only count as the same shape if a rotation and/or reflection that maps one onto the other also maps etched cells onto etched cells. This applies to every comparison between pieces (mingle shape, mismatch, match, delta, gemini, replica), but not to the shape bank, whose shapes carry no etching. Polyomino clues carry no etching either and are presumably unaffected as well (unconfirmed).

Etched cells (LL): Some cells are etched in advance; the other cells are called pristine. This is a cell attribute, not a clue, so an etched cell may also hold one cell clue. It is written by surrounding the cell content with one or more `%` on both sides: `%%%%` or `%_%` (empty etched cell), `%12%` or `%%12%%` (etched cell with area clue 12). A `%` on one side only (`12%`, `%12`) is invalid. Etching is used by balance, area affinity, polyomino affinity, submatch, sectioned, the etched/pristine rules and meticulous. Etched cells are not clue cells for solitude, and etching does not affect shape comparisons unless meticulous is given.

Possible cell clues (at most one per cell; no duplicates of the same type):
- rose window (A~E): Up to 5 symbol types may appear on cells. If symbol X appears anywhere in the puzzle, then every piece in the solution must contain exactly one cell with symbol X. (Therefore there can be no piece without that symbol X.)
- polyomino: A connected polyomino shape is drawn on the cell.
- palisade: Indicates for each edge surrounding the cell whether it is split or not. Rotation is allowed, giving the following possibilities: none split (p0), one direction split (p1), two opposite directions split (p=), two adjacent directions split (p2), three directions split (p3), all four directions split (p4).
- area number (1 2 3 ...): Indicates the area (cell count) of the piece containing this cell.
- compass (c for empty; otherwise a sequence of direction-number pairs like N1E2W3S4): Relative to the clued cell, gives the number of cells within the same piece in each compass direction. North counts all piece cells with a lower row number, South counts all piece cells with a higher row number, East counts all piece cells with a higher column number, and West counts all piece cells with a lower column number. The clued cell itself is not counted. Each pair consists of an uppercase direction letter (N, E, W, S) followed by a non-negative integer. Directions may be omitted when no information is given. The order of pairs is irrelevant and no direction may appear more than once. An entirely empty compass (just c) can exist and still counts as a clue for the solitude rule.
- balance (LL; `(`, `)`, `()`): Compares the numbers of etched and pristine cells in the piece containing this cell: `(` means more etched cells, `)` means fewer etched cells, `()` means exactly half etched (hence an even area).
- area affinity (LL; `(N`, `N)`): Gives the number of pristine cells (`(N`) or of etched cells (`N)`) in the whole piece containing this cell; N may be 0. The sides follow the colors of the game's symbols, which show pristine (white) on the left and etched (dark) on the right. Only one of the two appears in a cell.
- polyomino affinity (LL; `(<shape>`, `<shape>)`): The pristine (`(<shape>`) or etched (`<shape>)`) cells of the whole piece containing this cell, taken together, must form the given shape, with rotation and reflection allowed as for polyomino. That shape may be disconnected (with gaps of up to three cells in the game), and the relative placement of its parts matters. A piece with no pristine (etched) cells fails any such clue. A named shape is written inline (`(T`, `I)`); any other shape goes in a supplementary line `cell a1 (poly` or `cell a1 poly)` followed by the shape rows (`#` for a cell, `.` for a gap), like `cell a1 poly`.
- anchor (LL; `^`, `>`, `v`, `<`): The piece containing this cell must touch the edge of the glass on the indicated side: some cell of the piece (not necessarily the clued cell, and not necessarily in line with it or on the piece's extreme row/column) must have a non-existent neighbor in that direction, where everything outside the grid counts as non-existent cells. For example, `^` is satisfied if any piece cell has a missing cell or the outer border directly north of it; a merely cut edge does not count. A single contact suffices.
- balloon (LL; `!^`, `!>`, `!v`, `!<`): The inverse of anchor: no cell of the piece containing this cell may have a non-existent neighbor (outer border or missing cell) in the indicated direction.
- calipers (LL; `<!>`, `<->`, `<#>`): Describes the smallest axis-aligned bounding rectangle of the piece containing this cell: `<!>` taller than wide, `<->` wider than tall, `<#>` square.
- replica (LL; `[A]` to `[Z]`): All pieces containing a replica clue with the same letter must be identical in shape and orientation, i.e. equal up to translation only ("Regions with the same symbol are identical in shape and orientation"). One piece may hold several clues of the same letter. Pieces with different letters must differ in the same sense (a rotated or reflected copy counts as different), so clues of different letters never share a piece; pieces without replica clues are unconstrained.

Possible edge clues (at most one per edge; no duplicates of the same type):
- delta (d): The pieces on either side must have different shapes after rotation and/or reflection.
- gemini (g): The pieces on either side must have the same shape after rotation and/or reflection.
- inequality (horizontal edges: ^ v, vertical edges: < >): The area of the piece on the indicated side must be less than (or greater than) the area of the piece on the other side.
- difference (<0> <1> ...; note no space in between): The area difference between the two adjacent pieces must equal the specified number. It does not specify which piece is larger, and no piece can have zero area.

Possible vertex clues (at most one per vertex; no duplicates of the same type):
- watchtower (! @ # $, corresponding to 1---4 dots): Specifies the number of distinct pieces meeting at that vertex. "Distinct" means that if a piece touches the same vertex twice (e.g., due to a hole), it is still counted only once.
- crossbridge (LL; `/`, `\`, `X`): Joins two diagonally adjacent cells at this vertex into the same piece: `/` joins the upper-right and lower-left cells, `\` joins the upper-left and lower-right cells, and `X` has both (forming two separate, crossing pieces). Bridged cells may form chains of three or more cells. A piece is therefore a connected component over uncut edges plus crossbridges, and may not be orthogonally connected. Crossbridges sit on interior vertices only, and the four edges around one are drawn pre-cut. A crossbridge vertex still counts as a cross-shaped junction for bricky (its four pre-cut edges), so bricky and crossbridges are mutually incompatible. Assumed (unconfirmed): shape comparisons (shape bank, polyomino, delta/gemini, match, replica) see only the cell set, so a shape bank may contain diagonally connected shapes.

(LL marks clues and rules introduced by the first DLC, Lunar Lights; identifiers use the `ll` prefix, see `src/solver/ll.rs`. Points marked unconfirmed are not settled by the DLC description or the samples. Puzzles with crossbridges or meticulous are solved by the SAT backend alone, as propagation and the native searches connect pieces through edges only and compare shapes without etching; the native searches propagate only bounds of the other LL clues and rules on components (`src/solver/propagation/ll.rs`, with implied areas and count ranges in `src/solver/ll_derive.rs`), and validate every solution against them in full. The SAT backend checks most LL clues and rules lazily on finished models; `src/solver/sat_ll.rs` encodes some of them up front.)

Due to the nature of the puzzle, combining multiple rules may produce special implications beyond what each rule states individually. For example, combining bricky and loopy (meaning a boundary vertex can touch at most 2 split edges) implies that every piece---except the largest one---must fit inside a hole of another piece. Identifying these rule interactions and determining exactly what constraints a given puzzle entails is the first step in solving it.

Given a grid shape and a set of clues, build a program that finds the solution. The program must output one of exactly three results: no solution exists, exactly one solution exists (and display it), or two or more solutions exist (and display any one of them).

## Commands

`cargo run` (generally used in its optimized form, `cargo run -r`) is a main entry point. You are strongly expected to give a reasonable timeout to this command, as it can run indefinitely if the puzzle is too difficult or has some bugs. Use the `timeout` command instead of the timeout argument in the tool. (Keep in mind that `cargo run` builds the executable before running it, so it may take some more time.) Any puzzle requiring more than 60 seconds to solve is considered "stalled" and should be debugged unless noted. `cargo test` contains a suite of puzzles that are expected to be solved quickly, so it must be your first command to verify everything is working. `cargo run [-r] -- --solution-kill` can be used to debug where the solution is deviating from the expected one; it records any occurrence of such deviation in lines with `SOLUTION_KILL`.

Besides the text format, every command also accepts the game's native `.puz` format, detected by the `.puz` extension or by a leading `VERSION <n>` line (Steam workshop puzzles are stored as extensionless `puzzle` files under `steamapps/workshop/content/4160210/<id>/`). `cargo run -- --convert <file>` prints such a file converted into the text format, including the game's solution as the usual solution comment (see `src/puz.rs`).

You are given `cargo run -- --parse <puzzle file>` to retrieve the puzzle file in JSON. The JSON object has four or five keys, `rules` (matches global rules section in the file), `cells` (maps a cell coordinate like "a1" to a clue string), `edges` (maps an edge coordinate like "a1-b1" (between rows) or "a1|a2" (between columns) to a clue string, "-" or "|" if pre-cut, omitted if no clue is present), `vertices` (maps a vertex coordinate like "a1+b2" to a clue string, omitted if no clue is present; the diagonal cells are named whether they exist or not, and on the border the off-grid one is dropped: "+a2" on the top or left border, "a1+" on the bottom or right border, and "+" with the cell just past the grid at the top-right and bottom-left corners) and optionally `solution` (maps a cell coordinate to a shape number, which is unique to each piece). Any non-standard shape is described in multi-line formats like "###\n#.#\n###". When you work with the parsed puzzle, you may refer edges and vertices as shortened notations "a1-", "-a2", "a1|", "|b1", "a1+", "+b2" as needed. DO NOT TRY TO PARSE THE PUZZLE YOURSELF.

## Logging Infrastructure

The solver uses the `tracing` crate for structured logging, initialized in `main.rs` via `tracing_subscriber`. Log output goes to stderr. The default level is `warn` (i.e., no output unless `RUST_LOG` is set).

**Activating logs:**
```sh
RUST_LOG=info cargo run -r -- puzzle.txt          # strategy decisions
RUST_LOG=debug cargo run -r -- puzzle.txt          # propagation detail
RUST_LOG=trace cargo run -r -- puzzle.txt          # every set_edge call
RUST_LOG=aog_solver::solver::propagation::dual=debug cargo run -r -- puzzle.txt
```

**Span structure** (automatically nested by the recursive call stack):
```
search{depth=N, unk=M}           -- one per backtrack node (edges.rs)
  propagate{depth=N, probe=B}    -- one per propagate() call (propagation/mod.rs)
    probe{edge=E, val=V, ...}    -- one per probe attempt (propagation/mod.rs)
      propagate{...}             -- recursive propagation inside probe
```

**Log level assignment — follow these rules when adding new log calls:**

| Level | When to use |
|-------|-------------|
| `error!` | Not currently used (contradictions are returned as `Err(())`, not logged). |
| `warn!`  | Debugging anomalies visible without `RUST_LOG`: `SOLUTION_KILL` (solution path killed by wrong deduction) and `FALSE_ERR` (propagator returned error while on solution path). These always print when using `--solution-kill`. |
| `info!`  | One-time strategic decisions made at solver startup or search entry: shape bank population, effective area bounds, match solver path chosen, grouped area placements, initial propagation state summary. Roughly one line per high-level strategy choice. |
| `debug!` | Per-propagation-round decisions that are too verbose for `info!` but crucial for diagnosing stalls: `build_components` result (num_comp), `dual_conn` cc-vs-pieces comparison, forced edges from `dual_conn` / `compass_placement`, bridge analysis outcomes. |
| `trace!` | Every `set_edge` call (edge index, state, propagator name, depth, remaining unknowns). Also per-probe outcome lines. Only enable when debugging a specific cascade. |

**Rules for log messages:**
- All message strings and field names must be **ASCII only** (no `->`, `=>`, Unicode arrows, or box-drawing characters).
- Use structured fields (`field = value`) rather than embedding values in the message string. Example: `tracing::debug!(edge = e, state = ?s, "set_edge")` not `tracing::debug!("set_edge e={e} s={s:?}")`.
- Use `?` (Debug format) for `EdgeState` and position tuples; use bare values for integers.
- Do not log inside tight inner loops (e.g., per-cell BFS iterations). Log at the entry/exit of a propagator or at the point a forced edge is decided.
- Do not add `info!` inside the propagation loop (`propagate()`) or inside probing — those paths run millions of times. `debug!` and `trace!` are acceptable there because they are zero-cost when the level is disabled.
