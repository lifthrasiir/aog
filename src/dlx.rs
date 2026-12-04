use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

/// Dancing Links (DLX) — Knuth's Algorithm X for exact cover.
///
/// Node layout:
///   Index 0:           root header
///   Index 1..=N:       column headers for N columns
///   Index N+1..:       data nodes added via `add_row`
///
/// Column selection always picks the column with fewest remaining rows (MRV).
pub struct Dlx {
    left: Vec<usize>,
    right: Vec<usize>,
    up: Vec<usize>,
    down: Vec<usize>,
    col: Vec<usize>,    // column-header node index for each node
    row_id: Vec<usize>, // external row identifier for each data node
    size: Vec<usize>,   // active row count for each column header
    stop: Option<Arc<AtomicBool>>,
    nodes: u64,
}

impl Dlx {
    /// Create a new DLX structure with `num_cols` primary columns.
    pub fn new(num_cols: usize) -> Self {
        Self::with_secondary(num_cols, 0)
    }

    /// Create a DLX structure with `primary` columns that must be covered
    /// exactly once, followed by `secondary` columns that may be covered at
    /// most once (Knuth's secondary columns: left out of the header list, so
    /// never chosen, but still covered by the rows that use them).
    pub fn with_secondary(primary: usize, secondary: usize) -> Self {
        let num_cols = primary + secondary;
        let n = num_cols + 1; // root (0) + column headers (1..=num_cols)
        let mut left = vec![0usize; n];
        let mut right = vec![0usize; n];
        // Each column header's up/down initially points to itself (empty column).
        let up: Vec<usize> = (0..n).collect();
        let down: Vec<usize> = (0..n).collect();
        let col: Vec<usize> = (0..n).collect();
        let row_id = vec![0usize; n];
        let size = vec![0usize; n];

        // Circular doubly-linked header list: root ↔ col1 ↔ … ↔ colP ↔ root,
        // with each secondary header linked only to itself.
        for i in 0..n {
            if i > primary {
                left[i] = i;
                right[i] = i;
            } else {
                left[i] = if i == 0 { primary } else { i - 1 };
                right[i] = if i == primary { 0 } else { i + 1 };
            }
        }

        Dlx {
            left,
            right,
            up,
            down,
            col,
            row_id,
            size,
            stop: None,
            nodes: 0,
        }
    }

    /// Set a shared cancellation flag checked periodically during search.
    pub fn set_stop(&mut self, stop: Option<Arc<AtomicBool>>) {
        self.stop = stop;
    }

    /// Add a row that covers the given column indices.
    ///
    /// `cols` must be sorted in ascending order and contain no duplicates.
    /// `row_id` is the caller-defined identifier returned in solutions.
    pub fn add_row(&mut self, row_id: usize, cols: &[usize]) {
        if cols.is_empty() {
            return;
        }
        let base = self.left.len(); // index of the first node we're about to push
        let len = cols.len();

        for (i, &c) in cols.iter().enumerate() {
            let h = c + 1; // column header node for column c
            let node = base + i;

            // Horizontal circular links within the row.
            self.left
                .push(if i == 0 { base + len - 1 } else { node - 1 });
            self.right.push(if i == len - 1 { base } else { node + 1 });

            // Vertical insertion: append this node at the bottom of column h
            // (i.e., just before h in the circular column list).
            let prev_up = self.up[h];
            self.up.push(prev_up);
            self.down.push(h);
            self.col.push(h);
            self.row_id.push(row_id);
            self.size.push(0); // size field unused for data nodes

            self.down[prev_up] = node;
            self.up[h] = node;
            self.size[h] += 1;
        }
    }

    // ── Cover / uncover ────────────────────────────────────────────────────

    fn cover(&mut self, c: usize) {
        // Remove column c from the header list.
        self.right[self.left[c]] = self.right[c];
        self.left[self.right[c]] = self.left[c];

        // For each row that passes through column c, remove that row from all
        // other columns it covers (top to bottom, then left to right).
        let mut i = self.down[c];
        while i != c {
            let mut j = self.right[i];
            while j != i {
                self.up[self.down[j]] = self.up[j];
                self.down[self.up[j]] = self.down[j];
                self.size[self.col[j]] -= 1;
                j = self.right[j];
            }
            i = self.down[i];
        }
    }

    fn uncover(&mut self, c: usize) {
        // Restore rows in reverse order (bottom to top, then right to left).
        let mut i = self.up[c];
        while i != c {
            let mut j = self.left[i];
            while j != i {
                self.size[self.col[j]] += 1;
                self.up[self.down[j]] = j;
                self.down[self.up[j]] = j;
                j = self.left[j];
            }
            i = self.up[i];
        }

        // Restore column c to the header list.
        self.right[self.left[c]] = c;
        self.left[self.right[c]] = c;
    }

    // ── Column selection (MRV) ─────────────────────────────────────────────

    fn choose_column(&self) -> usize {
        let mut best = self.right[0]; // first active column
        let mut best_size = self.size[best];
        let mut c = self.right[best];
        while c != 0 {
            if self.size[c] < best_size {
                best_size = self.size[c];
                best = c;
                if best_size == 0 {
                    break; // can't do better than 0
                }
            }
            c = self.right[c];
        }
        best
    }

    // ── Search ─────────────────────────────────────────────────────────────

    /// Run Algorithm X recursively.
    ///
    /// When all columns are covered `callback` is called with the current
    /// solution (a slice of row IDs).  The callback returns `true` to continue
    /// the search or `false` to stop early.
    ///
    /// Returns `false` if the search was stopped by the callback, `true`
    /// otherwise.
    pub fn search<F>(&mut self, solution: &mut Vec<usize>, callback: &mut F) -> bool
    where
        F: FnMut(&[usize]) -> bool,
    {
        self.search_with_check(solution, &mut |_| true, callback)
    }

    /// Run Algorithm X with early partial-solution checking.
    ///
    /// `row_check` is called after each row is added to the partial solution.
    /// If it returns `false`, the branch is pruned immediately.
    pub fn search_with_check<F, G>(
        &mut self,
        solution: &mut Vec<usize>,
        row_check: &mut G,
        callback: &mut F,
    ) -> bool
    where
        F: FnMut(&[usize]) -> bool,
        G: FnMut(&[usize]) -> bool,
    {
        self.nodes = self.nodes.wrapping_add(1);
        if self.nodes & 0xff == 0
            && self
                .stop
                .as_ref()
                .is_some_and(|s| s.load(Ordering::Relaxed))
        {
            return false;
        }

        // All columns covered → report solution.
        if self.right[0] == 0 {
            return callback(solution);
        }

        let c = self.choose_column();

        // Column c has no remaining rows → dead end.
        if self.size[c] == 0 {
            return true;
        }

        self.cover(c);

        let mut r = self.down[c];
        let mut cont = true;
        while r != c && cont {
            // Select row r as part of the solution.
            solution.push(self.row_id[r]);

            // Cover every other column that row r touches.
            let mut j = self.right[r];
            while j != r {
                self.cover(self.col[j]);
                j = self.right[j];
            }

            if row_check(solution) {
                cont = self.search_with_check(solution, row_check, callback);
            }

            // Deselect row r (undo in reverse order).
            solution.pop();
            let mut j = self.left[r];
            while j != r {
                self.uncover(self.col[j]);
                j = self.left[j];
            }

            r = self.down[r];
        }

        self.uncover(c);
        cont
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all_solutions(dlx: &mut Dlx) -> Vec<Vec<usize>> {
        let mut out = Vec::new();
        dlx.search(&mut Vec::new(), &mut |s: &[usize]| {
            let mut s = s.to_vec();
            s.sort();
            out.push(s);
            true
        });
        out.sort();
        out
    }

    #[test]
    fn secondary_columns_are_used_at_most_once() {
        // Primary columns 0 and 1 must be covered; column 2 is secondary.
        // Rows 0 and 1 both use column 2, so they cannot appear together.
        let mut dlx = Dlx::with_secondary(2, 1);
        dlx.add_row(0, &[0, 2]);
        dlx.add_row(1, &[1, 2]);
        dlx.add_row(2, &[1]);
        dlx.add_row(3, &[0]);
        assert_eq!(
            all_solutions(&mut dlx),
            vec![vec![0, 2], vec![1, 3], vec![2, 3]]
        );
    }
}
