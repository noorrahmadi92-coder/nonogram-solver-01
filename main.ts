// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.
//
// Approach (written from scratch for this entry):
//   1. Exact line solving by forward/backward dynamic programming: for every
//      row and column, every placement of its blocks consistent with the cells
//      known so far is weighed, and the cells every placement agrees on are
//      forced. The same DP also counts the line's completions (capped).
//   2. Queue propagation of forced cells to a fixed point.
//   3. Probing at every search node: an unknown cell is tried both ways on
//      copies; a value that contradicts is ruled out (the surviving trial's
//      whole grid is then proven), and when both trials stall, the cells
//      they agree on are forced anyway (consensus).
//   4. Depth-first search branching on the most constrained line: every one
//      of its few placements is tried in turn, most forcing first (a whole
//      line at a time prunes far more than one cell); a single cell is
//      branched on when no line is small enough to enumerate. Filled is
//      tried before empty: the drawn grids are dense (about half the cells
//      filled or more).
//   5. Determinism by construction: no clock, no randomness, no environment
//      reads. All search is capped by counted work (line solves), never by
//      time, so two runs on the same set write the same bytes.
//
// Input:  /input/<id>/puzzle.txt (or MAKEFUN_INPUT_DIR)
// Output: /output/<id>/solution.txt, '#' filled, '.' empty (or the env dirs).
// Node 22 runs this file as-is; plain JavaScript, no dependencies.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// propagate() outcomes
const SOLVED = 1;
const STUCK = 0;
const CONTRADICTION = -1;
const BUDGET_OUT = 2;
// probe() outcomes (PROGRESS means probe forced a cell; search again)
const PROGRESS = 3;

// Completion counts are capped: only "fewest" matters for branching.
const COUNT_CAP = 4096;
// A line is branched over whole placements only when it has few of them.
const BRANCH_CAP = 48;
// Probing runs at every search node up to the solver's probe depth; each
// call is bounded by a slice of the work budget so one probe round can
// never eat a search.
// Most counted work one probe round may spend, so it can never eat a search.
const PROBE_WORK = 60000;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

// puzzle.txt: "<width> <height>", then one clue line per row (top to bottom),
// then one per column (left to right); an empty clue is written "0".
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---------------------------------------------------------------------------
// Exact line solver (forward/backward DP)
// ---------------------------------------------------------------------------

class LineWork {
  constructor(maxL, maxK) {
    this.maxL = maxL;
    this.maxK = maxK;
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.cnt = new Uint16Array((maxK + 1) * (maxL + 1));
    this.preF = new Int32Array(maxL + 1);
    this.preE = new Int32Array(maxL + 1);
    this.forced = new Int8Array(maxL);
    this.diff = new Int32Array(maxL + 1);
  }

  // Solve one line: cells is an Int8Array of length L (0/1/2), clue is the
  // block lengths. Returns { ok, completions }; this.forced[i] holds the
  // forced value (0 = not forced) for every cell. ok is false when no
  // placement of the blocks fits the known cells.
  solve(cells, clue) {
    const L = cells.length;
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    const { fwd, bwd, cnt, preF, preE, forced, diff } = this;
    preF[0] = 0;
    preE[0] = 0;
    for (let i = 0; i < L; i++) {
      preF[i + 1] = preF[i] + (cells[i] === FILLED ? 1 : 0);
      preE[i + 1] = preE[i] + (cells[i] === EMPTY ? 1 : 0);
    }
    // fwd[j][i]: the first j blocks fit inside cells [0, i).
    for (let i = 0; i <= L; i++) fwd[i] = preF[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const row = j * W1;
      const prow = (j - 1) * W1;
      fwd[row] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (cells[i - 1] !== FILLED && fwd[row + i - 1]) ok = 1;
        if (!ok) {
          const s = i - len;
          if (s >= 0 && preE[i] - preE[s] === 0) {
            if (j === 1) {
              if (fwd[s]) ok = 1;
            } else if (s >= 1 && cells[s - 1] !== FILLED && fwd[prow + s - 1]) {
              ok = 1;
            }
          }
        }
        fwd[row + i] = ok;
      }
    }
    if (!fwd[k * W1 + L]) return { ok: false, completions: 0 };
    // bwd[j][i]: blocks j..k-1 fit inside cells [i, L).
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = preF[L] - preF[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const row = j * W2;
      const nrow = (j + 1) * W2;
      bwd[row + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (cells[i] !== FILLED && bwd[row + i + 1]) ok = 1;
        if (!ok) {
          const e = i + len;
          if (e <= L && preE[e] - preE[i] === 0) {
            if (j === k - 1) {
              if (bwd[k * W2 + e]) ok = 1;
            } else if (e < L && cells[e] !== FILLED && bwd[nrow + e + 1]) {
              ok = 1;
            }
          }
        }
        bwd[row + i] = ok;
      }
    }
    // cnt[j][i]: number of ways to place the first j blocks in [0, i), capped.
    for (let i = 0; i <= L; i++) cnt[i] = fwd[i] ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const row = j * W1;
      const prow = (j - 1) * W1;
      cnt[row] = 0;
      for (let i = 1; i <= L; i++) {
        let c = 0;
        if (cells[i - 1] !== FILLED) c += cnt[row + i - 1];
        const s = i - len;
        if (s >= 0 && preE[i] - preE[s] === 0) {
          if (j === 1) c += cnt[s];
          else if (s >= 1 && cells[s - 1] !== FILLED) c += cnt[prow + s - 1];
        }
        cnt[row + i] = c > COUNT_CAP ? COUNT_CAP : c;
      }
    }
    const completions = cnt[k * W1 + L];
    // A cell can be filled iff some block has a valid start covering it.
    // Mark those with a difference array over the line.
    for (let i = 0; i <= L; i++) diff[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const frow = j * W1;
      const brow = (j + 1) * W2;
      for (let s = 0; s + len <= L; s++) {
        if (preE[s + len] - preE[s] !== 0) continue;
        let ok = 0;
        if (j === 0) {
          if (fwd[s]) ok = 1;
        } else if (s >= 1 && cells[s - 1] !== FILLED && fwd[frow + s - 1]) {
          ok = 1;
        }
        if (ok) {
          if (j === k - 1) {
            if (!bwd[k * W2 + s + len]) ok = 0;
          } else if (!(s + len < L && cells[s + len] !== FILLED && bwd[brow + s + len + 1])) {
            ok = 0;
          }
        }
        if (ok) {
          diff[s]++;
          diff[s + len]--;
        }
      }
    }
    let run = 0;
    for (let i = 0; i < L; i++) {
      run += diff[i];
      // A known cell can only take its own value: the DP tables cover the
      // ranges around the cell, not the cell itself.
      const canF = cells[i] !== EMPTY && run > 0;
      let canE = cells[i] !== FILLED;
      if (canE) {
        canE = false;
        for (let j = 0; j <= k; j++) {
          if (fwd[j * W1 + i] && bwd[j * W2 + i + 1]) {
            canE = true;
            break;
          }
        }
      }
      if (canF && !canE) forced[i] = FILLED;
      else if (canE && !canF) forced[i] = EMPTY;
      else if (!canF && !canE) return { ok: false, completions: 0 };
      else forced[i] = UNKNOWN;
    }
    return { ok: true, completions };
  }
}

// ---------------------------------------------------------------------------
// Whole-puzzle solver: propagation + probing + DFS
// ---------------------------------------------------------------------------

class Solver {
  constructor(puzzle) {
    this.puzzle = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    const maxL = Math.max(this.W, this.H);
    let maxK = 0;
    for (const c of this.rows) if (c.length > maxK) maxK = c.length;
    for (const c of this.cols) if (c.length > maxK) maxK = c.length;
    this.work = new LineWork(maxL, maxK);
    this.grid = new Int8Array(this.W * this.H);
    this.unknown = this.W * this.H;
    this.buf = new Int8Array(maxL);
    this.rowCnt = new Array(this.H).fill(-1);
    this.colCnt = new Array(this.W).fill(-1);
    this.ch = new Int32Array(maxL); // changed perpendicular indices, scratch
    this.nCh = 0;
    // Counted work and search nodes, shared by every clone (the meter is
    // one object; a clone's own counters would under-report the search).
    this.meter = { used: 0, nodes: 0, probeCalls: 0, lineBranches: 0, cellBranches: 0 };
    this.limit = 0;
    // Probing is thorough but costly: on a big loose grid one probe round
    // costs more than the whole search can afford per node, so large
    // puzzles probe only at the root and then branch on propagation alone.
    this.probeDepth = puzzle.width * puzzle.height > 3000 ? 0 : 1000;
  }

  clone() {
    const s = Object.create(Solver.prototype);
    s.puzzle = this.puzzle;
    s.W = this.W;
    s.H = this.H;
    s.rows = this.rows;
    s.cols = this.cols;
    s.work = this.work;
    s.buf = this.buf;
    s.grid = this.grid.slice();
    s.unknown = this.unknown;
    s.rowCnt = this.rowCnt.slice();
    s.colCnt = this.colCnt.slice();
    s.ch = new Int32Array(this.ch.length);
    s.nCh = 0;
    s.meter = this.meter;
    s.limit = this.limit;
    s.probeDepth = this.probeDepth;
    return s;
  }

  copyFrom(other) {
    this.grid.set(other.grid);
    this.unknown = other.unknown;
    this.rowCnt = other.rowCnt.slice();
    this.colCnt = other.colCnt.slice();
  }

  // Solve row y, apply forced cells. Returns SOLVED/STUCK-style codes, or 1
  // when cells changed (this.ch lists the changed columns, this.nCh counts).
  solveRow(y) {
    const W = this.W;
    const base = y * W;
    for (let x = 0; x < W; x++) this.buf[x] = this.grid[base + x];
    const r = this.work.solve(this.buf.subarray(0, W), this.rows[y]);
    this.meter.used++;
    if (this.meter.used > this.limit) return BUDGET_OUT;
    if (!r.ok) return CONTRADICTION;
    this.rowCnt[y] = r.completions;
    this.nCh = 0;
    for (let x = 0; x < W; x++) {
      const f = this.work.forced[x];
      if (f !== UNKNOWN && this.grid[base + x] === UNKNOWN) {
        this.grid[base + x] = f;
        this.unknown--;
        this.ch[this.nCh++] = x;
      }
    }
    return this.nCh > 0 ? 1 : 0;
  }

  solveCol(x) {
    const W = this.W;
    const H = this.H;
    for (let y = 0; y < H; y++) this.buf[y] = this.grid[y * W + x];
    const r = this.work.solve(this.buf.subarray(0, H), this.cols[x]);
    this.meter.used++;
    if (this.meter.used > this.limit) return BUDGET_OUT;
    if (!r.ok) return CONTRADICTION;
    this.colCnt[x] = r.completions;
    this.nCh = 0;
    for (let y = 0; y < H; y++) {
      const f = this.work.forced[y];
      if (f !== UNKNOWN && this.grid[y * W + x] === UNKNOWN) {
        this.grid[y * W + x] = f;
        this.unknown--;
        this.ch[this.nCh++] = y;
      }
    }
    return this.nCh > 0 ? 1 : 0;
  }

  // Line solving to a fixed point. `seed` is the list of line ids to start
  // from (rows 0..H-1, columns H..H+W-1); null starts from every line, for a
  // fresh grid. After a single cell (or one line) changes, only the lines
  // crossing it can move, so trials seed just those: a full re-solve of
  // every line on every probe trial would burn the whole work budget.
  // Returns SOLVED, STUCK, CONTRADICTION or BUDGET_OUT. Leaves
  // rowCnt/colCnt current for the branching choice.
  propagate(seed) {
    const total = this.H + this.W;
    const inQ = new Uint8Array(total);
    const q = [];
    const push = (id) => {
      if (!inQ[id]) {
        inQ[id] = 1;
        q.push(id);
      }
    };
    if (seed) {
      for (const id of seed) push(id);
    } else {
      for (let y = 0; y < this.H; y++) push(y);
      for (let x = 0; x < this.W; x++) push(this.H + x);
    }
    let head = 0;
    while (head < q.length) {
      const id = q[head++];
      inQ[id] = 0;
      let r;
      if (id < this.H) {
        r = this.solveRow(id);
        if (r === CONTRADICTION || r === BUDGET_OUT) return r;
        if (r === 1) for (let i = 0; i < this.nCh; i++) push(this.H + this.ch[i]);
      } else {
        r = this.solveCol(id - this.H);
        if (r === CONTRADICTION || r === BUDGET_OUT) return r;
        if (r === 1) for (let i = 0; i < this.nCh; i++) push(this.ch[i]);
      }
    }
    return this.unknown === 0 ? SOLVED : STUCK;
  }

  // Unknown-cell counts per line, for the probe order and the branch
  // choice. A line's completions are useless here: on these loose puzzles
  // every line counts in the thousands, so "fewest unknowns" is the
  // constraint that actually separates lines.
  lineUnknowns() {
    const W = this.W;
    const H = this.H;
    const rowU = new Int32Array(H);
    const colU = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        if (this.grid[y * W + x] === UNKNOWN) {
          rowU[y]++;
          colU[x]++;
        }
      }
    }
    return { rowU, colU };
  }

  // Try unknown cells both ways on copies. A value that contradicts is
  // ruled out — and the surviving trial's whole grid is proven, so it is
  // copied wholesale, not just the one cell. When both trials stall, the
  // cells they agree on are forced all the same (consensus): a cell that
  // ends up filled whether this cell is filled or empty must be filled.
  // Full passes until a pass moves nothing: probing is only worth doing if
  // it is thorough, and the search branches on the probed grid, not on a
  // grid probed one cell at a time. Bounded by a fixed slice of the work
  // budget per call. Cells in the most determined lines go first.
  probe() {
    this.meter.probeCalls++;
    const W = this.W;
    const H = this.H;
    const startUsed = this.meter.used;
    let movedAny = false;
    for (let pass = 0; pass < 100; pass++) {
      let movedThisPass = false;
      const { rowU, colU } = this.lineUnknowns();
      const cells = [];
      for (let idx = 0; idx < W * H; idx++) {
        if (this.grid[idx] !== UNKNOWN) continue;
        const y = (idx / W) | 0;
        cells.push([Math.min(rowU[y], colU[idx - y * W]), idx]);
      }
      cells.sort((a, b) => (a[0] - b[0]) || (a[1] - b[1]));
      for (let n = 0; n < cells.length; n++) {
        const idx = cells[n][1];
        if (this.grid[idx] !== UNKNOWN) continue; // forced earlier this pass
        const y = (idx / W) | 0;
        const x = idx - y * W;
        const seed = [y, H + x];
        const tf = this.clone();
        tf.grid[idx] = FILLED;
        tf.unknown--;
        const rf = tf.propagate(seed);
        const te = this.clone();
        te.grid[idx] = EMPTY;
        te.unknown--;
        const re = te.propagate(seed);
        if (rf === SOLVED) {
          this.copyFrom(tf);
          return SOLVED;
        }
        if (re === SOLVED) {
          this.copyFrom(te);
          return SOLVED;
        }
        if (rf === BUDGET_OUT || re === BUDGET_OUT) return BUDGET_OUT;
        if (rf === CONTRADICTION && re === CONTRADICTION) return CONTRADICTION;
        if (rf === CONTRADICTION) {
          this.copyFrom(te);
          movedThisPass = true;
          movedAny = true;
          continue;
        }
        if (re === CONTRADICTION) {
          this.copyFrom(tf);
          movedThisPass = true;
          movedAny = true;
          continue;
        }
        // Both trials stall: agree on the cells they settled the same way.
        const seedList = [];
        const seen = new Set();
        const addSeed = (id) => {
          if (!seen.has(id)) {
            seen.add(id);
            seedList.push(id);
          }
        };
        let agreed = 0;
        for (let i = 0; i < W * H; i++) {
          if (this.grid[i] === UNKNOWN && tf.grid[i] !== UNKNOWN && tf.grid[i] === te.grid[i]) {
            const ay = (i / W) | 0;
            this.grid[i] = tf.grid[i];
            this.unknown--;
            addSeed(ay);
            addSeed(H + (i - ay * W));
            agreed++;
          }
        }
        if (agreed > 0) {
          const r2 = this.propagate(seedList);
          if (r2 === SOLVED) return SOLVED;
          if (r2 === CONTRADICTION || r2 === BUDGET_OUT) return r2;
          movedThisPass = true;
          movedAny = true;
        }
        if (this.meter.used - startUsed > PROBE_WORK || this.meter.used > this.limit) {
          return movedAny ? PROGRESS : STUCK;
        }
      }
      if (!movedThisPass) break;
    }
    return movedAny ? PROGRESS : STUCK;
  }

  // The most constrained line: fewest completions above one.
  pickBranchLine() {
    let best = null;
    let bestCnt = Infinity;
    for (let y = 0; y < this.H; y++) {
      const c = this.rowCnt[y];
      if (c > 1 && c < bestCnt) {
        bestCnt = c;
        best = { isRow: true, idx: y, cnt: c };
      }
    }
    for (let x = 0; x < this.W; x++) {
      const c = this.colCnt[x];
      if (c > 1 && c < bestCnt) {
        bestCnt = c;
        best = { isRow: false, idx: x, cnt: c };
      }
    }
    return best;
  }

  // All placements of one line consistent with the known cells, in
  // lexicographic order, at most BRANCH_CAP of them. A placement is a
  // Uint8Array of 0/1 over the line. Only called when the line's counted
  // completions are at most BRANCH_CAP.
  enumerateLine(line) {
    const W = this.W;
    const H = this.H;
    const clue = line.isRow ? this.rows[line.idx] : this.cols[line.idx];
    const L = line.isRow ? W : H;
    for (let i = 0; i < L; i++) {
      this.buf[i] = line.isRow
        ? this.grid[line.idx * W + i]
        : this.grid[i * W + line.idx];
    }
    const cells = this.buf.subarray(0, L);
    const k = clue.length;
    const sufMin = new Array(k + 1).fill(0);
    for (let j = k - 1; j >= 0; j--) sufMin[j] = sufMin[j + 1] + clue[j] + (j < k - 1 ? 1 : 0);
    const out = [];
    const cur = new Uint8Array(L);
    const rec = (j, pos) => {
      if (out.length >= BRANCH_CAP) return;
      if (j === k) {
        // The tail starts right after the last block: pos is one past its
        // would-be separator, and that cell must be empty too.
        const start = pos > 0 ? pos - 1 : 0;
        for (let i = start; i < L; i++) if (cells[i] === FILLED) return;
        out.push(cur.slice());
        return;
      }
      const len = clue[j];
      const lastStart = L - sufMin[j];
      for (let s = pos; s <= lastStart; s++) {
        let ok = true;
        for (let i = pos; i < s; i++) {
          if (cells[i] === FILLED) {
            ok = false;
            break;
          }
        }
        if (!ok) break; // a filled cell in the gap stays in every later gap
        for (let i = s; i < s + len; i++) {
          if (cells[i] === EMPTY) {
            ok = false;
            break;
          }
        }
        if (!ok) continue; // the empty cell slides out of the block as s grows
        if (j < k - 1 && cells[s + len] === FILLED) continue; // separator blocked
        for (let i = s; i < s + len; i++) cur[i] = 1;
        rec(j + 1, s + len + 1);
        for (let i = s; i < s + len; i++) cur[i] = 0;
        if (out.length >= BRANCH_CAP) return;
      }
    };
    rec(0, 0);
    this.meter.used += out.length;
    return out;
  }

  // Write one placement into the grid (only unknown cells change).
  // Returns the seed for the next propagation: the placed line itself plus
  // every perpendicular line crossing a changed cell.
  applyLine(line, placement) {
    const W = this.W;
    const seed = [];
    if (line.isRow) {
      seed.push(line.idx);
      const base = line.idx * W;
      for (let i = 0; i < W; i++) {
        if (this.grid[base + i] === UNKNOWN) {
          this.grid[base + i] = placement[i] ? FILLED : EMPTY;
          this.unknown--;
          seed.push(this.H + i);
        }
      }
    } else {
      seed.push(this.H + line.idx);
      for (let y = 0; y < this.H; y++) {
        const idx = y * W + line.idx;
        if (this.grid[idx] === UNKNOWN) {
          this.grid[idx] = placement[y] ? FILLED : EMPTY;
          this.unknown--;
          seed.push(y);
        }
      }
    }
    return seed;
  }

  // First unknown cell of a line, for single-cell branching.
  firstUnknown(line) {
    const W = this.W;
    if (line.isRow) {
      const base = line.idx * W;
      for (let x = 0; x < W; x++) if (this.grid[base + x] === UNKNOWN) return base + x;
    } else {
      for (let y = 0; y < this.H; y++) {
        const idx = y * W + line.idx;
        if (this.grid[idx] === UNKNOWN) return idx;
      }
    }
    return -1;
  }

  // The cell to branch on when no line is small enough to enumerate: the
  // first unknown cell of the line with the fewest unknown cells.
  pickBranchCell() {
    const W = this.W;
    const H = this.H;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (this.grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (this.grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    return best;
  }

  dfs(depth, seed) {
    this.meter.nodes++;
    const r = this.propagate(seed);
    if (r === SOLVED) return this.grid;
    if (r === CONTRADICTION || r === BUDGET_OUT) return null;
    if (depth <= this.probeDepth) {
      const pr = this.probe();
      if (pr === SOLVED) return this.grid;
      if (pr === CONTRADICTION || pr === BUDGET_OUT) return null;
      if (pr === PROGRESS) return this.dfs(depth, null);
    }
    const line = this.pickBranchLine();
    if (!line) return null;
    if (line.cnt <= BRANCH_CAP) {
      this.meter.lineBranches++;
      const placements = this.enumerateLine(line);
      if (placements.length === 0) return null;
      if (placements.length === 1) {
        const s = this.applyLine(line, placements[0]);
        return this.dfs(depth, s);
      }
      // Score every placement first: propagate a clone and keep the ones
      // that survive, most forcing first. A placement that contradicts is
      // dropped without ever descending into it, and a decisive placement
      // (one that settles many cells) is tried before a loose one, so a
      // wrong guess fails fast and a right one finishes fast. Each child
      // is already propagated, so its search continues with an empty seed.
      const scored = [];
      for (const p of placements) {
        const child = this.clone();
        const s = child.applyLine(line, p);
        const r = child.propagate(s);
        if (r === SOLVED) return child.grid;
        if (r === BUDGET_OUT) return null;
        if (r === CONTRADICTION) continue;
        scored.push([child.unknown, child]);
      }
      scored.sort((a, b) => a[0] - b[0]);
      for (const [, child] of scored) {
        const res = child.dfs(depth + 1, []);
        if (res) return res;
        if (this.meter.used > this.limit) return null;
      }
      return null;
    }
    // No line is small enough to enumerate: branch on one cell, filled first.
    this.meter.cellBranches++;
    const idx = this.pickBranchCell();
    if (idx < 0) return null;
    const y = (idx / this.W) | 0;
    const x = idx - y * this.W;
    for (const v of [FILLED, EMPTY]) {
      const child = this.clone();
      child.grid[idx] = v;
      child.unknown--;
      const res = child.dfs(depth + 1, [y, this.H + x]);
      if (res) return res;
      if (this.meter.used > this.limit) return null;
    }
    return null;
  }
}

// Solve one puzzle inside a counted-work budget. Returns the solved grid, or
// null when the budget ran out; the caller then answers with the propagated
// partial grid (unknown cells written empty: valid format, no points).
function solvePuzzle(puzzle, limit) {
  const s = new Solver(puzzle);
  s.limit = limit;
  const grid = s.dfs(0, null);
  return { grid, solved: grid !== null, used: s.meter.used, nodes: s.meter.nodes, partial: s.grid, meter: s.meter };
}

// Work budget per puzzle, by size: larger grids get more. Calibrated on the
// practice set so the whole set stays far inside the 60-second wall on one
// CPU. A global cap bounds the set's total counted work whatever the draw
// brings: the wall is one budget for the whole set, and a run past it earns
// nothing at all, so the cap is what keeps a hard draw from timing out.
const GLOBAL_WORK_LIMIT = 450000;

function budgetFor(puzzle) {
  const cells = puzzle.width * puzzle.height;
  if (cells <= 900) return 30000;
  if (cells <= 2600) return 200000;
  return 150000;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  let spent = 0; // counted work spent on the set so far
  for (let n = 0; n < ids.length; n++) {
    const id = ids[n];
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    // This instance's budget: its tier budget, or an equal share of what
    // the global cap has left for the instances still to come, whichever
    // is smaller — never less than a small floor so the answer is at least
    // the propagated grid. Sharing the remainder keeps the last instances
    // from starving when the early ones burn their whole budget.
    const remaining = ids.length - n;
    const fairShare = Math.floor((GLOBAL_WORK_LIMIT - spent) / remaining);
    const limit = Math.max(500, Math.min(budgetFor(puzzle), fairShare));
    const { grid, solved, used, nodes, partial, meter } = solvePuzzle(puzzle, limit);
    spent += used;
    const out = grid ?? partial;
    const lines = [];
    for (let y = 0; y < puzzle.height; y++) {
      let row = '';
      for (let x = 0; x < puzzle.width; x++) {
        row += out[y * puzzle.width + x] === FILLED ? '#' : '.';
      }
      lines.push(row);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
    if (process.env.MAKEFUN_DEBUG) {
      console.error(`${id} ${puzzle.width}x${puzzle.height} solved=${solved} work=${used} nodes=${nodes} probe=${meter.probeCalls} lineBr=${meter.lineBranches} cellBr=${meter.cellBranches}`);
    }
  }
}

// Only run as a program; importing this file (for tests) must not solve.
if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();

export { parsePuzzle, LineWork, Solver, solvePuzzle, UNKNOWN, FILLED, EMPTY };
