// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Original implementation: exact DP line solving (Batenburg-Kosters style
// forward/backward reachability, as described in the published nonogram
// literature) + propagation to a fixed point + shortlist probing + depth-first
// search with gain-based branching. Deterministic: every budget is counted in
// line solves, never wall-clock time; no Date, no Math.random, fixed orders.
//
// Input:  /input/<id>/puzzle.txt  (or $MAKEFUN_INPUT_DIR)
// Output: /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR)
//   one line per row, '#' filled, '.' empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Scratch buffers reused by the DP routines (never re-entered, so sharing
// them across calls is safe and avoids an allocation per line solve).
const SCR = {
  emp: new Int32Array(80),
  fil: new Int32Array(80),
  fwd: new Uint8Array(40 * 80),
  bwd: new Uint8Array(40 * 80),
  canEmpty: new Uint8Array(80),
  cover: new Int32Array(80),
  ways: new Int32Array(40 * 80),
  dp: new Int32Array(40 * 80),
};

// ---------------------------------------------------------------- parsing
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    if (s === undefined) return [];
    const t = (s || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((v) => v > 0);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

// ------------------------------------------------------- exact line solver
// cells: Int8Array of UNKNOWN/FILLED/EMPTY, length L. clue: block lengths.
// Writes into out the cells forced in every placement consistent with the
// known cells. Returns false on contradiction (no consistent placement).
// Also returns, via the returned object, how many consistent placements
// there are (capped at cap) for branch decisions.
function solveLine(cells, clue, out, cap = 0) {
  const L = cells.length;
  const k = clue.length;
  const empBefore = SCR.emp;
  const filBefore = SCR.fil;
  for (let i = 0; i < L; i++) {
    empBefore[i + 1] = empBefore[i] + (cells[i] === EMPTY ? 1 : 0);
    filBefore[i + 1] = filBefore[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const freeOfEmpty = (a, b) => empBefore[b] - empBefore[a] === 0;
  const freeOfFilled = (a, b) => filBefore[b] - filBefore[a] === 0;

  // fwd[j][i]: first j blocks fit inside cells [0, i). The buffers are
  // shared across calls with different strides, so zero the whole tables
  // first: cells never written below (fwd[j][0], bwd[j][L]) must read 0.
  const W = L + 1;
  const fwd = SCR.fwd;
  fwd.fill(0, 0, (k + 1) * W);
  const W2 = L + 2;
  const bwd = SCR.bwd;
  bwd.fill(0, 0, (k + 1) * W2);
  for (let i = 0; i <= L; i++) fwd[i] = freeOfFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W + i - 1] === 1 && cells[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && freeOfEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && cells[s - 1] !== FILLED && fwd[(j - 1) * W + s - 1] === 1;
        }
      }
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return { ok: false, placements: 0 };
  // bwd[j][i]: blocks j..k-1 fit inside cells [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = freeOfFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = cells[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && freeOfEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && cells[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  // A cell can be empty iff some split point j leaves it between blocks.
  const canEmpty = SCR.canEmpty;
  canEmpty.fill(0, 0, L);
  for (let c = 0; c < L; c++) {
    if (cells[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  // A cell can be filled iff some block placement covers it.
  const cover = SCR.cover;
  cover.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!freeOfEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1
        : s >= 1 && cells[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1
        : e < L && cells[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      cover[s]++; cover[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += cover[c];
    const mayFill = run > 0;
    const mayEmpty = canEmpty[c] === 1;
    if (!mayFill && !mayEmpty) return { ok: false, placements: 0 };
    out[c] = mayFill && mayEmpty ? UNKNOWN : mayFill ? FILLED : EMPTY;
  }
  let placements = 0;
  if (cap > 0) placements = countPlacements(cells, clue, fwd, W, cap);
  return { ok: true, placements };
}

// Number of consistent placements of the blocks, capped at cap. Uses the
// same forward table: ways[j][i] counts placements of the first j blocks
// inside [0, i).
function countPlacements(cells, clue, fwd, W, cap) {
  const L = cells.length;
  const k = clue.length;
  const empBefore = SCR.emp;
  for (let i = 0; i < L; i++) empBefore[i + 1] = empBefore[i] + (cells[i] === EMPTY ? 1 : 0);
  const freeOfEmpty = (a, b) => empBefore[b] - empBefore[a] === 0;
  const ways = SCR.ways;
  ways.fill(0, 0, (k + 1) * W);
  for (let i = 0; i <= L; i++) ways[i] = fwd[i] === 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let n = 0;
      if (ways[j * W + i - 1] > 0 && cells[i - 1] !== FILLED) n += ways[j * W + i - 1];
      const s = i - len;
      if (s >= 0 && freeOfEmpty(s, i)) {
        if (j === 1) n += ways[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) n += ways[(j - 1) * W + s - 1];
      }
      ways[j * W + i] = n > cap ? cap : n;
    }
  }
  return ways[k * W + L];
}

// Enumerate every consistent placement of a line as a filled-cell mask
// (Uint8Array over the line), leftmost first. Only called when the count is
// known small (<= 8).
function enumeratePlacements(cells, clue, outList) {
  const L = cells.length;
  const k = clue.length;
  const cur = new Uint8Array(L);
  const place = (j, from) => {
    if (j === k) {
      for (let i = from; i < L; i++) if (cells[i] === FILLED) return;
      outList.push(cur.slice());
      return;
    }
    const len = clue[j];
    const rest = clue.slice(j + 1).reduce((a, b) => a + b + 1, 0);
    for (let s = from; s + len + rest <= L; s++) {
      let bad = false;
      for (let i = s; i < s + len; i++) if (cells[i] === EMPTY) { bad = true; break; }
      if (bad) continue;
      if (s > 0 && cells[s - 1] === FILLED) continue;
      if (s + len < L && cells[s + len] === FILLED) continue;
      let gapBad = false;
      for (let i = from; i < s; i++) if (cells[i] === FILLED) { gapBad = true; break; }
      if (gapBad) break;
      for (let i = s; i < s + len; i++) cur[i] = 1;
      place(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = 0;
    }
  };
  place(0, 0);
}

// ------------------------------------------------------------- propagation
// Solve every dirty line to a fixed point. budget: {work, limit} counted in
// line solves. Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
function propagate(puz, grid, budget, dirtyR, dirtyC) {
  const { w, h, rows, cols } = puz;
  const rowBuf = new Int8Array(w);
  const rowOut = new Int8Array(w);
  const colBuf = new Int8Array(h);
  const colOut = new Int8Array(h);
  for (;;) {
    let moved = false;
    for (let y = 0; y < h; y++) {
      if (!dirtyR[y]) continue;
      dirtyR[y] = 0;
      for (let x = 0; x < w; x++) rowBuf[x] = grid[y * w + x];
      if (++budget.work > budget.limit) return 'budget';
      const r = solveLine(rowBuf, rows[y], rowOut);
      if (!r.ok) return 'contradiction';
      for (let x = 0; x < w; x++) {
        if (rowOut[x] !== rowBuf[x]) { grid[y * w + x] = rowOut[x]; dirtyC[x] = 1; moved = true; }
      }
    }
    for (let x = 0; x < w; x++) {
      if (!dirtyC[x]) continue;
      dirtyC[x] = 0;
      for (let y = 0; y < h; y++) colBuf[y] = grid[y * w + x];
      if (++budget.work > budget.limit) return 'budget';
      const r = solveLine(colBuf, cols[x], colOut);
      if (!r.ok) return 'contradiction';
      for (let y = 0; y < h; y++) {
        if (colOut[y] !== colBuf[y]) { grid[y * w + x] = colOut[y]; dirtyR[y] = 1; moved = true; }
      }
    }
    if (!moved) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(puz, grid) ? 'solved' : 'contradiction';
}

function verify(puz, grid) {
  const { w, h, rows, cols } = puz;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < h; y++) if (!same(clueOf(grid.subarray(y * w, (y + 1) * w)), rows[y])) return false;
  for (let x = 0; x < w; x++) {
    const col = new Int8Array(h);
    for (let y = 0; y < h; y++) col[y] = grid[y * w + x];
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

// Trial: set one cell, propagate a copy. Returns {status, grid, gain} where
// gain counts newly assigned cells. 'budget' is never a contradiction.
function trial(puz, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const before = countKnown(g);
  const dirtyR = new Uint8Array(puz.h);
  const dirtyC = new Uint8Array(puz.w);
  dirtyR[(cell / puz.w) | 0] = 1;
  dirtyC[cell % puz.w] = 1;
  const status = propagate(puz, g, budget, dirtyR, dirtyC);
  return { status, grid: g, gain: countKnown(g) - before };
}

// Full probing: line solving, then every unknown cell tried both ways; a
// value that contradicts is ruled out (the other trial's grid is kept), the
// cells both trials agree on are set, and passes repeat until nothing moves.
// Standard "probing" from the nonogram literature. 'budget' is never a
// contradiction: a trial cut off by the budget counts as undecided.
function probeFull(puz, grid, budget) {
  const dr = new Uint8Array(puz.h).fill(1);
  const dc = new Uint8Array(puz.w).fill(1);
  let r = propagate(puz, grid, budget, dr, dc);
  if (r !== 'stuck') return r;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puz, grid, cell, FILLED, budget);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trial(puz, grid, cell, EMPTY, budget);
      if (b.status === 'solved') { grid.set(b.grid); return 'solved'; }
      if (a.status === 'budget' || b.status === 'budget') return 'budget';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') { grid.set(b.grid); moved = true; continue; }
      if (b.status === 'contradiction') { grid.set(a.grid); moved = true; continue; }
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i]; changed = true;
        }
      }
      if (changed) {
        const dr2 = new Uint8Array(puz.h).fill(1);
        const dc2 = new Uint8Array(puz.w).fill(1);
        const s = propagate(puz, grid, budget, dr2, dc2);
        if (s !== 'stuck') return s;
        moved = true;
      }
    }
  }
  return 'stuck';
}

// Minimum Hamming distance from a line of 0/1 cells to any string satisfying
// its clue (min-cost DP over block placements). Charged as 1 work unit by
// callers through the budget counter.
function lineDistance(cells, clue, budget) {
  if (budget) budget.work++;
  const L = cells.length;
  const k = clue.length;
  const empBefore = SCR.emp;
  for (let i = 0; i < L; i++) empBefore[i + 1] = empBefore[i] + (cells[i] === 0 ? 1 : 0);
  const blockCost = (s, e) => empBefore[e] - empBefore[s];
  const INF = 1e9;
  const dp = SCR.dp;
  dp.fill(INF, 0, (k + 1) * (L + 1));
  // dp[0][i]: no blocks in [0, i): every filled cell there costs 1.
  let fil = 0;
  for (let i = 0; i <= L; i++) {
    dp[i] = fil;
    if (i < L && cells[i] === 1) fil++;
  }
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      // Cell i-1 empty: pay 1 if it is filled.
      let best = dp[j * (L + 1) + i - 1] + (cells[i - 1] === 1 ? 1 : 0);
      // Block j ends at i-1, occupying [s, i).
      const s = i - len;
      if (s >= 0) {
        // First j-1 blocks inside [0, s-1), separator cell s-1 empty, then
        // the block itself (each EMPTY cell inside it costs 1 to fill).
        const base = j === 1 ? (s === 0 ? 0 : dp[s - 1]) : (s >= 1 ? dp[(j - 1) * (L + 1) + s - 1] : INF);
        const sep = s === 0 ? 0 : (cells[s - 1] === 1 ? 1 : 0);
        const cand = base + sep + blockCost(s, i);
        if (cand < best) best = cand;
      }
      dp[j * (L + 1) + i] = best;
    }
  }
  return dp[k * (L + 1) + L];
}

// Deterministic PRNG (xorshift32) with a fixed seed: same sequence every run.
function makeRng(seed) {
  let s = seed >>> 0 || 1;
  return () => {
    s ^= s << 13; s ^= s >>> 17; s ^= s << 5;
    s >>>= 0;
    return s / 4294967296;
  };
}

// Tabu local search for puzzles where propagation settles almost nothing.
// Energy E = sum over rows and columns of min Hamming distance to a
// clue-satisfying string. Moves are single-cell flips; at each step a
// violated line is picked (seeded), its best flip is taken (tabu list forbids
// immediately reversing recent flips unless it beats the best energy seen),
// with occasional seeded noise. Restarts re-randomize from seeded row-valid
// placements. All budgets are counted in lineDistance evaluations, never time.
function localSearch(puz, grid, budget, evalLimit) {
  const { w, h, rows, cols } = puz;
  const cells = new Int8Array(w * h); // 0 empty, 1 filled
  for (let i = 0; i < grid.length; i++) cells[i] = grid[i] === FILLED ? 1 : 0;
  const rowCells = (y) => cells.subarray(y * w, (y + 1) * w);
  const colCells = (x) => {
    const c = new Int8Array(h);
    for (let y = 0; y < h; y++) c[y] = cells[y * w + x];
    return c;
  };
  const rowDist = new Int32Array(h);
  const colDist = new Int32Array(w);
  let energy = 0;
  const recomputeAll = () => {
    energy = 0;
    for (let y = 0; y < h; y++) { rowDist[y] = lineDistance(rowCells(y), rows[y], budget); energy += rowDist[y]; }
    for (let x = 0; x < w; x++) { colDist[x] = lineDistance(colCells(x), cols[x], budget); energy += colDist[x]; }
  };
  recomputeAll();
  if (energy === 0) { writeCells(puz, grid, cells); return 'solved'; }
  const evalStart = budget.work;
  const TABU = 12;
  const tabu = new Int32Array(w * h).fill(-1);
  let bestEnergy = energy;
  let bestCells = cells.slice();
  let sinceImprove = 0;
  let step = 0;
  let rng = makeRng(0x9e3779b9 ^ (w * 131 + h * 17 + 1));
  const randomRowPlacement = (y) => {
    // Leftmost valid placement of row y's clue, then seeded random extra
    // slack distribution: pick a random consistent placement by walking the
    // DP with seeded choices. Simple version: random valid placement via
    // rejection-free construction using placement counting.
    const clue = rows[y];
    const L = w;
    const line = new Int8Array(L);
    let pos = 0;
    for (let j = 0; j < clue.length; j++) {
      const rest = clue.slice(j + 1).reduce((a, b) => a + b + 1, 0);
      const maxStart = L - rest - clue[j];
      const s = pos + Math.floor(rng() * (maxStart - pos + 1));
      for (let i = s; i < s + clue[j]; i++) line[i] = 1;
      pos = s + clue[j] + 1;
    }
    return line;
  };
  while (budget.work - evalStart < evalLimit) {
    step++;
    // Pick a violated line, seeded.
    const badRows = [];
    const badCols = [];
    for (let y = 0; y < h; y++) if (rowDist[y] > 0) badRows.push(y);
    for (let x = 0; x < w; x++) if (colDist[x] > 0) badCols.push(x);
    const useRow = badRows.length > 0 && (badCols.length === 0 || rng() < 0.5);
    let lineCells;
    let lineIdx;
    let isRow;
    if (useRow) {
      lineIdx = badRows[(rng() * badRows.length) | 0];
      isRow = true;
      lineCells = rowCells(lineIdx);
    } else {
      lineIdx = badCols[(rng() * badCols.length) | 0];
      isRow = false;
      lineCells = colCells(lineIdx);
    }
    const clue = isRow ? rows[lineIdx] : cols[lineIdx];
    const n = lineCells.length;
    // Evaluate every flip in this line by its total energy delta.
    let bestDelta = Infinity;
    let bestPos = -1;
    const noise = rng() < 0.03;
    for (let p = 0; p < n; p++) {
      const y = isRow ? lineIdx : p;
      const x = isRow ? p : lineIdx;
      const cell = y * w + x;
      const old = lineCells[p];
      lineCells[p] = 1 - old;
      // Column lines are copies, so flip the grid cell too; row lines are
      // views of the grid and already flipped it.
      if (!isRow) cells[cell] = 1 - cells[cell];
      const dLine = lineDistance(lineCells, clue, budget);
      const dCross = isRow
        ? lineDistance(colCells(x), cols[x], budget)
        : lineDistance(rowCells(y), rows[y], budget);
      lineCells[p] = old;
      if (!isRow) cells[cell] = 1 - cells[cell];
      const oldLine = isRow ? rowDist[lineIdx] : colDist[lineIdx];
      const oldCross = isRow ? colDist[x] : rowDist[y];
      const delta = (dLine - oldLine) + (dCross - oldCross);
      const tabuBlocked = tabu[cell] > step && !(energy + delta < bestEnergy);
      if (tabuBlocked) continue;
      if (delta < bestDelta || (delta === bestDelta && rng() < 0.5)) {
        bestDelta = delta;
        bestPos = p;
      }
    }
    if (bestPos < 0) {
      // Everything tabu: force a seeded random flip in the line.
      bestPos = (rng() * n) | 0;
      bestDelta = 0;
    }
    const y = isRow ? lineIdx : bestPos;
    const x = isRow ? bestPos : lineIdx;
    const cell = y * w + x;
    let fy = y;
    let fx = x;
    if (noise) {
      const rp = (rng() * n) | 0;
      fy = isRow ? lineIdx : rp;
      fx = isRow ? rp : lineIdx;
      cells[fy * w + fx] = 1 - cells[fy * w + fx];
      tabu[fy * w + fx] = step + TABU;
    } else {
      cells[cell] = 1 - cells[cell];
      tabu[cell] = step + TABU;
    }
    // Recompute the two affected lines' distances exactly.
    rowDist[fy] = lineDistance(rowCells(fy), rows[fy], budget);
    colDist[fx] = lineDistance(colCells(fx), cols[fx], budget);
    energy = 0;
    for (let i = 0; i < h; i++) energy += rowDist[i];
    for (let i = 0; i < w; i++) energy += colDist[i];
    if (energy === 0) { writeCells(puz, grid, cells); return 'solved'; }
    if (energy < bestEnergy) {
      bestEnergy = energy;
      bestCells = cells.slice();
      sinceImprove = 0;
    } else if (++sinceImprove > 800) {
      // Restart: fresh seeded row-valid placements.
      for (let ry = 0; ry < h; ry++) {
        const pl = randomRowPlacement(ry);
        for (let rx = 0; rx < w; rx++) cells[ry * w + rx] = pl[rx];
      }
      tabu.fill(-1);
      recomputeAll();
      if (energy === 0) { writeCells(puz, grid, cells); return 'solved'; }
      if (energy < bestEnergy) { bestEnergy = energy; bestCells = cells.slice(); }
      sinceImprove = 0;
      rng = makeRng(0x9e3779b9 ^ (w * 131 + h * 17 + step));
    }
    if (budget.work - evalStart >= evalLimit) break;
  }
  // Keep the best grid seen (fewest violated lines is as good as it gets).
  writeCells(puz, grid, bestCells);
  return 'stuck';
}

function writeCells(puz, grid, cells) {
  for (let i = 0; i < grid.length; i++) grid[i] = cells[i] === 1 ? FILLED : EMPTY;
}

function countKnown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] !== UNKNOWN) n++;
  return n;
}

// ------------------------------------------------------- shortlist probing
// At a stuck node: pick up to SHORTLIST unknown cells with the smallest
// (row unknowns + column unknowns), ties by cell index. Try both values for
// each; commit anything forced (contradiction on one side, or assignments
// both trials agree on). Returns {status, branch} where branch is the best
// cell to guess on ({cell, gainF, gainE}) or null when a commit happened
// (caller should propagate again) or the node is settled.
const SHORTLIST = 8;

function probeShortlist(puz, grid, budget) {
  const { w, h } = puz;
  const rowUnk = new Int32Array(h);
  const colUnk = new Int32Array(w);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    if (grid[y * w + x] === UNKNOWN) { rowUnk[y]++; colUnk[x]++; }
  }
  const cands = [];
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNKNOWN) continue;
    cands.push({ cell: i, score: rowUnk[(i / w) | 0] + colUnk[i % w] });
  }
  cands.sort((a, b) => (a.score - b.score) || (a.cell - b.cell));
  const short = cands.slice(0, SHORTLIST);
  let best = null;
  for (const { cell } of short) {
    const a = trial(puz, grid, cell, FILLED, budget);
    if (a.status === 'solved') { grid.set(a.grid); return { status: 'solved', branch: null }; }
    const b = trial(puz, grid, cell, EMPTY, budget);
    if (b.status === 'solved') { grid.set(b.grid); return { status: 'solved', branch: null }; }
    if (a.status === 'budget' || b.status === 'budget') return { status: 'budget', branch: null };
    if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', branch: null };
    if (a.status === 'contradiction') { grid.set(b.grid); return { status: 'committed', branch: null }; }
    if (b.status === 'contradiction') { grid.set(a.grid); return { status: 'committed', branch: null }; }
    // Both stuck: agree-on assignments are forced.
    let changed = false;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
        grid[i] = a.grid[i]; changed = true;
      }
    }
    if (changed) return { status: 'committed', branch: null };
    const minGain = Math.min(a.gain, b.gain);
    if (!best || minGain > best.minGain || (minGain === best.minGain && cell < best.cell)) {
      best = { cell, minGain, gainF: a.gain, gainE: b.gain };
    }
  }
  return { status: 'stuck', branch: best };
}

// ------------------------------------------- whole-line placement branching
// If some line has 2..8 consistent placements, return {line, isRow, index,
// placements}; otherwise null. Placements counted by DP, capped at 9.
function tinyLine(puz, grid, budget) {
  const { w, h, rows, cols } = puz;
  const buf = new Int8Array(Math.max(w, h));
  const out = new Int8Array(Math.max(w, h));
  for (let y = 0; y < h; y++) {
    let unk = 0;
    for (let x = 0; x < w; x++) { buf[x] = grid[y * w + x]; if (buf[x] === UNKNOWN) unk++; }
    if (unk === 0 || unk > 20) continue;
    if (++budget.work > budget.limit) return null;
    const r = solveLine(buf.subarray(0, w), rows[y], out.subarray(0, w), 9);
    if (!r.ok) return { contradiction: true };
    if (r.placements >= 2 && r.placements <= 8) {
      const list = [];
      enumeratePlacements(buf.subarray(0, w), rows[y], list);
      return { isRow: true, index: y, placements: list };
    }
  }
  for (let x = 0; x < w; x++) {
    let unk = 0;
    for (let y = 0; y < h; y++) { buf[y] = grid[y * w + x]; if (buf[y] === UNKNOWN) unk++; }
    if (unk === 0 || unk > 20) continue;
    if (++budget.work > budget.limit) return null;
    const r = solveLine(buf.subarray(0, h), cols[x], out.subarray(0, h), 9);
    if (!r.ok) return { contradiction: true };
    if (r.placements >= 2 && r.placements <= 8) {
      const list = [];
      enumeratePlacements(buf.subarray(0, h), cols[x], list);
      return { isRow: false, index: x, placements: list };
    }
  }
  return null;
}

// ------------------------------------------------------------------- search
// Depth-first search over propagation + probing + branching. budget is a
// shared {work, limit} counter. Returns 'solved' | 'stuck' | 'budget'.
function search(puz, grid, budget) {
  const { w, h } = puz;
  const dirtyR = new Uint8Array(h).fill(1);
  const dirtyC = new Uint8Array(w).fill(1);
  const status = propagate(puz, grid, budget, dirtyR, dirtyC);
  if (status === 'solved') return 'solved';
  if (status === 'contradiction' || status === 'budget') return status;
  // Probe until it stops committing, then branch.
  for (;;) {
    const p = probeShortlist(puz, grid, budget);
    if (p.status === 'solved') return 'solved';
    if (p.status === 'contradiction' || p.status === 'budget') return p.status;
    if (p.status === 'committed') {
      const dr = new Uint8Array(h).fill(1);
      const dc = new Uint8Array(w).fill(1);
      const s = propagate(puz, grid, budget, dr, dc);
      if (s === 'solved') return 'solved';
      if (s === 'contradiction' || s === 'budget') return s;
      continue;
    }
    // Stuck with a branch cell: try a tiny-domain line first when one
    // exists, else the best-gain cell.
    const tl = tinyLine(puz, grid, budget);
    if (tl && tl.contradiction) return 'contradiction';
    if (tl) {
      for (const pl of tl.placements) {
        const g = grid.slice();
        if (tl.isRow) {
          for (let x = 0; x < w; x++) if (pl[x] === 1) g[tl.index * w + x] = FILLED;
          for (let x = 0; x < w; x++) if (pl[x] === 0 && g[tl.index * w + x] === UNKNOWN) g[tl.index * w + x] = EMPTY;
        } else {
          for (let y = 0; y < h; y++) if (pl[y] === 1) g[y * w + tl.index] = FILLED;
          for (let y = 0; y < h; y++) if (pl[y] === 0 && g[y * w + tl.index] === UNKNOWN) g[y * w + tl.index] = EMPTY;
        }
        const r = search(puz, g, budget);
        if (r === 'solved') { grid.set(g); return 'solved'; }
        if (r === 'budget') return 'budget';
      }
      return 'stuck';
    }
    if (!p.branch) return 'stuck';
    const { cell } = p.branch;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = search(puz, g, budget);
      if (r === 'solved') { grid.set(g); return 'solved'; }
      if (r === 'budget') return 'budget';
    }
    return 'stuck';
  }
}

// --------------------------------------------------------------------- main
// Per-puzzle plan, in phases that share one work budget (never the clock):
//  1. full probing, capped at 40% of the puzzle budget;
//  2. DFS with shortlist probing + tiny-line branching, capped at half of
//     what is left (the main path for every size once probing is capped);
//  3. tabu local search with whatever remains (last resort for the big
//     dense puzzles where propagation settles almost nothing).
function solvePuzzle(puz, grid, budget) {
  const total = budget.limit;
  const area = puz.w * puz.h;
  // Full probing is the strongest phase for small/medium puzzles, so give
  // it a generous cap there; on the big dense puzzles it settles almost
  // nothing, so cap it low and save the budget for DFS / local search.
  const probeCap = area <= 1000 ? total : area <= 2600 ? Math.min(total, 150000) : 60000;
  budget.limit = budget.work + probeCap;
  let r = probeFull(puz, grid, budget);
  if (r === 'solved' || r === 'contradiction') return r;
  budget.limit = budget.work + Math.floor((total - budget.work) * 0.5);
  r = search(puz, grid, budget);
  if (r === 'solved') return r;
  budget.limit = total;
  if (budget.work >= total) return 'budget';
  return localSearch(puz, grid, budget, Math.min(total - budget.work, 300000));
}

function budgetFor(puz, globalLeft, puzzlesLeft) {
  const area = puz.w * puz.h;
  let n;
  if (area <= 1000) n = 40000;
  else if (area <= 2600) n = 200000;
  else n = 400000;
  // Fair share of what is left, so later puzzles are never starved; unused
  // work rolls over to the puzzles after them.
  return Math.min(n, Math.max(0, Math.ceil(globalLeft / puzzlesLeft)));
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_WORK = 1200000;
let globalWork = 0;
const IDS = readdirSync(IN).sort();

for (let idx = 0; idx < IDS.length; idx++) {
  const id = IDS[idx];
  let puz = null;
  let grid = null;
  try {
    puz = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
    if (!puz.w || !puz.h || Number.isNaN(puz.w) || Number.isNaN(puz.h)) throw new Error('bad size');
    grid = new Int8Array(puz.w * puz.h);
    const budget = { work: 0, limit: budgetFor(puz, GLOBAL_WORK - globalWork, IDS.length - idx) };
    solvePuzzle(puz, grid, budget);
    globalWork += budget.work;
  } catch (e) {
    // Never let one bad instance kill the run: fall back to an all-empty
    // grid of the parsed size (or a 1x1 grid when even that failed).
    const w = puz && puz.w ? puz.w : 1;
    const h = puz && puz.h ? puz.h : 1;
    grid = new Int8Array(w * h);
    puz = { w, h };
  }
  // Always write a well-formed grid: solved, or the best partial grid with
  // unknowns written empty (valid format, earns 0 but keeps the entry
  // 'passed' on format).
  const lines = [];
  for (let y = 0; y < puz.h; y++) {
    let row = '';
    for (let x = 0; x < puz.w; x++) row += grid[y * puz.w + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), lines.join('\n') + '\n');
}
