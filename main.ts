// Rubik's Cube solver, variant A — Kociemba two-phase search.
//
// Phase 1 drives the cube into the subgroup G1 (corners and edges oriented,
// E-slice edges in the slice) with an IDA* search over 18 moves, guided by
// two pruning tables (twist+slice, flip+slice). Phase 2 solves inside G1
// with the 10 subgroup moves, guided by two more pruning tables
// (corner-permutation+slice, edge-permutation+slice). The whole search is
// budgeted by counted nodes, never by the wall clock, so two executions
// write the same bytes. All tables are built at startup from the cube
// definition; nothing is read from anywhere but /input.
//
// Scoring (kit rules): a solved cube earns 200 + 800 * min(1, par/moves)^2,
// par = scramble length - 2 (14..16), so short solutions matter a lot.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2];
// Phase-2 moves: U, U2, U', D, D2, D', R2, L2, F2, B2 (move numbers).
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Face turns in the order U R F D L B, as cubie permutations and orientation
// deltas (the kit's published cube definition: corners URF UFL ULB UBR DFR
// DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR).
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions (Kociemba order, faces U R F D L B, nine facelets each).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n < 13; n++) {
  BINOM.push([1]);
  for (let k = 1; k <= 4; k++) {
    BINOM[n].push(k > n ? 0 : (BINOM[n - 1][k - 1] ?? 0) + (BINOM[n - 1][k] ?? 0));
  }
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---- cubie state helpers (used at table-build time and to replay prefixes) ----
const _tcp = new Array(8);
const _tco = new Array(8);
const _tep = new Array(12);
const _teo = new Array(12);
function turnFace(cp, co, ep, eo, f) {
  const p = BASIC_CP[f];
  const o = BASIC_CO[f];
  const q = BASIC_EP[f];
  const r = BASIC_EO[f];
  for (let i = 0; i < 8; i++) { _tcp[i] = cp[p[i]]; _tco[i] = (co[p[i]] + o[i]) % 3; }
  for (let i = 0; i < 12; i++) { _tep[i] = ep[q[i]]; _teo[i] = (eo[q[i]] + r[i]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = _tcp[i]; co[i] = _tco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = _tep[i]; eo[i] = _teo[i]; }
}
function applyMove(cp, co, ep, eo, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(cp, co, ep, eo, f);
}

function parseCube(s) {
  s = s.trim();
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    const key = s[fl[ori]] + s[fl[(ori + 1) % 3]] + s[fl[(ori + 2) % 3]];
    cp[i] = CORNER_COLOR.indexOf(key);
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    const j = EDGE_COLOR.indexOf(a + b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; }
    else { ep[i] = EDGE_COLOR.indexOf(b + a); eo[i] = 1; }
  }
  return { cp, co, ep, eo };
}

// ---- coordinates ----
function permRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    r += c * FACT[p.length - 1 - i];
  }
  return r;
}
function permUnrank(r, n) {
  const p = new Array(n);
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let d = Math.floor(r / f);
    r -= d * f;
    let k = -1;
    for (let v = 0; v < n; v++) {
      if (used[v]) continue;
      if (d === 0) { k = v; break; }
      d--;
    }
    p[i] = k;
    used[k] = true;
  }
  return p;
}
function twistCoord(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function coFromTwist(t) {
  const co = new Array(8);
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function flipCoord(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function eoFromFlip(f) {
  const eo = new Array(12);
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; s += eo[i]; f >>= 1; }
  eo[11] = s % 2;
  return eo;
}
// Rank of the set of slots holding the four E-slice edges (values 8..11),
// counted from the far end so the solved arrangement ranks 0.
function sliceCoord(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(11 - i);
  pos.sort((a, b) => a - b);
  let r = 0;
  for (let j = 0; j < 4; j++) r += BINOM[pos[j]][j + 1];
  return r;
}
function epFromSlice(s) {
  const qp = new Array(4);
  let rest = s;
  for (let j = 3; j >= 0; j--) {
    let v = j;
    while (BINOM[v + 1][j + 1] <= rest) v++;
    qp[j] = v;
    rest -= BINOM[v][j + 1];
  }
  const ep = new Array(12);
  const sliceSlots = new Set(qp.map((q) => 11 - q));
  let si = 0;
  let ui = 0;
  for (let i = 0; i < 12; i++) {
    if (sliceSlots.has(i)) ep[i] = 8 + si++;
    else ep[i] = ui++;
  }
  return ep;
}

// ---- move tables (built once at startup) ----
let twistMove;
let flipMove;
let sliceMove;
let cpMove;
let epMove;
let spMove;

function buildMoveTables() {
  twistMove = new Int16Array(2187 * 18);
  flipMove = new Int16Array(2048 * 18);
  sliceMove = new Int16Array(495 * 18);
  cpMove = new Int32Array(40320 * 10);
  epMove = new Int32Array(40320 * 10);
  spMove = new Int16Array(24 * 10);
  const idCp = [0, 1, 2, 3, 4, 5, 6, 7];
  const idEp = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const zeroCo = [0, 0, 0, 0, 0, 0, 0, 0];
  const zeroEo = new Array(12).fill(0);
  for (let t = 0; t < 2187; t++) {
    for (let m = 0; m < 18; m++) {
      const cp = idCp.slice();
      const co = coFromTwist(t);
      const ep = idEp.slice();
      const eo = zeroEo.slice();
      applyMove(cp, co, ep, eo, m);
      twistMove[t * 18 + m] = twistCoord(co);
    }
  }
  for (let f = 0; f < 2048; f++) {
    for (let m = 0; m < 18; m++) {
      const cp = idCp.slice();
      const co = zeroCo.slice();
      const ep = idEp.slice();
      const eo = eoFromFlip(f);
      applyMove(cp, co, ep, eo, m);
      flipMove[f * 18 + m] = flipCoord(eo);
    }
  }
  for (let s = 0; s < 495; s++) {
    for (let m = 0; m < 18; m++) {
      const cp = idCp.slice();
      const co = zeroCo.slice();
      const ep = epFromSlice(s);
      const eo = zeroEo.slice();
      applyMove(cp, co, ep, eo, m);
      sliceMove[s * 18 + m] = sliceCoord(ep);
    }
  }
  for (let c = 0; c < 40320; c++) {
    const perm = permUnrank(c, 8);
    for (let g = 0; g < 10; g++) {
      const cp = perm.slice();
      const co = zeroCo.slice();
      const ep = idEp.slice();
      const eo = zeroEo.slice();
      applyMove(cp, co, ep, eo, G1[g]);
      cpMove[c * 10 + g] = permRank(cp);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const perm = permUnrank(e, 8);
    for (let g = 0; g < 10; g++) {
      const cp = idCp.slice();
      const co = zeroCo.slice();
      const ep = perm.concat([8, 9, 10, 11]);
      const eo = zeroEo.slice();
      applyMove(cp, co, ep, eo, G1[g]);
      epMove[e * 10 + g] = permRank(ep.slice(0, 8));
    }
  }
  for (let s = 0; s < 24; s++) {
    const perm = permUnrank(s, 4);
    for (let g = 0; g < 10; g++) {
      const cp = idCp.slice();
      const co = zeroCo.slice();
      const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(perm.map((v) => v + 8));
      const eo = zeroEo.slice();
      applyMove(cp, co, ep, eo, G1[g]);
      spMove[s * 10 + g] = permRank(ep.slice(8).map((v) => v - 8));
    }
  }
}

// ---- pruning tables (breadth-first distances in coordinate projections) ----
function bfsPrun(nA, nB, moveA, moveB, nMoves) {
  const size = nA * nB;
  const dist = new Int8Array(size).fill(-1);
  const qA = new Int32Array(size);
  const qB = new Int32Array(size);
  let head = 0;
  let tail = 1;
  dist[0] = 0;
  qA[0] = 0;
  qB[0] = 0;
  while (head < tail) {
    const a = qA[head];
    const b = qB[head];
    head++;
    const d = dist[a * nB + b] + 1;
    for (let m = 0; m < nMoves; m++) {
      const na = moveA[a * nMoves + m];
      const nb = moveB[b * nMoves + m];
      const idx = na * nB + nb;
      if (dist[idx] === -1) {
        dist[idx] = d;
        qA[tail] = na;
        qB[tail] = nb;
        tail++;
      }
    }
  }
  return dist;
}

let prunFS; // slice * 2048 + flip
let prunTS; // slice * 2187 + twist
let prunCP; // corner-perm * 24 + slice-perm
let prunEP; // edge-perm * 24 + slice-perm

function buildPruning() {
  prunFS = bfsPrun(495, 2048, sliceMove, flipMove, 18);
  prunTS = bfsPrun(495, 2187, sliceMove, twistMove, 18);
  prunCP = bfsPrun(40320, 24, cpMove, spMove, 10);
  prunEP = bfsPrun(40320, 24, epMove, spMove, 10);
}

// ---- search: counted nodes only, no clock, fully deterministic ----
// Strategy (collect-and-probe): phase 1 enumerates G1 prefixes cheaply
// (tight depth limits, no phase-2 work while enumerating); every distinct
// prefix is scored by its potential (prefix depth + phase-2 lower bound)
// and the best prefixes are probed with a capped iterative-deepening
// phase 2, which returns SHORT completions. A greedy first-found phase 2
// is kept only as a fallback guarantee. A plain greedy phase 2 returns
// 17-18 move completions even for prefixes whose true distance is 7-11,
// so shortness must come from iterative deepening, never from first-found.
const TOTAL_NODES = 60000000;
let nodes = 0;
let nodeLimit = 0;
let aborted = false;
let bestLen = 99;
let bestMoves = null;
// Per-limit node cap inside one iterative-deepening phase-2 probe, and a
// per-prefix cap across all its limits.
const P2_LIMIT_CAP = 60000;
const P2_PREFIX_CAP = 400000;
let p2Start = 0;
let p2Abort = false;
let p2ProbeLimit = 0;
let foundDepth2 = 0;
// Collected G1 prefixes: parallel arrays, deduplicated by G1-state key.
const PRE_MAX = 60000;
const preD1 = new Int16Array(PRE_MAX);
const preC2 = new Int32Array(PRE_MAX);
const preE2 = new Int32Array(PRE_MAX);
const preS2 = new Int32Array(PRE_MAX);
const preH2 = new Int16Array(PRE_MAX);
const prePath = new Int16Array(PRE_MAX * 14);
let preCount = 0;
let preSeen = null;
// The scrambled cube each search starts from: phase-1 tracks coordinates,
// so reaching G1 means (scrambled cube + prefix) is in G1, and the prefix
// must be replayed from the scrambled cube, never from the solved one.
let baseCp;
let baseCo;
let baseEp;
let baseEo;
const path1 = new Int16Array(30);
const path2 = new Int16Array(30);
// Per-depth candidate ordering buffers (moves sorted by heuristic, best first).
const ordG1 = [];
const ordH1 = [];
const ordG2 = [];
const ordH2 = [];
for (let d = 0; d < 30; d++) {
  ordG1.push(new Int16Array(18));
  ordH1.push(new Int16Array(18));
  ordG2.push(new Int16Array(10));
  ordH2.push(new Int16Array(10));
}

function h1(tw, fl, sl) {
  const a = prunTS[sl * 2187 + tw];
  const b = prunFS[sl * 2048 + fl];
  return a > b ? a : b;
}
function h2(cp, ep, sp) {
  const a = prunCP[cp * 24 + sp];
  const b = prunEP[ep * 24 + sp];
  return a > b ? a : b;
}

function dfs2(cp, ep, sp, depth, limit, prevFace) {
  if (aborted || p2Abort) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (nodes - p2Start > P2_LIMIT_CAP || nodes > p2ProbeLimit) { p2Abort = true; return false; }
  const h = h2(cp, ep, sp);
  if (h === 0) { foundDepth2 = depth; return true; }
  if (depth + h > limit) return false;
  const rowG = ordG2[depth];
  const rowH = ordH2[depth];
  let n = 0;
  for (let g = 0; g < 10; g++) {
    const m = G1[g];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
    const nc = cpMove[cp * 10 + g];
    const ne = epMove[ep * 10 + g];
    const ns = spMove[sp * 10 + g];
    const hh = h2(nc, ne, ns);
    if (depth + 1 + hh > limit) continue;
    let k = n;
    while (k > 0 && rowH[k - 1] > hh) {
      rowG[k] = rowG[k - 1];
      rowH[k] = rowH[k - 1];
      k--;
    }
    rowG[k] = g;
    rowH[k] = hh;
    n++;
  }
  for (let i = 0; i < n; i++) {
    const g = rowG[i];
    path2[depth] = G1[g];
    if (dfs2(cpMove[cp * 10 + g], epMove[ep * 10 + g], spMove[sp * 10 + g], depth + 1, limit, (G1[g] / 3) | 0)) return true;
    if (aborted || p2Abort) return false;
  }
  return false;
}

// Iterative-deepening phase 2 for one prefix: try limits from the lower
// bound upward; the first limit with a solution gives a short completion.
// Each limit is node-capped (a hard prefix needs more work than it is
// worth) and the whole probe is capped too. Returns the completion moves
// or null. path2/foundDepth2 hold the winning completion on success.
function probePrefix(cp, ep, sp, h2start, prefixMoves) {
  p2ProbeLimit = nodes + P2_PREFIX_CAP;
  for (let lim = h2start; lim <= 18; lim++) {
    if (aborted || nodes >= p2ProbeLimit) return null;
    p2Start = nodes;
    p2Abort = false;
    foundDepth2 = 0;
    if (dfs2(cp, ep, sp, 0, lim, -1)) {
      return prefixMoves.concat(Array.from(path2.slice(0, foundDepth2)));
    }
    // If the search completed without aborting, no solution exists at
    // this limit: the next limit is the correct IDA* step. If it aborted
    // on the cap, the next (looser) limit may still find one quickly.
  }
  return null;
}

// Greedy first-found phase 2, used only as a fallback guarantee: it always
// finds a completion within the diameter, but a long one.
function greedyPrefix(cp, ep, sp, prefixMoves) {
  p2ProbeLimit = nodes + 1000000;
  p2Start = nodes;
  p2Abort = false;
  foundDepth2 = 0;
  if (dfs2greedy(cp, ep, sp, 0, 18, -1)) {
    return prefixMoves.concat(Array.from(path2.slice(0, foundDepth2)));
  }
  return null;
}

function dfs2greedy(cp, ep, sp, depth, limit, prevFace) {
  if (aborted || p2Abort) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (nodes > p2ProbeLimit) { p2Abort = true; return false; }
  const h = h2(cp, ep, sp);
  if (h === 0) { foundDepth2 = depth; return true; }
  if (depth + h > limit) return false;
  const rowG = ordG2[depth];
  const rowH = ordH2[depth];
  let n = 0;
  for (let g = 0; g < 10; g++) {
    const m = G1[g];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
    const nc = cpMove[cp * 10 + g];
    const ne = epMove[ep * 10 + g];
    const ns = spMove[sp * 10 + g];
    const hh = h2(nc, ne, ns);
    if (depth + 1 + hh > limit) continue;
    let k = n;
    while (k > 0 && rowH[k - 1] > hh) {
      rowG[k] = rowG[k - 1];
      rowH[k] = rowH[k - 1];
      k--;
    }
    rowG[k] = g;
    rowH[k] = hh;
    n++;
  }
  for (let i = 0; i < n; i++) {
    const g = rowG[i];
    path2[depth] = G1[g];
    if (dfs2greedy(cpMove[cp * 10 + g], epMove[ep * 10 + g], spMove[sp * 10 + g], depth + 1, limit, (G1[g] / 3) | 0)) return true;
    if (aborted || p2Abort) return false;
  }
  return false;
}

function enumDfs1(tw, fl, sl, depth, limit, prevFace) {
  if (aborted) return;
  if (++nodes > nodeLimit) { aborted = true; return; }
  const h = h1(tw, fl, sl);
  if (depth + h > limit) return;
  if (h === 0) {
    // Replay the prefix from the scrambled cube to get phase-2 coordinates.
    const cp = baseCp.slice();
    const co = baseCo.slice();
    const ep = baseEp.slice();
    const eo = baseEo.slice();
    for (let i = 0; i < depth; i++) applyMove(cp, co, ep, eo, path1[i]);
    const c2 = permRank(cp);
    const e2 = permRank(ep.slice(0, 8));
    const s2 = permRank(ep.slice(8).map((v) => v - 8));
    const key = (c2 * 40320 + e2) * 24 + s2;
    if (!preSeen.has(key) && preCount < PRE_MAX) {
      preSeen.add(key);
      const k = preCount++;
      preD1[k] = depth;
      preC2[k] = c2;
      preE2[k] = e2;
      preS2[k] = s2;
      preH2[k] = h2(c2, e2, s2);
      for (let i = 0; i < depth; i++) prePath[k * 14 + i] = path1[i];
    }
    return;
  }
  if (depth >= limit) return;
  const rowG = ordG1[depth];
  const rowH = ordH1[depth];
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
    const ntw = twistMove[tw * 18 + m];
    const nfl = flipMove[fl * 18 + m];
    const nsl = sliceMove[sl * 18 + m];
    const hh = h1(ntw, nfl, nsl);
    if (depth + 1 + hh > limit) continue;
    let k = n;
    while (k > 0 && rowH[k - 1] > hh) {
      rowG[k] = rowG[k - 1];
      rowH[k] = rowH[k - 1];
      k--;
    }
    rowG[k] = m;
    rowH[k] = hh;
    n++;
  }
  for (let i = 0; i < n; i++) {
    const m = rowG[i];
    path1[depth] = m;
    enumDfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth + 1, limit, (m / 3) | 0);
    if (aborted) return;
  }
}

function solveOne(st, share) {
  const tw = twistCoord(st.co);
  const fl = flipCoord(st.eo);
  const sl = sliceCoord(st.ep);
  baseCp = st.cp.slice();
  baseCo = st.co.slice();
  baseEp = st.ep.slice();
  baseEo = st.eo.slice();
  bestLen = 99;
  bestMoves = null;
  preCount = 0;
  preSeen = new Set();
  const startNodes = nodes;
  // Half the share enumerates prefixes, half probes them.
  const enumLimit = startNodes + Math.floor(share / 2);
  nodeLimit = enumLimit;
  aborted = false;
  for (let d1 = 9; d1 <= 13; d1++) {
    aborted = false;
    enumDfs1(tw, fl, sl, 0, d1, -1);
    if (nodes >= enumLimit) break;
  }
  // Order prefixes by potential: prefix depth + phase-2 lower bound.
  // Ties keep enumeration order (stable sort), so the result is fully
  // deterministic.
  const order = [];
  for (let k = 0; k < preCount; k++) order.push(k);
  order.sort((a, b) => {
    const pa = preD1[a] + preH2[a];
    const pb = preD1[b] + preH2[b];
    if (pa !== pb) return pa - pb;
    return preD1[a] - preD1[b];
  });
  nodeLimit = startNodes + share;
  aborted = false;
  for (let oi = 0; oi < order.length; oi++) {
    if (nodes >= nodeLimit) break;
    const k = order[oi];
    const d1 = preD1[k];
    // Even the lower bound cannot beat the incumbent: skip.
    if (d1 + preH2[k] >= bestLen) continue;
    const prefixMoves = [];
    for (let i = 0; i < d1; i++) prefixMoves.push(prePath[k * 14 + i]);
    aborted = false;
    const sol = probePrefix(preC2[k], preE2[k], preS2[k], preH2[k], prefixMoves);
    if (sol && sol.length < bestLen) {
      bestLen = sol.length;
      bestMoves = sol;
    }
    if (aborted) break;
  }
  if (!bestMoves && preCount > 0) {
    // Fallback guarantee: greedy phase 2 on the best-potential prefixes.
    nodeLimit = startNodes + share + Math.floor(share / 2);
    for (let oi = 0; oi < order.length && oi < 5; oi++) {
      const k = order[oi];
      const d1 = preD1[k];
      const prefixMoves = [];
      for (let i = 0; i < d1; i++) prefixMoves.push(prePath[k * 14 + i]);
      aborted = false;
      const sol = greedyPrefix(preC2[k], preE2[k], preS2[k], prefixMoves);
      if (sol) { bestLen = sol.length; bestMoves = sol; break; }
      if (aborted) break;
    }
  }
  return bestMoves;
}

// ---- driver ----
function main() {
  buildMoveTables();
  buildPruning();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  for (let idx = 0; idx < ids.length; idx++) {
    const id = ids[idx];
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8');
    const st = parseCube(text);
    const share = Math.max(200000, Math.floor((TOTAL_NODES - nodes) / (ids.length - idx)));
    const moves = solveOne(st, share);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ? moves.map(moveName).join(' ') : '') + '\n');
  }
}
main();
// end of solver
