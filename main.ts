// Two-phase Rubik's Cube solver (Herbert Kociemba's algorithm, original implementation).
//
// Solves each scrambled 3x3x3 cube in a set of 10 as shortly as the node budget allows:
// a two-phase search (phase 1 reaches the subgroup <U, D, R2, F2, L2, B2>, phase 2 solves
// inside it), run on the cube and on its inverse, keeping the shorter solution. The phase-1
// lower bound also uses a combined twist+flip pruning table, which finds more subgroup
// states per node than the twist/slice and flip/slice tables alone.
//
// The search is run in three whole-cube frames (the identity frame and the frames with
// the R/L and F/B face pairs as the vertical axis), because each frame uses a different
// two-phase subgroup and the shortest solution over the three frames is often shorter
// than any single frame's. A frame is a space rotation of the facelet string plus a
// relabelling of the colours so the centres keep their face names; a solution in the
// framed cube maps back to the original cube by the inverse face map (powers preserved),
// and every candidate is verified on the original cube before it is accepted.
//
// The search is budgeted purely by node counts, never by the wall clock, so two
// executions on the same set produce byte-identical output.
//
// Usage (as the competition runs it): node main.ts, reading /input/<id>/cube.txt and writing
// /output/<id>/solution.txt. MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the directories.
//
// MIT License. SPDX-License-Identifier: MIT
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// ---------------------------------------------------------------- combinatorics
function Cnk(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i > n - k; i--, j++) { s *= i; s /= j; }
  return s;
}
function factorial(n) { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; }
// Combination rank: sorted positions p[0] < ... < p[k-1]; rank = sum C(p[i], i+1).
function combRank(pos) {
  let r = 0;
  for (let i = 0; i < pos.length; i++) r += Cnk(pos[i], i + 1);
  return r;
}
// Combination unrank: rank -> sorted positions, choosing k from n.
function combUnrank(rank, n, k) {
  const pos = new Array(k);
  let r = rank;
  for (let i = k - 1; i >= 0; i--) {
    let c = i;
    while (Cnk(c + 1, i + 1) <= r) c++;
    pos[i] = c;
    r -= Cnk(c, i + 1);
  }
  return pos;
}
// Permutation rank (Lehmer code): `order` lists the items in position order.
function permRank(order) {
  const k = order.length;
  const unused = [...order].sort((a, b) => a - b);
  let r = 0;
  for (let i = 0; i < k; i++) {
    const idx = unused.indexOf(order[i]);
    r += idx * factorial(k - 1 - i);
    unused.splice(idx, 1);
  }
  return r;
}
// Permutation unrank: rank -> order over the given labels.
function permUnrank(rank, labels) {
  const k = labels.length;
  const unused = [...labels].sort((a, b) => a - b);
  const order = new Array(k);
  let r = rank;
  for (let i = 0; i < k; i++) {
    const f = factorial(k - 1 - i);
    const idx = (r / f) | 0;
    r %= f;
    order[i] = unused[idx];
    unused.splice(idx, 1);
  }
  return order;
}

// ---------------------------------------------------------------- cubie model
// A cube is {cp:[8], co:[8], ep:[12], eo:[12]}. cp[i] = cubie at position i, co[i] = its twist;
// ep[i] = edge cubie at position i, eo[i] = its flip. Corner positions URF UFL ULB UBR DFR DLF
// DBL DRB (0..7); edge positions UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
function identityCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Basic quarter-turn moves. A move is {cp, co, ep, eo} with the convention
// newCp[to] = oldCp[move.cp[to]], newCo[to] = (oldCo[move.cp[to]] + move.co[to]) % 3
// (and the same for edges, mod 2). Derived from the cube's 3D geometry.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
function turnBasic(c, face) {
  const m = BASIC[face];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[m.cp[i]]; co[i] = (c.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[m.ep[i]]; eo[i] = (c.eo[m.ep[i]] + m.eo[i]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
// Apply move m = face*3 + power (0 quarter, 1 half, 2 counter-quarter) in place.
function turn(c, m) {
  const face = (m / 3) | 0, power = m % 3;
  for (let k = 0; k <= power; k++) turnBasic(c, face);
  return c;
}
function applyMoves(c, moves) { for (const m of moves) turn(c, m); return c; }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function inverseCube(c) {
  const inv = identityCube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
const invMove = (m) => { const f = (m / 3) | 0, p = m % 3; return f * 3 + (p === 1 ? 1 : (p === 0 ? 2 : 0)); };
const invSeq = (ms) => [...ms].reverse().map(invMove);
function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }
function cornerParity(c) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- facelet parsing
// Kociemba facelet order: faces U R F D L B, each 9 facelets row-major.
// Facelet index of face f, number n (1..9) is 9*f + n - 1.
const _f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [_f('U', 9), _f('R', 1), _f('F', 3)], [_f('U', 7), _f('F', 1), _f('L', 3)],
  [_f('U', 1), _f('L', 1), _f('B', 3)], [_f('U', 3), _f('B', 1), _f('R', 3)],
  [_f('D', 3), _f('F', 9), _f('R', 7)], [_f('D', 1), _f('L', 9), _f('F', 7)],
  [_f('D', 7), _f('B', 9), _f('L', 7)], [_f('D', 9), _f('R', 9), _f('B', 7)],
];
const EDGE_FACELET = [
  [_f('U', 6), _f('R', 2)], [_f('U', 8), _f('F', 2)], [_f('U', 4), _f('L', 2)], [_f('U', 2), _f('B', 2)],
  [_f('D', 6), _f('R', 8)], [_f('D', 2), _f('F', 8)], [_f('D', 4), _f('L', 8)], [_f('D', 8), _f('B', 8)],
  [_f('F', 6), _f('R', 4)], [_f('F', 4), _f('L', 6)], [_f('B', 6), _f('L', 4)], [_f('B', 4), _f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  const c = identityCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === s[CORNER_FACELET[i][(ori + 1) % 3]] && cc[2] === s[CORNER_FACELET[i][(ori + 2) % 3]]);
    if (j < 0) return null;
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0) return null;
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- coordinates
// twist: base-3 of co[0..6] (co[7] fixed by the sum being 0 mod 3). flip: base-2 of eo[0..10].
const N_TWIST = 2187, N_FLIP = 2048;
function twistGet(c) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + c.co[i]; return v; }
function twistSet(c, t) {
  let parity = 0;
  for (let i = 6; i >= 0; i--) { const o = t % 3; t = (t / 3) | 0; c.co[i] = o; parity += o; }
  c.co[7] = (3 - (parity % 3)) % 3;
  return c;
}
function flipGet(c) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + c.eo[i]; return v; }
function flipSet(c, f) {
  let parity = 0;
  for (let i = 10; i >= 0; i--) { const o = f % 2; f = (f / 2) | 0; c.eo[i] = o; parity += o; }
  c.eo[11] = (2 - (parity % 2)) % 2;
  return c;
}
// FRtoBR: the 4 slice edges (cubies 8..11) among the 12 edge positions.
// coordinate = combRank(positions of the slice cubies) * 24 + permRank(their order).
// slice (combination) = value / 24, slicePerm = value % 24. Total 495*24 = 11880.
// The solved slice (slice edges home at positions 8..11) has combination rank 494.
const N_FRTOBR = 11880, N_SLICE = 495, N_SLICE2 = 24, G1_SLICE = 494;
function frtoBrGet(c) {
  const pos = [], order = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { pos.push(i); order.push(c.ep[i]); }
  return combRank(pos) * 24 + permRank(order);
}
function frtoBrSet(c, v) {
  const comb = (v / 24) | 0, perm = v % 24;
  const pos = combUnrank(comb, 12, 4);
  const order = permUnrank(perm, [8, 9, 10, 11]);
  const ep = new Array(12).fill(-1);
  for (let i = 0; i < 4; i++) ep[pos[i]] = order[i];
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  let ri = 0;
  for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = rest[ri++];
  c.ep = ep;
  c.eo = new Array(12).fill(0);
  return c;
}
// corner6: corners 0..5 among the 8 corner positions. coordinate = combRank * 720 + permRank.
// Total 28*720 = 20160.
const N_CORNER6 = 20160;
function corner6Get(c) {
  const pos = [], order = [];
  for (let i = 0; i < 8; i++) if (c.cp[i] <= 5) { pos.push(i); order.push(c.cp[i]); }
  return combRank(pos) * 720 + permRank(order);
}
function corner6Set(c, v) {
  const comb = (v / 720) | 0, perm = v % 720;
  const pos = combUnrank(comb, 8, 6);
  const order = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
  const cp = new Array(8).fill(-1);
  for (let i = 0; i < 6; i++) cp[pos[i]] = order[i];
  const rest = [6, 7];
  let ri = 0;
  for (let i = 0; i < 8; i++) if (cp[i] === -1) cp[i] = rest[ri++];
  c.cp = cp;
  c.co = new Array(8).fill(0);
  return c;
}
// edge6 (phase 2 only): edges 0..5 among the 8 non-slice positions 0..7.
// coordinate = combRank * 720 + permRank. Total 28*720 = 20160. Returns -1 outside phase 2.
const N_EDGE6 = 20160;
function edge6Get(c) {
  const pos = [], order = [];
  for (let i = 0; i < 8; i++) if (c.ep[i] <= 5) { pos.push(i); order.push(c.ep[i]); }
  if (pos.length !== 6) return -1;
  return combRank(pos) * 720 + permRank(order);
}
function edge6Set(c, v) {
  const comb = (v / 720) | 0, perm = v % 720;
  const pos = combUnrank(comb, 8, 6);
  const order = permUnrank(perm, [0, 1, 2, 3, 4, 5]);
  const ep = new Array(12).fill(-1);
  for (let i = 0; i < 6; i++) ep[pos[i]] = order[i];
  const rest = [6, 7];
  let ri = 0;
  for (let i = 0; i < 8; i++) if (ep[i] === -1) ep[i] = rest[ri++];
  for (let i = 8; i < 12; i++) ep[i] = i;
  c.ep = ep;
  c.eo = new Array(12).fill(0);
  return c;
}

// ---------------------------------------------------------------- tables
// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const MOVE2_INDEX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, i) => { MOVE2_INDEX[m] = i; });
// Moves allowed after a move of face `last` (6 = none): no face twice running, and opposite
// faces only in the order U D, R L, F B (so U D and D U are not both tried).
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++)
    if (last === 6 || (face !== last && face !== last - 3))
      for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return out;
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)));
// Corner parity flips on a quarter turn (power 0 or 2), not on a half turn (power 1).
const parityAfter = (parity, m) => parity ^ ((m % 3 === 1) ? 0 : 1);
const ALL18 = Array.from({ length: 18 }, (_, i) => i);

// Move table: for each coordinate value, a fresh identity cube with that coordinate set; for
// each move, clone it, apply the move, read the new coordinate value.
function buildMoveTable(get, set, size, moves) {
  const table = new Int32Array(size * moves.length);
  for (let i = 0; i < size; i++) {
    const rep = identityCube();
    set(rep, i);
    for (let mi = 0; mi < moves.length; mi++) {
      const m = moves[mi];
      const face = (m / 3) | 0, power = m % 3;
      const c2 = cloneCube(rep);
      for (let k = 0; k <= power; k++) turnBasic(c2, face);
      table[i * moves.length + mi] = get(c2);
    }
  }
  return table;
}
// Pruning table by breadth-first search from index `start` over `moves`; `next(i, m)` gives the
// neighbour index. Each state is expanded once (queue). Unvisited stays 255.
function pruningTable(size, moves, next, start = 0) {
  const table = new Uint8Array(size).fill(255);
  table[start] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = start;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i] + 1;
    for (const m of moves) {
      const j = next(i, m);
      if (j >= 0 && j < size && table[j] === 255) {
        table[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return table;
}
function buildTables() {
  const T = {};
  T.twist = buildMoveTable(twistGet, twistSet, N_TWIST, ALL18);
  T.flip = buildMoveTable(flipGet, flipSet, N_FLIP, ALL18);
  T.frtoBr = buildMoveTable(frtoBrGet, frtoBrSet, N_FRTOBR, ALL18);
  T.corner6 = buildMoveTable(corner6Get, corner6Set, N_CORNER6, ALL18);
  // edge6 move table: MOVES2 only (the restricted coordinate is only defined in phase 2).
  T.edge6 = buildMoveTable(edge6Get, edge6Set, N_EDGE6, MOVES2);
  // slicePerm move table (MOVES2): a phase-2 state has FRtoBR = 494*24 + slicePerm.
  T.slicePerm = new Int32Array(24 * MOVES2.length);
  for (let sp = 0; sp < 24; sp++) {
    for (let mi = 0; mi < MOVES2.length; mi++) {
      const m = MOVES2[mi];
      T.slicePerm[sp * MOVES2.length + mi] = T.frtoBr[(G1_SLICE * 24 + sp) * 18 + m] % 24;
    }
  }
  // Phase-1 pruning tables (twist, slice) and (flip, slice); the search starts at the G1 slice.
  T.sliceTwist = pruningTable(N_TWIST * N_SLICE, ALL18, (i, m) => {
    const slice = i % N_SLICE, twist = (i / N_SLICE) | 0;
    const nt = T.twist[twist * 18 + m];
    const ns = (T.frtoBr[(slice * 24) * 18 + m] / 24) | 0;
    return nt * N_SLICE + ns;
  }, G1_SLICE);
  T.sliceFlip = pruningTable(N_FLIP * N_SLICE, ALL18, (i, m) => {
    const slice = i % N_SLICE, flip = (i / N_SLICE) | 0;
    const nf = T.flip[flip * 18 + m];
    const ns = (T.frtoBr[(slice * 24) * 18 + m] / 24) | 0;
    return nf * N_SLICE + ns;
  }, G1_SLICE);
  // Twist+flip combined pruning table (orientation-only distance to G1),
  // index twist*2048 + flip. Orientation alone often forces a longer phase 1
  // than the twist/slice and flip/slice tables admit, so this table raises
  // the phase-1 lower bound and finds more G1 states per node.
  const NTW = 2187, NFL = 2048;
  T.twistFlip = new Uint8Array(NTW * NFL).fill(255);
  T.twistFlip[0] = 0;
  {
    const q = new Int32Array(NTW * NFL);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const i = q[head++];
      const tw = (i / NFL) | 0, fl = i % NFL;
      const d = T.twistFlip[i] + 1;
      const tb = tw * 18, fb = fl * 18;
      for (let m = 0; m < 18; m++) {
        const j = T.twist[tb + m] * NFL + T.flip[fb + m];
        if (T.twistFlip[j] === 255) { T.twistFlip[j] = d; q[tail++] = j; }
      }
    }
  }
  // Phase-2 pruning tables (slicePerm, corner6, parity) and (slicePerm, edge6, parity).
  // Index encoding (slice-major): (slicePerm * 20160 + coord) * 2 + parity.
  T.corner2 = pruningTable(N_SLICE2 * N_CORNER6 * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const temp = (i / 2) | 0;
    const c = temp % N_CORNER6;
    const slice = (temp / N_CORNER6) | 0;
    const mi = MOVE2_INDEX[m];
    const nc = T.corner6[c * 18 + m];
    const ns = T.slicePerm[slice * MOVES2.length + mi];
    return (ns * N_CORNER6 + nc) * 2 + parityAfter(parity, m);
  });
  T.edge2 = pruningTable(N_SLICE2 * N_EDGE6 * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const temp = (i / 2) | 0;
    const e = temp % N_EDGE6;
    const slice = (temp / N_EDGE6) | 0;
    const mi = MOVE2_INDEX[m];
    const ne = T.edge6[e * MOVES2.length + mi];
    const ns = T.slicePerm[slice * MOVES2.length + mi];
    return (ns * N_EDGE6 + ne) * 2 + parityAfter(parity, m);
  });
  return T;
}

// ---------------------------------------------------------------- search
// Two-phase search for one cube. Returns {moves (array of move numbers, or null), nodes}.
// The node budget counts phase-1 and phase-2 search nodes; it is the only budget, so the
// result depends only on the cube and the budget, never on timing.
function solveCube(cube, T, nodeBudget, maxLength = 22) {
  const twist0 = twistGet(cube);
  const flip0 = flipGet(cube);
  const fb0 = frtoBrGet(cube);
  const corner60 = corner6Get(cube);
  const parity0 = cornerParity(cube);
  const ep0 = cube.ep.slice();
  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;
  const dist1 = (tw, fl, sl) => {
    const a = T.sliceTwist[tw * N_SLICE + sl];
    const b = T.sliceFlip[fl * N_SLICE + sl];
    const c = T.twistFlip[tw * 2048 + fl];
    let r = a > b ? a : b;
    return c > r ? c : r;
  };
  const dist2 = (sp, co6, ed6, par) => {
    const a = T.corner2[(sp * N_CORNER6 + co6) * 2 + par];
    const b = T.edge2[(sp * N_EDGE6 + ed6) * 2 + par];
    return a > b ? a : b;
  };
  // Replay the phase-1 prefix (path[0..d1-1]) on the initial edge permutation, then read edge6.
  function edge6AtG1(d1) {
    let ep = ep0.slice();
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      const face = (m / 3) | 0, power = m % 3;
      for (let k = 0; k <= power; k++) {
        const mv = BASIC[face];
        const nep = new Array(12);
        for (let j = 0; j < 12; j++) nep[j] = ep[mv.ep[j]];
        ep = nep;
      }
    }
    const tmp = identityCube();
    tmp.ep = ep;
    return edge6Get(tmp);
  }
  function phase2(depth, togo, sp, co6, ed6, par, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(sp, co6, ed6, par) === 0;
    if (dist2(sp, co6, ed6, par) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const mi = MOVE2_INDEX[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        T.slicePerm[sp * MOVES2.length + mi],
        T.corner6[co6 * 18 + m],
        T.edge6[ed6 * MOVES2.length + mi],
        parityAfter(par, m),
        (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }
  function startPhase2(d1, fb, co6, par) {
    const sp = fb % N_SLICE2;
    const ed6 = edge6AtG1(d1);
    if (ed6 < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(sp, co6, ed6, par);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, sp, co6, ed6, par, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }
  function phase1(depth, togo, tw, fl, fb, co6, par, last) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      const slice = (fb / N_SLICE2) | 0;
      if (dist1(tw, fl, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth, fb, co6, par);
      return;
    }
    const slice = (fb / N_SLICE2) | 0;
    if (dist1(tw, fl, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1,
        T.twist[tw * 18 + m],
        T.flip[fl * 18 + m],
        T.frtoBr[fb * 18 + m],
        T.corner6[co6 * 18 + m],
        parityAfter(par, m),
        (m / 3) | 0);
      if (stop) return;
    }
  }
  const d1min = dist1(twist0, flip0, (fb0 / N_SLICE2) | 0);
  for (let d1 = d1min; d1 < bestLen && !stop; d1++) {
    phase1(0, d1, twist0, flip0, fb0, corner60, parity0, 6);
  }
  return { moves: best, nodes: Math.min(spent, nodeBudget) };
}

// ---------------------------------------------------------------- whole-cube frames
// A facelet (face, row, col) has 3D coordinates on the cube surface; a whole-cube
// rotation rotates both the facelet's position and its face normal. Faces in order
// U R F D L B, each 9 facelets row-major, Kociemba order.
function faceletXYZ(f, r, c) {
  switch (f) {
    case 0: return [c - 1, 1, r - 1];      // U
    case 1: return [1, 1 - r, 1 - c];      // R
    case 2: return [c - 1, 1 - r, 1];      // F
    case 3: return [c - 1, -1, 1 - r];     // D
    case 4: return [-1, 1 - r, c - 1];     // L
    case 5: return [1 - c, 1 - r, -1];     // B
  }
}
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceFromNormal(n) {
  if (n[1] === 1) return 0;
  if (n[0] === 1) return 1;
  if (n[2] === 1) return 2;
  if (n[1] === -1) return 3;
  if (n[0] === -1) return 4;
  return 5;
}
function faceletRC(f, x, y, z) {
  switch (f) {
    case 0: return [z + 1, x + 1];
    case 1: return [1 - y, 1 - z];
    case 2: return [1 - y, x + 1];
    case 3: return [1 - z, x + 1];
    case 4: return [1 - y, z + 1];
    case 5: return [1 - y, 1 - x];
  }
}
// Rotate a facelet string in space. `rot` maps (x, y, z) to the rotated coordinates.
function rotFacelets(s, rot) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const p = faceletXYZ(f, r, c);
    const n = FACE_NORMAL[f];
    const p2 = rot(p[0], p[1], p[2]);
    const n2 = rot(n[0], n[1], n[2]);
    const f2 = faceFromNormal(n2);
    const rc = faceletRC(f2, p2[0], p2[1], p2[2]);
    out[9 * f2 + 3 * rc[0] + rc[1]] = s[9 * f + 3 * r + c];
  }
  return out.join('');
}
// Relabel the colours of a facelet string: map[old letter] = new letter.
function relabelFacelets(s, map) {
  let out = '';
  for (let i = 0; i < s.length; i++) out += map[s[i]];
  return out;
}
// Frame X: rotate so U->F->D->B->U (the R/L pair becomes the vertical axis).
// The centres move B->U, U->F, F->D, D->B, so the colours are relabelled to keep the face names.
const frameX = (s) => relabelFacelets(rotFacelets(s, (x, y, z) => [x, -z, y]), { B: 'U', U: 'F', F: 'D', D: 'B', R: 'R', L: 'L' });
// Frame Z: rotate so U->R->D->L->U (the F/B pair becomes the vertical axis).
// The centres move L->U, U->R, R->D, D->L.
const frameZ = (s) => relabelFacelets(rotFacelets(s, (x, y, z) => [y, -x, z]), { L: 'U', U: 'R', R: 'D', D: 'L', F: 'F', B: 'B' });
// Map a move (face*3 + power) from a framed cube back to the original cube.
// Face-index maps, indexed by the framed face: X: U->B, R->R, F->U, D->F, L->L, B->D;
// Z: U->L, R->U, F->F, D->R, L->D, B->B. Powers are preserved.
const MAPX = [5, 1, 0, 2, 4, 3];
const MAPZ = [4, 0, 2, 1, 3, 5];
function mapMovesBack(moves, faceMap) {
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}

// ---------------------------------------------------------------- driver
// Node budget per search direction. Three frames, forward plus the inverse where it
// can help, run the whole set in about 20 seconds on one CPU, inside the 60-second
// wall budget.
const NODES_PER_DIRECTION = 6000000;
// Try the inverse cube when the forward solution is long (20 moves or more) or missing: the
// inverse search explores a different tree and often finds a shorter solution.
const INVERSE_THRESHOLD = 20;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const T = buildTables();
for (const entry of readdirSync(I, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : 1))) {
  if (!entry.isDirectory()) continue;
  const id = entry.name;
  const str = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(str);
  let moves = null;
  if (cube !== null) {
    // A candidate solution (move numbers on the original cube) is accepted only if
    // replaying it on the original cube actually solves it.
    const consider = (cand) => {
      if (cand === null) return;
      const test = cloneCube(cube);
      applyMoves(test, cand);
      if (isSolved(test) && (moves === null || cand.length < moves.length)) moves = cand;
    };
    const frames = [
      { str, back: (ms) => ms },
      { str: frameX(str), back: (ms) => mapMovesBack(ms, MAPX) },
      { str: frameZ(str), back: (ms) => mapMovesBack(ms, MAPZ) },
    ];
    for (const fr of frames) {
      const fcube = fromFacelets(fr.str);
      if (fcube === null) continue;
      const fwd = solveCube(fcube, T, NODES_PER_DIRECTION);
      if (fwd.moves) consider(fr.back(fwd.moves));
      if (!fwd.moves || fwd.moves.length >= INVERSE_THRESHOLD) {
        const inv = solveCube(inverseCube(fcube), T, NODES_PER_DIRECTION);
        if (inv.moves) consider(fr.back(invSeq(inv.moves)));
      }
    }
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
