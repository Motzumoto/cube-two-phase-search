// Two-phase Rubik's cube solver (Kociemba's algorithm), searched past the first answer under a fixed node budget
// across six views of each cube (three rotations about the URF-DBL axis, each also inverted). No clock is read, so
// two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 5.5e7; // nodes per cube on average; a cube that finishes early leaves its rest to the next
let cubeBudget = BUDGET;

type C = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const id = (): C => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: Array(8).fill(0), ep: [...Array(12).keys()], eo: Array(12).fill(0) });
const mul = (a: C, b: C): C => ({
  cp: b.cp.map((p) => a.cp[p]),
  co: b.cp.map((p, i) => (a.co[p] + b.co[i]) % 3),
  ep: b.ep.map((p) => a.ep[p]),
  eo: b.ep.map((p, i) => (a.eo[p] + b.eo[i]) % 2),
});
const eq = (a: C, b: C) => ['cp', 'co', 'ep', 'eo'].every((k) => (a as any)[k].join() === (b as any)[k].join());

// Basic quarter turns U R F D L B in cubie form (Kociemba's tables).
const B6: C[] = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: Array(12).fill(0) },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: Array(12).fill(0) },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: Array(12).fill(0) },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const MV: C[] = []; // move m = 3*face + (0: quarter, 1: half, 2: counter)
for (const b of B6) { let c = b; for (let k = 0; k < 3; k++) { MV.push(c); c = mul(c, b); } }
const NAME = (m: number) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelets (Kociemba order U R F D L B) to cubies.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = [[0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1], [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5]];
const EC = [[0, 1], [0, 2], [0, 4], [0, 5], [3, 1], [3, 2], [3, 4], [3, 5], [2, 1], [2, 4], [5, 4], [5, 1]];
function fromFacelets(s: string): C {
  const f = [...s].map((ch) => 'URFDLB'.indexOf(ch));
  const c = id();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (f[CF[i][o]] !== 0 && f[CF[i][o]] !== 3) o++;
    const a = f[CF[i][(o + 1) % 3]], b = f[CF[i][(o + 2) % 3]];
    for (let j = 0; j < 8; j++) if (CC[j][1] === a && CC[j][2] === b) { c.cp[i] = j; c.co[i] = o; }
  }
  for (let i = 0; i < 12; i++) for (let j = 0; j < 12; j++) {
    if (f[EF[i][0]] === EC[j][0] && f[EF[i][1]] === EC[j][1]) { c.ep[i] = j; c.eo[i] = 0; }
    if (f[EF[i][0]] === EC[j][1] && f[EF[i][1]] === EC[j][0]) { c.ep[i] = j; c.eo[i] = 1; }
  }
  return c;
}

// Coordinates.
const Cn = (n: number, k: number) => { let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return k < 0 || k > n ? 0 : Math.round(r); };
const getTwist = (c: C) => c.co.slice(0, 7).reduce((a, v) => a * 3 + v, 0);
const getFlip = (c: C) => c.eo.slice(0, 11).reduce((a, v) => a * 2 + v, 0);
function getSlice(c: C) { let r = 0, k = 0; for (let p = 0; p < 12; p++) if (c.ep[p] >= 8) r += Cn(p, ++k); return r; }
function permRank(a: number[]) { let r = 0; for (let i = 0; i < a.length; i++) { let s = 0; for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) s++; r = r * (a.length - i) + s; } return r; }
function permUnrank(r: number, n: number) {
  const d: number[] = []; for (let i = n - 1; i >= 0; i--) { d.unshift(r % (n - i)); r = Math.floor(r / (n - i)); }
  const left = [...Array(n).keys()]; return d.map((x) => left.splice(x, 1)[0]);
}
const getCP = (c: C) => permRank(c.cp);
const getUD = (c: C) => permRank(c.ep.slice(0, 8));
const getSP = (c: C) => permRank(c.ep.slice(8).map((e) => e - 8));
const SLICE0 = getSlice(id());

const N_TW = 2187, N_FL = 2048, N_SL = 495, N_P8 = 40320, N_SP = 24;
const twMv = new Uint16Array(N_TW * 18), flMv = new Uint16Array(N_FL * 18), slMv = new Uint16Array(N_SL * 18);
const cpMv = new Uint16Array(N_P8 * 18), udMv = new Uint16Array(N_P8 * 18), spMv = new Uint8Array(N_SP * 18);
{
  for (let t = 0; t < N_TW; t++) {
    const c = id(); let x = t, s = 0;
    for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; s += c.co[i]; x = (x / 3) | 0; }
    c.co[7] = (15 - s) % 3;
    for (let m = 0; m < 18; m++) twMv[t * 18 + m] = getTwist(mul(c, MV[m]));
  }
  for (let t = 0; t < N_FL; t++) {
    const c = id(); let x = t, s = 0;
    for (let i = 10; i >= 0; i--) { c.eo[i] = x & 1; s += c.eo[i]; x >>= 1; }
    c.eo[11] = s & 1;
    for (let m = 0; m < 18; m++) flMv[t * 18 + m] = getFlip(mul(c, MV[m]));
  }
  for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++) for (let d = b + 1; d < 12; d++) for (let e = d + 1; e < 12; e++) {
    const c = id(); const pos = [a, b, d, e]; let k = 8, o = 0;
    for (let p = 0; p < 12; p++) c.ep[p] = pos.includes(p) ? k++ : o++;
    const s = getSlice(c);
    for (let m = 0; m < 18; m++) slMv[s * 18 + m] = getSlice(mul(c, MV[m]));
  }
  for (let r = 0; r < N_P8; r++) {
    const c = id(); c.cp = permUnrank(r, 8);
    const e = id(); e.ep = [...permUnrank(r, 8), 8, 9, 10, 11];
    for (let m = 0; m < 18; m++) { cpMv[r * 18 + m] = getCP(mul(c, MV[m])); udMv[r * 18 + m] = getUD(mul(e, MV[m])); }
  }
  for (let r = 0; r < N_SP; r++) {
    const e = id(); e.ep = [0, 1, 2, 3, 4, 5, 6, 7, ...permUnrank(r, 4).map((x) => x + 8)];
    for (let m = 0; m < 18; m++) spMv[r * 18 + m] = getSP(mul(e, MV[m]));
  }
}
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2

// Pruning tables by breadth-first search: dist[a*nb + b].
function prune(na: number, nb: number, ma: ArrayLike<number>, mb: ArrayLike<number>, moves: number[], start: number) {
  const t = new Int8Array(na * nb).fill(-1); t[start] = 0; let done = 1, d = 0;
  while (done < na * nb) {
    for (let i = 0; i < na * nb; i++) if (t[i] === d) {
      const a = (i / nb) | 0, b = i % nb;
      for (const m of moves) { const j = ma[a * 18 + m] * nb + mb[b * 18 + m]; if (t[j] < 0) { t[j] = d + 1; done++; } }
    }
    d++;
  }
  return t;
}
const ALL = [...Array(18).keys()];
const pTS = prune(N_TW, N_SL, twMv, slMv, ALL, SLICE0);
const pFS = prune(N_FL, N_SL, flMv, slMv, ALL, SLICE0);
const pCS = prune(N_P8, N_SP, cpMv, spMv, P2, 0);
const pUS = prune(N_P8, N_SP, udMv, spMv, P2, 0);

const pTF = prune(N_TW, N_FL, twMv, flMv, ALL, 0);

// Moves allowed after a move of face `last` (6: none yet): never the same face, opposite faces only as U D, R L, F B.
const NEXT1: number[][] = [], NEXT2: number[][] = [];
for (let last = 0; last <= 6; last++) {
  const okf = (f: number) => last === 6 || (f !== last && f !== last - 3);
  NEXT1.push(ALL.filter((m) => okf((m / 3) | 0)));
  NEXT2.push(P2.filter((m) => okf((m / 3) | 0)));
}
const IS_P2 = ALL.map((m) => P2.includes(m));
// Edge permutation of each move as a lookup: new position i holds old position EPM[m*12+i].
const EPM = new Uint8Array(18 * 12); MV.forEach((M, m) => M.ep.forEach((p, i) => (EPM[m * 12 + i] = p)));

// Search state, shared by every view of one cube.
let nodes = 0, budget = 0, bestLen = 99, bestSol: number[] | null = null, bestView = 0;
const path = new Int8Array(32), p2 = new Int8Array(32);
let view = 0, viewEp: number[] = [], viewCp = 0, d1 = 0;
const ep = new Uint8Array(12), ep2 = new Uint8Array(12);

function phase2(cp: number, ud: number, sp: number, depth: number, last: number, at: number): boolean {
  if (depth === 0) return cp === 0 && ud === 0 && sp === 0;
  const nx = NEXT2[last];
  for (let k = 0; k < nx.length; k++) {
    const m = nx[k];
    const cp2 = cpMv[cp * 18 + m], ud2 = udMv[ud * 18 + m], sp2 = spMv[sp * 18 + m];
    nodes++;
    if (pCS[cp2 * 24 + sp2] >= depth || pUS[ud2 * 24 + sp2] >= depth) continue;
    p2[at] = m;
    if (phase2(cp2, ud2, sp2, depth - 1, (m / 3) | 0, at + 1)) return true;
  }
  return false;
}
function leaf(cp: number) {
  for (let i = 0; i < 12; i++) ep[i] = viewEp[i];
  for (let j = 0; j < d1; j++) {
    const o = path[j] * 12;
    for (let i = 0; i < 12; i++) ep2[i] = ep[EPM[o + i]];
    ep.set(ep2);
  }
  let ud = 0;
  for (let i = 0; i < 8; i++) { let s = 0; for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) s++; ud = ud * (8 - i) + s; }
  let sp = 0;
  for (let i = 8; i < 12; i++) { let s = 0; for (let j = i + 1; j < 12; j++) if (ep[j] < ep[i]) s++; sp = sp * (12 - i) + s; }
  const last = d1 ? (path[d1 - 1] / 3) | 0 : 6;
  for (let d2 = Math.max(pCS[cp * 24 + sp], pUS[ud * 24 + sp]); d1 + d2 < bestLen; d2++) {
    if (phase2(cp, ud, sp, d2, last, 0)) {
      bestLen = d1 + d2; bestView = view; budget = cubeBudget;
      bestSol = [...path.subarray(0, d1), ...p2.subarray(0, d2)];
      return;
    }
  }
}
function phase1(tw: number, fl: number, sl: number, cp: number, depth: number, last: number, at: number) {
  if (depth === 0) {
    if (tw === 0 && fl === 0 && sl === SLICE0 && (at === 0 || !IS_P2[path[at - 1]])) leaf(cp);
    return;
  }
  const nx = NEXT1[last];
  for (let k = 0; k < nx.length; k++) {
    const m = nx[k];
    const tw2 = twMv[tw * 18 + m], fl2 = flMv[fl * 18 + m], sl2 = slMv[sl * 18 + m];
    nodes++;
    if (pTS[tw2 * N_SL + sl2] >= depth || pFS[fl2 * N_SL + sl2] >= depth || pTF[tw2 * N_FL + fl2] >= depth) continue;
    path[at] = m;
    phase1(tw2, fl2, sl2, cpMv[cp * 18 + m], depth - 1, (m / 3) | 0, at + 1);
    if (nodes > budget || d1 >= bestLen) return;
  }
}

// Views: the cube conjugated by the URF-DBL rotation S (U -> R -> F), and inverted.
const S: C = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const invert = (a: C) => { const r = id(); a.cp.forEach((v, i) => { r.cp[v] = i; r.co[v] = (3 - a.co[i]) % 3; }); a.ep.forEach((v, i) => { r.ep[v] = i; r.eo[v] = a.eo[i]; }); return r; };
const SYM = [id(), S, mul(S, S)];
const SINV = SYM.map(invert);
const moveOf = (c: C) => MV.findIndex((m) => eq(m, c));
// Move m found for the conjugate A c A^-1 is A^-1 M A for c.
const MAP = SYM.map((A, k) => MV.map((M) => moveOf(mul(mul(SINV[k], M), A))));
if (MAP.flat().includes(-1)) throw new Error('symmetry does not map moves to moves');
const INVM = MV.map((_, m) => m - (m % 3) + 2 - (m % 3));

// All six views take each phase-1 depth in turn, sharing one bound, until the node budget is spent.
function solve(c: C): number[] {
  const views = [0, 1, 2].flatMap((k) => [false, true].map((flip) => {
    const v = mul(mul(SYM[k], flip ? invert(c) : c), SINV[k]);
    return { k, flip, tw: getTwist(v), fl: getFlip(v), sl: getSlice(v), cp: getCP(v), ep: v.ep };
  }));
  nodes = 0; budget = cubeBudget; bestLen = 99; bestSol = null; bestView = 0;
  // 14 moves is at or under every par (14 to 16), so nothing shorter scores more.
  for (d1 = 0; d1 < bestLen && bestLen > 14 && (nodes <= budget || !bestSol); d1++) {
    budget = bestSol ? cubeBudget : Infinity; // always answer: no budget until the first solution
    for (view = 0; view < 6 && d1 < bestLen && nodes <= budget; view++) {
      const v = views[view];
      if (Math.max(pTS[v.tw * N_SL + v.sl], pFS[v.fl * N_SL + v.sl], pTF[v.tw * N_FL + v.fl]) > d1) continue;
      viewEp = v.ep;
      phase1(v.tw, v.fl, v.sl, v.cp, d1, 6, 0);
    }
  }
  if (!bestSol) return [];
  const { k, flip } = views[bestView];
  let mv = bestSol.map((m) => MAP[k][m]);
  if (flip) mv = mv.reverse().map((m) => INVM[m]);
  return mv;
}

const names = readdirSync(I).sort();
let pool = BUDGET * names.length;
names.forEach((name, i) => {
  cubeBudget = pool / (names.length - i);
  const c = fromFacelets(readFileSync(join(I, name, 'cube.txt'), 'utf8').trim());
  const sol = solve(c);
  pool -= Math.min(nodes, cubeBudget);
  mkdirSync(join(O, name), { recursive: true });
  writeFileSync(join(O, name, 'solution.txt'), sol.map(NAME).join(' ') + '\n');
});
