import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let G = 0;
const u = () => --G >= 0;
const C = (x) => Math.max(-6, Math.min(6, x));
const MAXL = 70, MAXK = 40;
const _A = new Float64Array(MAXK * MAXL), _B = new Float64Array(MAXK * MAXL);
const _E = new Float64Array(MAXL + 2), _P = new Float64Array(MAXL + 2);
const _a = new Float64Array(MAXL), _b = new Float64Array(MAXL);
const _c = new Float64Array(MAXL + 1), _d = new Float64Array(MAXL + 1);
const _e = new Float64Array(MAXL + 1);
const _f = new Float64Array(MAXL);
function fb(cells, q) {
  const L = cells.length, k = q.length;
  const one = new Uint16Array(L + 1), zero = new Uint16Array(L + 1);
  for (let i = 0; i < L; i++) { one[i + 1] = one[i] + (cells[i] === 1 ? 1 : 0); zero[i + 1] = zero[i] + (cells[i] === 0 ? 1 : 0); }
  const noZero = (a, b) => zero[b + 1] - zero[a] === 0;
  const noOne = (a, b) => a > b || one[b + 1] - one[a] === 0;
  const lastOne = new Int16Array(L + 1);
  { let last = -1; for (let s = 0; s <= L; s++) { lastOne[s] = last; if (s < L && cells[s] === 1) last = s; } }
  const firstOne = new Int16Array(L + 1);
  { let f = L; for (let e = L; e >= 0; e--) { firstOne[e] = f; if (e > 0 && cells[e - 1] === 1) f = e - 1; } }
  const F = new Uint8Array(k * L), B = new Uint8Array(k * L);
  for (let b = 0; b < k; b++) {
    const len = q[b], bo = b * L;
    if (b === 0) { for (let s = 0; s + len <= L; s++) if (noZero(s, s + len - 1) && noOne(0, s - 1)) F[bo + s] = 1; }
    else {
      const plen = q[b - 1], po = (b - 1) * L, ec = _E;
      ec.fill(0, 0, L + 1);
      for (let s2 = 0; s2 < L; s2++) if (F[po + s2]) ec[s2 + plen] += 1;
      for (let e = 0; e < L; e++) ec[e + 1] += ec[e];
      for (let s = 0; s + len <= L; s++) {
        if (!noZero(s, s + len - 1)) continue;
        const lo = lastOne[s] < 0 ? 0 : lastOne[s], hi = s - 2;
        if (hi >= lo && ec[hi + 1] - ec[lo] > 0) F[bo + s] = 1;
      }
    }
  }
  for (let b = k - 1; b >= 0; b--) {
    const len = q[b], bo = b * L;
    if (b === k - 1) { for (let s = 0; s + len <= L; s++) if (noZero(s, s + len - 1) && noOne(s + len, L - 1)) B[bo + s] = 1; }
    else {
      const nlen = q[b + 1], no = (b + 1) * L, pr = _P;
      pr[0] = 0;
      for (let s2 = 0; s2 < L; s2++) pr[s2 + 1] = pr[s2] + B[no + s2];
      for (let s = 0; s + len <= L; s++) {
        if (!noZero(s, s + len - 1)) continue;
        const end = s + len - 1, fo = firstOne[end + 1], lo = end + 2;
        let hi = fo;
        if (hi > L - nlen) hi = L - nlen;
        if (hi >= lo && pr[hi + 1] - pr[lo] > 0) B[bo + s] = 1;
      }
    }
  }
  return { F, B, one, zero, lastOne, firstOne };
}
function lw(cells, q, m, F0) {
  const L = cells.length, k = q.length;
  if (!u()) return 'budget';
  if (k === 0) {
    for (let i = 0; i < L; i++) if (cells[i] === 1) return null;
    const g = new Float64Array(L);
    let t = 1;
    for (let i = 0; i < L; i++) if (cells[i] === -1) t *= 1 - 1 / (1 + Math.exp(-C(m[i])));
    return { g, t, v: new Float64Array(L), F: new Uint8Array(0), B: new Uint8Array(0), one: null };
  }
  const { F, B, one, lastOne, firstOne } = F0 || fb(cells, q);
  const noOne = (a, b) => a > b || one[b + 1] - one[a] === 0;
  const w0 = _a, w1 = _b, p0 = _c, p1 = _d;
  p0[0] = 1; p1[0] = 1;
  for (let i = 0; i < L; i++) {
    const p = 1 / (1 + Math.exp(-C(m[i])));
    w1[i] = p; w0[i] = 1 - p; p0[i + 1] = p0[i] * w0[i]; p1[i + 1] = p1[i] * w1[i];
  }
  const bw = (s, len) => p1[s + len] / p1[s];
  const CF = _A, CB = _B;
  CF.fill(0, 0, k * L); CB.fill(0, 0, k * L);
  for (let b = 0; b < k; b++) {
    const len = q[b], bo = b * L;
    if (b === 0) { for (let s = 0; s + len <= L; s++) if (F[bo + s]) CF[bo + s] = bw(s, len) * p0[s]; }
    else {
      const plen = q[b - 1], po = (b - 1) * L, ev = _E;
      ev.fill(0, 0, L + 1);
      for (let s2 = 0; s2 < L; s2++) if (F[po + s2]) { const e = s2 + plen - 1; ev[e + 1] += CF[po + s2] / p0[e + 1]; }
      for (let e = 0; e < L; e++) ev[e + 1] += ev[e];
      for (let s = 0; s + len <= L; s++) {
        if (!F[bo + s]) continue;
        const lo = lastOne[s] < 0 ? 0 : lastOne[s], hi = s - 2;
        if (hi < lo) continue;
        const sm = ev[hi + 1] - ev[lo];
        if (sm > 0) CF[bo + s] = bw(s, len) * p0[s] * sm;
      }
    }
  }
  for (let b = k - 1; b >= 0; b--) {
    const len = q[b], bo = b * L;
    if (b === k - 1) { for (let s = 0; s + len <= L; s++) if (B[bo + s]) CB[bo + s] = bw(s, len) * p0[L] / p0[s + len]; }
    else {
      const nlen = q[b + 1], no = (b + 1) * L, pr = _P;
      pr[0] = 0;
      for (let s2 = 0; s2 < L; s2++) pr[s2 + 1] = pr[s2] + CB[no + s2] * p0[s2];
      for (let s = 0; s + len <= L; s++) {
        if (!B[bo + s]) continue;
        const end = s + len - 1, fo = firstOne[end + 1], lo = end + 2;
        let hi = fo;
        if (hi > L - nlen) hi = L - nlen;
        if (hi < lo) continue;
        const sm = pr[hi + 1] - pr[lo];
        if (sm > 0) CB[bo + s] = bw(s, len) / p0[end + 1] * sm;
      }
    }
  }
  let t = 0;
  { const bo = (k - 1) * L;
    for (let s = 0; s < L; s++) {
      if (!F[bo + s]) continue;
      const end = s + q[k - 1] - 1;
      if (noOne(end + 1, L - 1)) t += CF[bo + s] * p0[L] / p0[end + 1];
    } }
  if (t === 0) return null;
  const v = new Float64Array(L), cd = _e;
  cd.fill(0, 0, L + 1);
  for (let b = 0; b < k; b++) {
    const len = q[b], bo = b * L;
    for (let s = 0; s + len <= L; s++) {
      if (!F[bo + s] || !B[bo + s]) continue;
      const ways = CF[bo + s] * CB[bo + s] / bw(s, len);
      cd[s] += ways; cd[s + len] -= ways;
    }
  }
  { let run = 0; for (let i = 0; i < L; i++) { run += cd[i]; v[i] = run; } }
  const g = new Float64Array(L);
  for (let i = 0; i < L; i++) {
    if (cells[i] !== -1) { g[i] = cells[i]; continue; }
    let p = v[i] / t;
    if (!(p >= 0)) p = 0;
    if (!(p <= 1)) p = 1;
    g[i] = Math.max(1e-6, Math.min(1 - 1e-6, p));
  }
  return { g, t, v, F, B, one };
}
function ls(cells, q, nf) {
  const L = cells.length, k = q.length;
  if (k === 0) {
    for (let i = 0; i < L; i++) if (cells[i] === 1) return null;
    const f = new Int8Array(L);
    for (let i = 0; i < L; i++) f[i] = cells[i] === -1 ? 0 : -1;
    return { f };
  }
  const r = lw(cells, q, new Float64Array(L));
  if (r === 'budget' || r === null) return r;
  const { F, B, one } = r;
  if (!nf) return { f: null };
  const d = new Int32Array(L + 1);
  for (let b = 0; b < k; b++) {
    const len = q[b], bo = b * L;
    for (let s = 0; s + len <= L; s++) { if (!F[bo + s] || !B[bo + s]) continue; d[s]++; d[s + len]--; }
  }
  const pf = [], sf = [];
  { const p0 = new Uint8Array(L + 1);
    for (let p = 0; p < L; p++) p0[p + 1] = one[p + 1] === 0 ? 1 : 0;
    pf.push(p0);
    for (let b = 1; b <= k; b++) {
      const arr = new Uint8Array(L + 1), len = q[b - 1];
      for (let p = 0; p < L; p++) {
        let v = 0;
        if (cells[p] !== 1 && arr[p]) v = 1;
        else { const s = p - len + 1; if (s >= 0 && F[(b - 1) * L + s]) v = 1; }
        arr[p + 1] = v;
      }
      pf.push(arr);
    } }
  { const sK = new Uint8Array(L + 1);
    for (let p = L - 1; p >= 0; p--) sK[p] = one[L] - one[p] === 0 ? 1 : 0;
    sf[k] = sK;
    for (let b = k - 1; b >= 0; b--) {
      const arr = new Uint8Array(L + 1);
      for (let p = L - 1; p >= 0; p--) {
        let v = 0;
        if (cells[p] !== 1 && arr[p + 1]) v = 1;
        else if (B[b * L + p]) v = 1;
        arr[p] = v;
      }
      sf[b] = arr;
    } }
  const f = new Int8Array(L).fill(-1);
  let run = 0;
  for (let i = 0; i < L; i++) {
    d[i] += run; run = d[i];
    if (cells[i] !== -1) continue;
    if (!(run > 0)) { f[i] = 0; continue; }
    let av = false;
    for (let b = 0; b <= k; b++) {
      const pre = i === 0 ? (b === 0 ? 1 : 0) : pf[b][i];
      const suf = i + 1 >= L ? (b === k ? 1 : 0) : sf[b][i + 1];
      if (pre && suf) { av = true; break; }
    }
    if (!av) f[i] = 1;
  }
  return { f };
}
function pp(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}
function lc(g, W, H, isRow, idx) {
  const L = isRow ? W : H, out = new Int8Array(L);
  for (let i = 0; i < L; i++) out[i] = g[isRow ? idx * W + i : i * W + idx];
  return out;
}
function pg(g, P, ir, ic) {
  const { W, H, rows, cols } = P;
  const qR = [], qC = [];
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  if (ir) { for (const i of ir) { qR.push(i); inR[i] = 1; } }
  else for (let i = 0; i < H; i++) { qR.push(i); inR[i] = 1; }
  if (ic) { for (const i of ic) { qC.push(i); inC[i] = 1; } }
  else for (let i = 0; i < W; i++) { qC.push(i); inC[i] = 1; }
  let hr = 0, hc = 0;
  while (hr < qR.length || hc < qC.length) {
    while (hr < qR.length) {
      const r = qR[hr++]; inR[r] = 0;
      const ce = lc(g, W, H, true, r);
      if (!ce.includes(-1)) {
        let run = 0, bi = 0, ok = true;
        for (let i = 0; i <= W; i++) {
          const v = i < W ? ce[i] : 0;
          if (v === 1) run++;
          else if (run > 0) { if (bi >= rows[r].length || rows[r][bi++] !== run) { ok = false; break; } run = 0; }
        }
        if (ok && bi !== rows[r].length) ok = false;
        if (!ok) return false;
        continue;
      }
      const res = ls(ce, rows[r], true);
      if (res === 'budget') return 'budget';
      if (res === null) return false;
      for (let i = 0; i < W; i++) if (res.f[i] !== -1 && g[r * W + i] === -1) { g[r * W + i] = res.f[i]; if (!inC[i]) { qC.push(i); inC[i] = 1; } }
    }
    while (hc < qC.length) {
      const c = qC[hc++]; inC[c] = 0;
      const ce = lc(g, W, H, false, c);
      if (!ce.includes(-1)) {
        let run = 0, bi = 0, ok = true;
        for (let i = 0; i <= H; i++) {
          const v = i < H ? ce[i] : 0;
          if (v === 1) run++;
          else if (run > 0) { if (bi >= cols[c].length || cols[c][bi++] !== run) { ok = false; break; } run = 0; }
        }
        if (ok && bi !== cols[c].length) ok = false;
        if (!ok) return false;
        continue;
      }
      const res = ls(ce, cols[c], true);
      if (res === 'budget') return 'budget';
      if (res === null) return false;
      for (let i = 0; i < H; i++) if (res.f[i] !== -1 && g[i * W + c] === -1) { g[i * W + c] = res.f[i]; if (!inR[i]) { qR.push(i); inR[i] = 1; } }
    }
  }
  return true;
}
function sd(g) { return !g.includes(-1); }
function pe(g, P, e) {
  const { W, H } = P;
  const cd = [];
  for (let i = 0; i < W * H; i++) if (g[i] === -1) cd.push([Math.abs(e[i]), i, e[i]]);
  cd.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
  let n = 0;
  for (const [, idx, b] of cd.slice(0, 150)) {
    if (g[idx] !== -1) continue;
    const r = Math.floor(idx / W), c = idx % W, likely = b >= 0 ? 1 : 0;
    for (const y of [likely, 1 - likely]) {
      const h = Int8Array.from(g);
      h[idx] = y;
      const res = pg(h, P, [r], [c]);
      if (res === 'budget') return 'budget';
      if (res === false) {
        g[idx] = 1 - y;
        const res2 = pg(g, P, [r], [c]);
        if (res2 === 'budget') return 'budget';
        if (res2 === false) return false;
        n++;
        break;
      }
    }
  }
  return n;
}
function bp(g, P) {
  const { W, H } = P, N = W * H;
  const R = new Float64Array(N), S = new Float64Array(N);
  const lg = (p) => Math.log(p / (1 - p));
  const cr = new Array(H), fr = new Array(H), cc = new Array(W), fc = new Array(W);
  for (let r = 0; r < H; r++) {
    const ce = lc(g, W, H, true, r);
    if (!ce.includes(-1)) continue;
    cr[r] = ce; fr[r] = fb(ce, P.rows[r]);
  }
  for (let c = 0; c < W; c++) {
    const ce = lc(g, W, H, false, c);
    if (!ce.includes(-1)) continue;
    cc[c] = ce; fc[c] = fb(ce, P.cols[c]);
  }
  for (let it = 0; it < 8; it++) {
    let mc = 0;
    for (let r = 0; r < H; r++) {
      if (!cr[r]) continue;
      const ce = cr[r], im = _f;
      for (let i = 0; i < W; i++) im[i] = S[r * W + i];
      const res = lw(ce, P.rows[r], im, fr[r]);
      if (res === 'budget') return 'budget';
      if (res === null) return null;
      for (let i = 0; i < W; i++) {
        if (ce[i] !== -1) continue;
        const idx = r * W + i, nm = C(lg(res.g[i]) - S[idx]), d = Math.abs(nm - R[idx]);
        if (d > mc) mc = d;
        R[idx] = 0.4 * R[idx] + 0.6 * nm;
      }
    }
    for (let c = 0; c < W; c++) {
      if (!cc[c]) continue;
      const ce = cc[c], im = _f;
      for (let i = 0; i < H; i++) im[i] = R[i * W + c];
      const res = lw(ce, P.cols[c], im, fc[c]);
      if (res === 'budget') return 'budget';
      if (res === null) return null;
      for (let i = 0; i < H; i++) {
        if (ce[i] !== -1) continue;
        const idx = i * W + c, nm = C(lg(res.g[i]) - R[idx]), d = Math.abs(nm - S[idx]);
        if (d > mc) mc = d;
        S[idx] = 0.4 * S[idx] + 0.6 * nm;
      }
    }
    if (mc < 0.05) break;
  }
  const e = new Float64Array(N);
  for (let i = 0; i < N; i++) e[i] = R[i] + S[i];
  return e;
}
function dfs(g, P, depth) {
  const res = pg(g, P);
  if (res !== true) return res === false ? null : 'budget';
  if (sd(g)) return g;
  const e = bp(g, P);
  if (e === 'budget') return 'budget';
  if (e === null) return null;
  const { W, H } = P;
  let un = 0;
  for (let i = 0; i < W * H; i++) if (g[i] === -1) un++;
  if (un <= 300) {
    const pr = pe(g, P, e);
    if (pr === 'budget') return 'budget';
    if (pr === false) return null;
    if (pr > 0) return dfs(g, P, depth);
  }
  const cd = [];
  for (let i = 0; i < W * H; i++) if (g[i] === -1) cd.push([Math.abs(e[i]), i, e[i]]);
  cd.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
  if (cd.length === 0) return g;
  const tk = cd.filter((c) => c[0] >= 2.0).slice(0, 48);
  if (tk.length >= 2) {
    const h = Int8Array.from(g);
    for (const [, idx, b] of tk) h[idx] = b >= 0 ? 1 : 0;
    const out = dfs(h, P, depth + 1);
    if (out && out !== 'budget') return out;
    if (out === 'budget') return 'budget';
  }
  const [, i0, b0] = cd[0];
  for (const y of [b0 >= 0 ? 1 : 0, b0 >= 0 ? 0 : 1]) {
    const h = Int8Array.from(g);
    h[i0] = y;
    const out = dfs(h, P, depth + 1);
    if (out && out !== 'budget') return out;
    if (out === 'budget') return 'budget';
  }
  return null;
}
function sv(P) {
  const { W, H } = P;
  G = 60000 + 10 * W * H;
  const g = new Int8Array(W * H).fill(-1);
  const out = dfs(g, P, 0);
  if (out && out !== 'budget') return out;
  for (let i = 0; i < g.length; i++) if (g[i] === -1) g[i] = 0;
  return g;
}
for (const id of readdirSync(IN).sort()) {
  const p = pp(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const g = sv(p);
  const rows = [];
  for (let r = 0; r < p.H; r++) {
    let s = '';
    for (let c = 0; c < p.W; c++) s += g[r * p.W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
}
