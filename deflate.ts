// deflate.ts: an optimal-parse deflate encoder (zlib wrapper) written for this entry.
// 1. binary-tree match finder records, per position, every strictly longer match it meets (len, nearest dist).
// 2. shortest-path parse over those matches, priced by an entropy cost model per block, iterated: each parse's
//    symbol statistics price the next parse.
// 3. block splitting: the symbol stream is cut into segments and adjacent segments are merged greedily while a
//    merge lowers the exact dynamic-Huffman cost; the cuts feed the next iteration's per-block prices.
// Work is bounded by fixed counts only, so the output is the same on every run.

const LBASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DBASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DEXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LSYM = new Uint16Array(259); // length -> litlen symbol index 0..28 (symbol 257+)
const LXB = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const hi = s === 28 ? 258 : s === 27 ? 257 : LBASE[s + 1] - 1;
  for (let l = LBASE[s]; l <= hi && l <= 258; l++) { LSYM[l] = s; LXB[l] = LEXT[s]; }
}
LSYM[258] = 28; LXB[258] = 0;
const DSYM = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const hi = s === 29 ? 32768 : DBASE[s + 1] - 1;
  for (let d = DBASE[s]; d <= hi; d++) DSYM[d] = s;
}
const CLORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

const WSIZE = 32768, WMASK = WSIZE - 1;
const MAXM = 16;

// ---------- Huffman ----------
/** Code lengths (limited to `limit`) for frequencies `f`. */
export function huffLengths(f: ArrayLike<number>, limit: number): Uint8Array {
  const n = f.length;
  const len = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (f[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) { len[syms[0]] = 1; return len; }
  syms.sort((a, b) => f[a] - f[b] || a - b);
  const m = syms.length;
  // two-queue Huffman; nodes 0..m-1 leaves, m.. internal
  const w = new Float64Array(2 * m), parent = new Int32Array(2 * m);
  for (let i = 0; i < m; i++) w[i] = f[syms[i]];
  let li = 0, ii = m, next = m;
  const pick = () => (li < m && (ii >= next || w[li] <= w[ii]) ? li++ : ii++);
  while (next < 2 * m - 1) {
    const a = pick(), b = pick();
    w[next] = w[a] + w[b]; parent[a] = next; parent[b] = next; next++;
  }
  const depth = new Int32Array(2 * m);
  depth[2 * m - 2] = 0;
  for (let i = 2 * m - 3; i >= 0; i--) depth[i] = depth[parent[i]] + 1;
  let maxd = 0;
  for (let i = 0; i < m; i++) if (depth[i] > maxd) maxd = depth[i];
  const bl = new Int32Array(Math.max(maxd, limit) + 2);
  for (let i = 0; i < m; i++) bl[depth[i]]++;
  for (let i = maxd; i > limit; i--) {
    while (bl[i] > 0) {
      let j = i - 2;
      while (bl[j] === 0) j--;
      bl[i] -= 2; bl[i - 1] += 1; bl[j + 1] += 2; bl[j] -= 1;
    }
  }
  // most frequent get shortest
  let k = m - 1;
  for (let l = 1; l <= limit; l++) for (let c = bl[l]; c > 0; c--) len[syms[k--]] = l;
  return len;
}

function codesOf(len: Uint8Array): Uint16Array {
  const maxl = 16;
  const bl = new Uint16Array(maxl), nextc = new Uint16Array(maxl);
  for (let i = 0; i < len.length; i++) bl[len[i]]++;
  bl[0] = 0;
  let code = 0;
  for (let b = 1; b < maxl; b++) { code = (code + bl[b - 1]) << 1; nextc[b] = code; }
  const out = new Uint16Array(len.length);
  for (let i = 0; i < len.length; i++) {
    const l = len[i];
    if (!l) continue;
    let c = nextc[l]++, r = 0;
    for (let b = 0; b < l; b++) { r = (r << 1) | (c & 1); c >>= 1; }
    out[i] = r;
  }
  return out;
}

// ---------- dynamic header ----------
type Header = { ll: Uint8Array; dl: Uint8Array; hlit: number; hdist: number; rle: number[]; cl: Uint8Array; hclen: number; bits: number };

function rleLengths(all: Uint8Array): number[] {
  const out: number[] = []; // pairs: symbol, extra value
  let i = 0;
  const n = all.length;
  while (i < n) {
    const v = all[i];
    let r = 1;
    while (i + r < n && all[i + r] === v) r++;
    if (v === 0) {
      let left = r;
      while (left >= 11) { const t = Math.min(138, left); out.push(18, t - 11); left -= t; }
      if (left >= 3) { out.push(17, left - 3); left = 0; }
      while (left-- > 0) out.push(0, 0);
    } else {
      out.push(v, 0);
      let left = r - 1;
      while (left >= 3) { const t = Math.min(6, left); out.push(16, t - 3); left -= t; }
      while (left-- > 0) out.push(v, 0);
    }
    i += r;
  }
  return out;
}

function header(llf: Float64Array | Int32Array, df: Float64Array | Int32Array): Header {
  const ll = huffLengths(llf, 15);
  let dl = huffLengths(df, 15);
  let hlit = 286;
  while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  if (hdist === 1 && dl[0] === 0) { dl = new Uint8Array(30); dl[0] = 1; }
  const all = new Uint8Array(hlit + hdist);
  all.set(ll.subarray(0, hlit), 0);
  all.set(dl.subarray(0, hdist), hlit);
  const rle = rleLengths(all);
  const cf = new Int32Array(19);
  for (let i = 0; i < rle.length; i += 2) cf[rle[i]]++;
  let used = 0;
  for (let i = 0; i < 19; i++) if (cf[i]) used++;
  if (used === 1) { for (let i = 0; i < 19; i++) if (!cf[i]) { cf[i] = 1; break; } }
  const cl = huffLengths(cf, 7);
  let hclen = 19;
  while (hclen > 4 && cl[CLORDER[hclen - 1]] === 0) hclen--;
  let bits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (let i = 0; i < rle.length; i += 2) {
    const s = rle[i];
    bits += cl[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  }
  return { ll, dl, hlit, hdist, rle, cl, hclen, bits };
}

/** Exact bits of a dynamic block with these histograms (litlen incl. 256, dist). */
function blockBits(llf: Int32Array, df: Int32Array): number {
  const h = header(llf, df);
  let bits = h.bits;
  for (let i = 0; i < 286; i++) if (llf[i]) bits += llf[i] * (h.ll[i] + (i >= 257 ? LEXT[i - 257] : 0));
  for (let i = 0; i < 30; i++) if (df[i]) bits += df[i] * (h.dl[i] + DEXT[i]);
  return bits;
}

// ---------- match finding ----------
type Matches = { start: Int32Array; len: Uint16Array; dist: Uint16Array };

const DEPTH = 256;
/**
 * Binary-tree match finder (the scheme of libdeflate's bt_matchfinder): each position is inserted at the root of
 * the tree of its 3-byte hash, the older suffixes split to its left (smaller) and right (larger) subtrees; the walk
 * yields every strictly longer match, the nearest one for each length.
 */
function findMatchesBT(d: Uint8Array, DEPTH: number, skipNice = 0): Matches {
  const n = d.length;
  const start = new Int32Array(n + 1);
  let cap = Math.max(1024, n * 2);
  let mlen = new Uint16Array(cap), mdist = new Uint16Array(cap);
  let cnt = 0;
  const head = new Int32Array(65536).fill(-1);
  const child = new Int32Array(2 * WSIZE);
  let skip = 0;
  for (let i = 0; i < n; i++) {
    start[i] = cnt;
    if (i + 2 >= n) continue;
    // quick mode: positions inside a match of skipNice bytes or more are neither searched nor inserted
    if (skip > 0) { skip--; continue; }
    const h = Math.imul((d[i] << 16) | (d[i + 1] << 8) | d[i + 2], 0x9e3779b1) >>> 16;
    let node = head[h];
    head[h] = i;
    const slot = 2 * (i & WMASK);
    let ltSlot = slot, gtSlot = slot + 1; // indexes into child to fill
    const cutoff = i - WSIZE + 1; // a node at distance 32768 shares this position's child slot
    if (node < 0 || node < cutoff) { child[ltSlot] = -1; child[gtSlot] = -1; continue; }
    const maxl = Math.min(258, n - i);
    let bestLt = 0, bestGt = 0, len = 0, best = 2, depth = DEPTH;
    for (;;) {
      if (d[node + len] === d[i + len]) {
        len++;
        while (len < maxl && d[node + len] === d[i + len]) len++;
        if (len > best) {
          best = len;
          if (cnt + 1 >= cap) {
            cap *= 2;
            const a = new Uint16Array(cap); a.set(mlen); mlen = a;
            const b = new Uint16Array(cap); b.set(mdist); mdist = b;
          }
          if (cnt - start[i] >= MAXM) cnt--;
          mlen[cnt] = len; mdist[cnt] = i - node; cnt++;
          if (len >= maxl) {
            child[ltSlot] = child[2 * (node & WMASK)];
            child[gtSlot] = child[2 * (node & WMASK) + 1];
            if (skipNice > 0 && len >= skipNice) skip = len - 1;
            break;
          }
        }
      }
      const ns = 2 * (node & WMASK);
      if (d[node + len] < d[i + len]) {
        child[ltSlot] = node;
        ltSlot = ns + 1;
        node = child[ltSlot];
        bestLt = len;
        if (bestGt < len) len = bestGt;
      } else {
        child[gtSlot] = node;
        gtSlot = ns;
        node = child[gtSlot];
        bestGt = len;
        if (bestLt < len) len = bestLt;
      }
      if (node < 0 || node < cutoff || --depth === 0) { child[ltSlot] = -1; child[gtSlot] = -1; break; }
    }
  }
  start[n] = cnt;
  return { start, len: mlen, dist: mdist };
}

// ---------- parsing ----------
type Costs = { ll: Float64Array; dc: Float64Array; lenc: Float64Array };

function costsFrom(llf: Int32Array, df: Int32Array): Costs {
  const ll = new Float64Array(286), dc = new Float64Array(30), lenc = new Float64Array(259);
  let tl = 0, td = 0;
  for (let i = 0; i < 286; i++) tl += llf[i];
  for (let i = 0; i < 30; i++) td += df[i];
  const lt = Math.log2(Math.max(tl, 1)), ldt = Math.log2(Math.max(td, 1));
  for (let i = 0; i < 286; i++) ll[i] = llf[i] ? lt - Math.log2(llf[i]) : lt + 1;
  for (let i = 0; i < 30; i++) dc[i] = (df[i] ? ldt - Math.log2(df[i]) : ldt + 1) + DEXT[i];
  for (let l = 3; l <= 258; l++) lenc[l] = ll[257 + LSYM[l]] + LXB[l];
  return { ll, dc, lenc };
}

function initialCosts(): Costs {
  const ll = new Float64Array(286), dc = new Float64Array(30), lenc = new Float64Array(259);
  for (let i = 0; i < 286; i++) ll[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  for (let i = 0; i < 30; i++) dc[i] = 5 + DEXT[i];
  for (let l = 3; l <= 258; l++) lenc[l] = ll[257 + LSYM[l]] + LXB[l];
  return { ll, dc, lenc };
}

const DENSE = 32;
const BUCKET_END = new Uint8Array(259);
for (let l = 3; l < 258; l++) if (LSYM[l + 1] !== LSYM[l]) BUCKET_END[l] = 1;
BUCKET_END[258] = 1;
const NEXT_END = new Uint16Array(260);
NEXT_END[259] = 258;
for (let l = 258; l >= 0; l--) NEXT_END[l] = BUCKET_END[l] ? l : NEXT_END[l + 1];

type Parse = { len: Uint16Array; val: Uint16Array; count: number }; // len 1 = literal (val byte), else match (val dist)

function parse(d: Uint8Array, M: Matches, bounds: number[], costs: Costs[], cost: Float64Array, cl: Uint16Array, cd: Uint16Array): Parse {
  const n = d.length;
  cost.fill(Infinity);
  cost[0] = 0;
  const { start, len, dist } = M;
  let b = 0, bend = bounds[1];
  let C = costs[0];
  for (let i = 0; i < n; i++) {
    while (i >= bend) { b++; bend = bounds[b + 1]; C = costs[b]; }
    const c = cost[i];
    const lc = c + C.ll[d[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; cl[i + 1] = 1; }
    const e = start[i + 1];
    let lp = 2;
    const lenc = C.lenc, dc = C.dc;
    for (let k = start[i]; k < e; k++) {
      const L = len[k], D = dist[k];
      const base = c + dc[DSYM[D]];
      const dense = L < DENSE ? L : DENSE;
      let l = lp + 1;
      for (; l <= dense; l++) {
        const v = base + lenc[l];
        if (v < cost[i + l]) { cost[i + l] = v; cl[i + l] = l; cd[i + l] = D; }
      }
      // past DENSE: only each length bucket's last length and L itself
      if (l <= L) l = NEXT_END[l] < L ? NEXT_END[l] : L;
      while (l <= L) {
        const v = base + lenc[l];
        if (v < cost[i + l]) { cost[i + l] = v; cl[i + l] = l; cd[i + l] = D; }
        if (l === L) break;
        l = NEXT_END[l + 1] < L ? NEXT_END[l + 1] : L;
      }
      lp = L;
    }
  }
  // trace back
  let count = 0;
  for (let p = n; p > 0; p -= cl[p]) count++;
  const plen = new Uint16Array(count), pval = new Uint16Array(count);
  let k = count;
  for (let p = n; p > 0; ) {
    const l = cl[p];
    k--;
    plen[k] = l;
    pval[k] = l === 1 ? d[p - 1] : cd[p];
    p -= l;
  }
  return { len: plen, val: pval, count };
}

// ---------- splitting ----------
function histOf(P: Parse, a: number, b: number): [Int32Array, Int32Array] {
  const ll = new Int32Array(286), df = new Int32Array(30);
  for (let k = a; k < b; k++) {
    const l = P.len[k];
    if (l === 1) ll[P.val[k]]++;
    else { ll[257 + LSYM[l]]++; df[DSYM[P.val[k]]]++; }
  }
  ll[256]++;
  return [ll, df];
}

function addH(a: [Int32Array, Int32Array], b: [Int32Array, Int32Array]): [Int32Array, Int32Array] {
  const ll = new Int32Array(286), df = new Int32Array(30);
  for (let i = 0; i < 286; i++) ll[i] = a[0][i] + b[0][i];
  ll[256]--;
  for (let i = 0; i < 30; i++) df[i] = a[1][i] + b[1][i];
  return [ll, df];
}

/** Symbol-index cuts [0, ..., count] and total bits. */
function split(P: Parse, segs: number): { cuts: number[]; bits: number } {
  const S = P.count;
  const k = Math.max(1, Math.min(segs, Math.floor(S / 64)));
  let cuts: number[] = [];
  for (let i = 0; i <= k; i++) cuts.push(Math.floor((S * i) / k));
  let hs = [] as [Int32Array, Int32Array][];
  let bits = [] as number[];
  for (let i = 0; i < k; i++) { hs.push(histOf(P, cuts[i], cuts[i + 1])); bits.push(blockBits(hs[i][0], hs[i][1])); }
  let gain: number[] = [], mh: [Int32Array, Int32Array][] = [];
  const pairGain = (i: number) => { const h = addH(hs[i], hs[i + 1]); mh[i] = h; gain[i] = bits[i] + bits[i + 1] - blockBits(h[0], h[1]); };
  for (let i = 0; i + 1 < hs.length; i++) pairGain(i);
  for (;;) {
    let bi = -1, bg = 0;
    for (let i = 0; i + 1 < hs.length; i++) if (gain[i] > bg) { bg = gain[i]; bi = i; }
    if (bi < 0) break;
    hs[bi] = mh[bi];
    bits[bi] = bits[bi] + bits[bi + 1] - gain[bi];
    hs.splice(bi + 1, 1); bits.splice(bi + 1, 1); cuts.splice(bi + 1, 1);
    gain.splice(bi, 1); mh.splice(bi, 1);
    if (bi > 0) pairGain(bi - 1);
    if (bi + 1 < hs.length) pairGain(bi);
    else { gain.length = Math.max(0, hs.length - 1); mh.length = gain.length; }
  }
  let total = 0;
  for (const b of bits) total += b;
  return { cuts, bits: total };
}

// ---------- writing ----------
class Bits {
  buf: Uint8Array; pos = 0; acc = 0; n = 0;
  constructor(cap: number) { this.buf = new Uint8Array(cap); }
  put(v: number, b: number) {
    this.acc |= v << this.n;
    this.n += b;
    while (this.n >= 8) {
      if (this.pos >= this.buf.length) { const x = new Uint8Array(this.buf.length * 2); x.set(this.buf); this.buf = x; }
      this.buf[this.pos++] = this.acc & 255;
      this.acc >>>= 8;
      this.n -= 8;
    }
  }
  done(): Uint8Array { if (this.n > 0) this.put(0, 8 - this.n); return this.buf.subarray(0, this.pos); }
}

function adler(d: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < d.length; ) {
    const e = Math.min(d.length, i + 5552);
    for (; i < e; i++) { a += d[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function write(d: Uint8Array, P: Parse, cuts: number[]): Uint8Array {
  const W = new Bits(Math.max(1024, d.length >> 3));
  W.put(0x78, 8); W.put(0xda, 8);
  for (let bi = 0; bi + 1 < cuts.length; bi++) {
    const a = cuts[bi], b = cuts[bi + 1];
    const [llf, df] = histOf(P, a, b);
    const h = header(llf, df);
    const llc = codesOf(h.ll), dcd = codesOf(h.dl), clc = codesOf(h.cl);
    W.put(bi + 2 === cuts.length ? 1 : 0, 1);
    W.put(2, 2);
    W.put(h.hlit - 257, 5); W.put(h.hdist - 1, 5); W.put(h.hclen - 4, 4);
    for (let i = 0; i < h.hclen; i++) W.put(h.cl[CLORDER[i]], 3);
    for (let i = 0; i < h.rle.length; i += 2) {
      const s = h.rle[i];
      W.put(clc[s], h.cl[s]);
      if (s === 16) W.put(h.rle[i + 1], 2); else if (s === 17) W.put(h.rle[i + 1], 3); else if (s === 18) W.put(h.rle[i + 1], 7);
    }
    for (let k = a; k < b; k++) {
      const l = P.len[k], v = P.val[k];
      if (l === 1) W.put(llc[v], h.ll[v]);
      else {
        const s = LSYM[l];
        W.put(llc[257 + s], h.ll[257 + s]);
        if (LEXT[s]) W.put(l - LBASE[s], LEXT[s]);
        const ds = DSYM[v];
        W.put(dcd[ds], h.dl[ds]);
        if (DEXT[ds]) W.put(v - DBASE[ds], DEXT[ds]);
      }
    }
    W.put(llc[256], h.ll[256]);
  }
  const body = W.done();
  const out = new Uint8Array(body.length + 4);
  out.set(body);
  const ad = adler(d);
  out[body.length] = ad >>> 24; out[body.length + 1] = (ad >>> 16) & 255; out[body.length + 2] = (ad >>> 8) & 255; out[body.length + 3] = ad & 255;
  return out;
}

// ---------- driver ----------
export function optimalDeflate(d: Uint8Array, iter: number, depth = DEPTH, skipNice = 0, segs = 96): Uint8Array {
  const n = d.length;
  const M = findMatchesBT(d, depth, skipNice);
  const cost = new Float64Array(n + 1), cl = new Uint16Array(n + 1), cd = new Uint16Array(n + 1);
  let bounds = [0, n];
  let costs: Costs[] = [initialCosts()];
  let best: { P: Parse; cuts: number[]; bits: number } | null = null;
  for (let it = 0; it < iter; it++) {
    const P = parse(d, M, bounds, costs, cost, cl, cd);
    const sp = split(P, segs);
    if (!best || sp.bits < best.bits) best = { P, cuts: sp.cuts, bits: sp.bits };
    // next prices: per block of this split; bounds in input positions
    const pos = new Int32Array(P.count + 1);
    for (let k = 0; k < P.count; k++) pos[k + 1] = pos[k] + P.len[k];
    bounds = sp.cuts.map((c) => pos[c]);
    bounds[bounds.length - 1] = n;
    costs = [];
    for (let i = 0; i + 1 < sp.cuts.length; i++) {
      const [llf, df] = histOf(P, sp.cuts[i], sp.cuts[i + 1]);
      costs.push(costsFrom(llf, df));
    }
  }
  return write(d, best!.P, best!.cuts);
}
