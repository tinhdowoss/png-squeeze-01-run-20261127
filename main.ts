// png-squeeze: rewrites each stored screenshot as the smallest lossless PNG it can find.
// Pipeline per image: decode -> pick colour forms (palette / grey / RGB / RGBA / keyed) -> filter strategies ->
// screen by zlib -> the leader re-compressed by an optimal-parse deflate (deflate.ts) -> keep the smaller stream.
// Deterministic: work is bounded by fixed iteration counts, never by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { optimalDeflate } from './deflate.ts';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
/** Parse iterations of the final optimal deflate. */
const ITER = 10;
/** zlib level the brute-force row filter weighs each row's five trials at. */
const BL = 4;

// ---------- CRC / PNG writing ----------
const CRC = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC[n] = c;
}
function crc32(b: Uint8Array): number {
  let c = -1;
  for (let i = 0; i < b.length; i++) c = CRC[(c ^ b[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}
function png(w: number, h: number, ct: number, plte: Uint8Array | null, trns: Uint8Array | null, idat: Uint8Array): Uint8Array {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, w);
  dv.setUint32(4, h);
  ihdr[8] = 8;
  ihdr[9] = ct;
  const parts = [Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10), chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat), chunk('IEND', new Uint8Array(0)));
  return Buffer.concat(parts);
}

// ---------- decoding the input ----------
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decode(buf: Uint8Array): { w: number; h: number; rgba: Uint8Array } {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  let at = 8, w = 0, h = 0, ct = 6;
  const idat: Uint8Array[] = [];
  let plte: Uint8Array | null = null, trns: Uint8Array | null = null;
  while (at < buf.length) {
    const len = dv.getUint32(at);
    const type = String.fromCharCode(buf[at + 4], buf[at + 5], buf[at + 6], buf[at + 7]);
    const data = buf.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') { w = dv.getUint32(at + 8); h = dv.getUint32(at + 12); ct = data[9]; }
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    at += 12 + len;
  }
  const raw = inflateSync(Buffer.concat(idat));
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct]!;
  const stride = w * ch;
  const s = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const f = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride;
    for (let i = 0; i < stride; i++) {
      const a = i >= ch ? s[o + i - ch] : 0;
      const b = y > 0 ? s[o - stride + i] : 0;
      const c = y > 0 && i >= ch ? s[o - stride + i - ch] : 0;
      const x = raw[src + i];
      s[o + i] = f === 0 ? x : f === 1 ? x + a : f === 2 ? x + b : f === 3 ? x + ((a + b) >> 1) : x + paeth(a, b, c);
    }
  }
  if (ct === 6) return { w, h, rgba: s };
  const rgba = new Uint8Array(w * h * 4);
  for (let i = 0; i < w * h; i++) {
    let r, g, b, a = 255;
    if (ct === 0) { r = g = b = s[i]; if (trns && s[i] === ((trns[0] << 8) | trns[1])) a = 0; }
    else if (ct === 4) { r = g = b = s[2 * i]; a = s[2 * i + 1]; }
    else if (ct === 2) { r = s[3 * i]; g = s[3 * i + 1]; b = s[3 * i + 2]; if (trns && r === trns[1] && g === trns[3] && b === trns[5]) a = 0; }
    else { const k = s[i]; r = plte![3 * k]; g = plte![3 * k + 1]; b = plte![3 * k + 2]; if (trns && k < trns.length) a = trns[k]; }
    rgba.set([r, g, b, a], 4 * i);
  }
  return { w, h, rgba };
}

// ---------- colour forms ----------
type Form = { ct: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; name: string };

function forms(rgba: Uint8Array): Form[] {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const out: Form[] = [];
  if (!many) {
    const cols = [...counts.entries()].map(([word, count]) => {
      const b = new Uint8Array(Uint32Array.of(word).buffer);
      return { word, count, r: b[0], g: b[1], b: b[2], a: b[3] };
    });
    const lum = (c: any) => 299 * c.r + 587 * c.g + 114 * c.b;
    const orders: [string, (x: any, y: any) => number][] = [
      ['count', (x, y) => y.count - x.count || x.word - y.word],
      ['lum', (x, y) => lum(x) - lum(y) || x.word - y.word],
    ];
    for (const [name, cmp] of orders) {
      const ents = [...cols].sort((x, y) => {
        const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
        if (ta !== tb) return ta - tb;
        return cmp(x, y);
      });
      out.push(paletteForm(u32, ents, 'pal-' + name));
    }
    // adjacency-based ordering: greedy chain of colours that sit next to each other most often
    out.push(paletteForm(u32, adjacencyOrder(u32, cols), 'pal-adj'));
  }
  if (!many && !grey) return out;
  // key: one fully transparent value not used by an opaque pixel
  let key = -1, keyOk = !opaque;
  if (!opaque) {
    for (let d = 0; d < rgba.length && keyOk; d += 4) {
      const a = rgba[d + 3];
      if (a === 255) continue;
      if (a !== 0) { keyOk = false; break; }
      const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
      if (key === -1) key = v; else if (key !== v) keyOk = false;
    }
    if (keyOk) for (let d = 0; d < rgba.length; d += 4) {
      if (rgba[d + 3] !== 255) continue;
      const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
      if (v === key) { keyOk = false; break; }
    }
  }
  let ct: number, trns: Uint8Array | null = null;
  if (grey) { ct = opaque || keyOk ? 0 : 4; if (keyOk) trns = Uint8Array.of(0, key); }
  else { ct = opaque || keyOk ? 2 : 6; if (keyOk) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255); }
  const ch = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct]!;
  let s: Uint8Array;
  if (ct === 6) s = rgba;
  else {
    s = new Uint8Array(n * ch);
    for (let i = 0, d = 0, o = 0; i < n; i++, d += 4, o += ch) {
      if (ct === 0) s[o] = rgba[d];
      else if (ct === 4) { s[o] = rgba[d]; s[o + 1] = rgba[d + 3]; }
      else { s[o] = rgba[d]; s[o + 1] = rgba[d + 1]; s[o + 2] = rgba[d + 2]; }
    }
  }
  out.push({ ct, bpp: ch, samples: s, plte: null, trns, name: 'ct' + ct });
  return out;
}

function adjacencyOrder(u32: Uint32Array, cols: any[]): any[] {
  const idx = new Map<number, number>();
  cols.forEach((c, i) => idx.set(c.word, i));
  const m = cols.length;
  const adj = new Float64Array(m * m);
  let prev = idx.get(u32[0])!;
  for (let i = 1; i < u32.length; i++) {
    const k = idx.get(u32[i])!;
    if (k !== prev) { adj[prev * m + k]++; adj[k * m + prev]++; }
    prev = k;
  }
  const used = new Uint8Array(m);
  const order: number[] = [];
  // transparent ones first (tRNS stays short), most frequent first among them
  const trans = cols.map((c, i) => i).filter((i) => cols[i].a !== 255).sort((x, y) => cols[y].count - cols[x].count || x - y);
  for (const t of trans) { order.push(t); used[t] = 1; }
  let cur = order.length ? order[order.length - 1] : cols.map((c, i) => i).sort((x, y) => cols[y].count - cols[x].count || x - y)[0];
  if (!used[cur]) { order.push(cur); used[cur] = 1; }
  while (order.length < m) {
    let best = -1, bv = -1;
    for (let j = 0; j < m; j++) if (!used[j]) {
      const v = adj[cur * m + j] * 1e6 + cols[j].count;
      if (v > bv) { bv = v; best = j; }
    }
    order.push(best); used[best] = 1; cur = best;
  }
  return order.map((i) => cols[i]);
}

function paletteForm(u32: Uint32Array, ents: any[], name: string): Form {
  const index = new Map<number, number>();
  const plte = new Uint8Array(ents.length * 3);
  let transparent = 0;
  ents.forEach((c, i) => {
    index.set(c.word, i);
    plte[3 * i] = c.r; plte[3 * i + 1] = c.g; plte[3 * i + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent ? Uint8Array.from(ents.slice(0, transparent), (c) => c.a) : null;
  const s = new Uint8Array(u32.length);
  for (let i = 0; i < u32.length; i++) s[i] = index.get(u32[i])!;
  return { ct: 3, bpp: 1, samples: s, plte, trns, name };
}

// ---------- filters ----------
function filterRow(t: number, s: Uint8Array, cur: number, prev: number, n: number, bpp: number, out: Uint8Array, o: number) {
  if (t === 0) { for (let i = 0; i < n; i++) out[o + i] = s[cur + i]; return; }
  if (t === 1) { for (let i = 0; i < n; i++) out[o + i] = s[cur + i] - (i >= bpp ? s[cur + i - bpp] : 0); return; }
  if (t === 2) { for (let i = 0; i < n; i++) out[o + i] = s[cur + i] - (prev >= 0 ? s[prev + i] : 0); return; }
  if (t === 3) { for (let i = 0; i < n; i++) out[o + i] = s[cur + i] - (((i >= bpp ? s[cur + i - bpp] : 0) + (prev >= 0 ? s[prev + i] : 0)) >> 1); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? s[cur + i - bpp] : 0;
    const b = prev >= 0 ? s[prev + i] : 0;
    const c = prev >= 0 && i >= bpp ? s[prev + i - bpp] : 0;
    out[o + i] = s[cur + i] - paeth(a, b, c);
  }
}

function filtered(f: Form, w: number, h: number, choice: number | string, into: Uint8Array | null): Uint8Array {
  const stride = w * f.bpp;
  const raw = into && into.length === h * (stride + 1) ? into : new Uint8Array(h * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  const hist = new Int32Array(256);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const at = y * (stride + 1);
    const cur = y * stride, prev = y ? cur - stride : -1;
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, f.samples, cur, prev, stride, f.bpp, raw, at + 1);
      continue;
    }
    let best = Infinity, type = 0;
    const ctx = choice === 'brute' ? raw.subarray(Math.max(0, at - 32768), at) : null;
    for (let t = 0; t < 5; t++) {
      const tr = trial[t];
      tr[0] = t;
      filterRow(t, f.samples, cur, prev, stride, f.bpp, tr, 1);
      let cost = 0;
      if (choice === 'minsum') { for (let i = 1; i <= stride; i++) { const v = tr[i]; cost += v < 128 ? v : 256 - v; } }
      else if (choice === 'entropy') {
        hist.fill(0);
        for (let i = 1; i <= stride; i++) hist[tr[i]]++;
        for (let v = 0; v < 256; v++) if (hist[v]) cost -= hist[v] * Math.log2(hist[v] / stride);
      }
      else if (choice === 'pairs') {
        stamp++;
        for (let i = 2; i <= stride; i++) { const p = (tr[i - 1] << 8) | tr[i]; if (seen[p] !== stamp) { seen[p] = stamp; cost++; } }
      } else {
        cost = deflateSync(tr, ctx!.length ? { level: BL, memLevel: 9, dictionary: ctx! } : { level: BL, memLevel: 9 }).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- main ----------
function zbest(data: Uint8Array): Uint8Array {
  let best: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (!best || z.length < best.length) best = z;
  }
  return best!;
}

function squeeze(rgba: Uint8Array, w: number, h: number): Uint8Array {
  // screen: every form x filter choice weighed by zlib level 6 with its PLTE/tRNS bytes; only the leader is kept
  let pick: { f: Form; data: Uint8Array; size: number; name: string } | null = null;
  let spare: Uint8Array | null = null;
  for (const f of forms(rgba)) {
    const extra = (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);
    const choices: (number | string)[] = f.ct === 3 ? [0, 'minsum', 'entropy', 'brute'] : [0, 1, 2, 4, 'minsum', 'entropy', 'pairs', 'brute'];
    for (const c of choices) {
      // a loser's buffer is filtered into again, so the screen holds two images' data at most
      const data = filtered(f, w, h, c, spare);
      spare = null;
      const size = deflateSync(data, { level: 6 }).length + extra;
      const name = f.name + '/' + c;
      if (!pick || size < pick.size || (size === pick.size && name < pick.name)) {
        if (pick) spare = pick.data;
        pick = { f, data, size, name };
      } else spare = data;
    }
  }
  pick = pick!;
  let best = png(w, h, pick.f.ct, pick.f.plte, pick.f.trns, zbest(pick.data));
  if (ITER > 0) {
    const z = optimalDeflate(pick.data, ITER);
    // safety net: our own stream must inflate back to exactly the filtered data, else zlib's stream stays
    let ok = false;
    try { ok = Buffer.compare(inflateSync(z), pick.data) === 0; } catch { ok = false; }
    const f2 = png(w, h, pick.f.ct, pick.f.plte, pick.f.trns, z);
    if (ok && f2.length < best.length) best = f2;
  }
  return best;
}

for (const id of readdirSync(I).sort()) {
  const { w, h, rgba } = decode(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const out = squeeze(rgba, w, h);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}
