# Tree-Match Optimal Deflate PNG Squeezer

[![make.fun bounty](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/tinhdowoss/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/tinhdowoss/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

An entry for make.fun's [PNG squeeze bounty](https://make.fun/bounty/png-squeeze-01-run-20261127): it rewrites each
stored 1280x720 screenshot as a lossless PNG in as few bytes as it can, in plain TypeScript on Node 22 with no
dependencies.

## How it works

- `main.ts` decodes each `/input/<id>/image.png`, then builds every colour form the image allows: a palette
  (type 3, transparent entries first so tRNS stays short) ordered by count, by luminance or by a greedy adjacency
  chain; grey (type 0 / 4); RGB or RGBA (type 2 / 6); a tRNS colour key when one fully transparent value can
  replace the alpha channel. Fully transparent pixels keep their colour.
- Each form is filtered every way the screen tries: fixed filters, minimum sum, per-row entropy, fewest distinct
  byte pairs and brute force (each row's five filters weighed by zlib after the 32 KiB written before it). zlib at
  level 6 ranks them.
- `deflate.ts` recompresses the leader with its own deflate encoder:
  - a binary-tree match finder (depth 256) that records, at every position, each strictly longer match with its
    nearest distance;
  - a shortest-path parse over literals and those matches, priced by an entropy cost model;
  - block splitting by greedy merging of adjacent segments while the exact dynamic-Huffman cost drops;
  - 10 iterations, each parse priced by the previous parse's per-block statistics; the cheapest is written.
- The stream is inflated back and compared with the filtered data before it is used; zlib level 9 is the fallback.

Work is bounded by fixed counts, never by the clock, so two runs give the same bytes. A practice set runs in about
25 s on one core.

## Run

```bash
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

MIT licensed.
