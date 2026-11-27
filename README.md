# Diff two texts faster — fast drop-in for makefun-diff 1.0.0

[![diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/museshiro/diff-speed-01-run-20261126/rank.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/museshiro/diff-speed-01-run-20261126/reward.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)

[Diff two texts faster, 27 November 2026](https://make.fun/competitions/diff-speed-01-run-20261126)

A faster drop-in for make.fun's own `makefun-diff` 1.0.0: `solve.js` answers every case
exactly as the reference does — same lines, same Myers greedy search with the deletion
tie-break, same patch format — but faster.

How it is faster: lines are interned once to small integer ids (compared as integers,
never as strings, inside the search); the Myers search keeps its whole V trace in one
flat `Int32Array`, so no object is allocated per search step; the winning path is rebuilt
by walking that trace backwards; and the patch is emitted as pieces into one array and
joined once, so no per-line string is built by concatenation.

`main.ts` is the program the harness runs: it reads every case from `/input/cases.json`,
answers each with `run` from `solve.js`, and writes `/output/answers.json`.

License: MIT — see [LICENSE](LICENSE).
