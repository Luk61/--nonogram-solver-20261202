![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Luk61/--nonogram-solver-20261202/rank.svg)
![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Luk61/--nonogram-solver-20261202/reward.svg)

# Nonogram solver

Entry for [Make the best nonogram solver](https://make.fun/bounty/nonogram-solver-01-run-20261202)
($150, ends Dec 4 2026 20:00 Beijing). One program answers 10 nonograms in a
single run; each instance is scored 1000 if its grid satisfies every clue,
else 0.

## How it works

Original implementation, no copied solver code:

- **Exact line solver** — forward/backward DP over block placements (the
  Batenburg–Kosters approach from the published nonogram literature). A cell
  is fixed only when every placement consistent with the known cells agrees
  on it. Complete lines are validated too, so contradictions surface early.
  DP tables reuse preallocated scratch buffers.
- **Propagation** — dirty row/column queues run the line solver to a fixed
  point.
- **Full probing** — every unknown cell tried both ways; a value that
  contradicts is ruled out, assignments both trials agree on are committed.
- **DFS** — shortlist probing (up to 8 best candidate cells, gain-based
  branching) plus whole-line branching when a line has only 2–8 consistent
  placements.
- **Tabu local search** (last resort for the big dense puzzles where
  propagation settles almost nothing) — single-cell flips minimizing the
  sum of per-line Hamming distances to a clue-satisfying string, with a
  seeded PRNG, tabu list, and restarts.
- **Deterministic budgets** — every budget is counted in line solves /
  distance evaluations, never wall-clock time; no `Date`, no `Math.random`,
  fixed orders. Two runs write identical bytes. Per-puzzle budgets are fair
  shares of a global work cap, so later puzzles are never starved. Unsolved
  puzzles still get a well-formed grid (unknowns written empty) so the entry
  stays format-valid on all 10 instances, and one bad instance can never
  kill the run (per-puzzle try/catch with fallback grid).

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see LICENSE.
