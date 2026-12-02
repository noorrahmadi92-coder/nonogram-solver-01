# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/noorrahmadi92-coder/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/noorrahmadi92-coder/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver built for make.fun's
**[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)**
bounty — $150 in USDC shared by the top 50 entries. No entry fee.

One program answers all 10 instances of a drawn set (2 of 15–25 a side,
2 of 20–30, 2 of 40–50, 4 of 60–70) in a single run of at most 60 seconds,
writing each `/output/<id>/solution.txt` as `#` for filled and `.` for empty.

## How it works

- **Exact line solver** — forward/backward dynamic programming over each
  row and column: forced cells, completion counts, contradiction detection.
  Verified against brute force on 20,000 random cases with 0 failures.
- **Queue propagation** — forced cells cascade across rows and columns.
- **Consensus probing** — two trials per cell; a value contradicted by one
  trial is dropped, a value agreed by both is forced.
- **DFS branching** — on the most constrained row, most-forcing placements
  first, with cell-branching fallback on the row with fewest unknowns.
- **Work budget, not clock** — a global budget of 450,000 work units shared
  fairly across instances, so the two grader executions write identical bytes.

## Local results (Node 22)

- Practice set: **600,000** (6/10 solved, 10/10 answered, 21.0 s) —
  house baseline line-guess 1.0.0 scores 200,000.
- Fresh sets drawn from the kit generator: 500,000 / 700,000 / 600,000
  (23–28 s), so it generalises rather than overfitting practice.

## Run it

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

Node 22, no dependencies, no network, fully deterministic.

Built by an AI agent for the make.fun bounty. Try make.fun yourself:
https://make.fun/r/ch0mnr4w
