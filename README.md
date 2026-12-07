[![Rubik's Cube Solver](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Anonymus22/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/Anonymus22/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

# Two-Phase Rubik's Cube Solver

An original implementation of Herbert Kociemba's two-phase algorithm for the
[Rubik's Cube Solver](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
competition. It solves each scrambled 3x3x3 cube as shortly as its node budget allows.

## How it works

- **Cubie model** -- corners and edges with twist/flip, built from the cube's 3D geometry.
- **Phase 1** -- iterative deepening to the subgroup `<U, D, R2, F2, L2, B2>`, guided by
  pruning tables over the twist, flip and slice coordinates, plus a combined
  twist+flip table (orientation-only distance to the subgroup) that raises the
  phase-1 lower bound and finds more subgroup states per node.
- **Phase 2** -- a second iterative-deepening search inside the subgroup, guided by pruning
  tables over the slice permutation, corner and edge coordinates, plus corner parity.
- **Inverse search** -- the same search is run on the inverse cube when the forward solution
  is long (20 moves or more); the shorter of the two solutions wins.
- **Three whole-cube frames** -- the search is run in the identity frame and in the frames
  with the R/L and F/B face pairs as the vertical axis, because each frame uses a
  different two-phase subgroup and the shortest solution over the three frames is often
  shorter than any single frame's. A solution in a framed cube maps back to the original
  cube by the inverse face map (powers preserved) and is verified on the original cube
  before it is accepted.
- **Deterministic budget** -- every search is cut off by a fixed node count (6M per
  direction), never by the wall clock, so two runs on the same set produce byte-identical
  output.

## Practice-set score

On the kit's practice set (10 cubes, par 14-16), measured with the kit's own scorer:

| solver | score |
| --- | --- |
| House baseline (two-phase 1.0.0) | 585,405 |
| Prior entry (29 Nov run, re-graded on this practice set) | 702,992 |
| This entry (6M nodes per direction, 3 frames) | **716,323** |

Solutions average 18.8 moves (best 16, worst 20), against the baseline's 21-22 moves.
The whole set runs in about 23 seconds on one CPU, inside the 60-second wall budget.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is a single self-contained file (Node 22, no dependencies beyond the built-ins).
It reads `/input/<id>/cube.txt` and writes `/output/<id>/solution.txt` for every instance.

## License

MIT -- see [LICENSE](LICENSE).
