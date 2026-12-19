# When does a turmite settle into a highway?

**[How long does a read depend on the past? · 18 December 2026](mechanisms/)** Square-root lookback, the local cause of the column 135,608 failure, the eight-cell exit, a quadratic-clock criterion and an inlet obstruction.

**[Memory, expansion and five new blank-start proofs · 17 December 2026](decisions/)** · A finite-memory criterion for highways, a conditional quadratic LLRR clock, a local return loop and a reduction to 26 lengths below 65.

**[Follow the new proofs](advance/)** · A permanent triangle, two families of least periods, the first translated position of the length-nine single-right walk, and two limits on the LLRR argument. The earlier evidence below is preserved.

[Highway Atlas](https://lcww1.github.io/turmite-highway-atlas/sweep.html) · [Field Atlas experiment](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/) · [Earlier proofs](../eight-trillion/)

The proofs below distinguish three starting conditions. A prepared grid proves that a route is possible. An induction from blank proves what the specified word actually does from colour zero. A proof from an observed checkpoint depends on separately establishing that the blank walk reached it.

| Starting condition | What Lean proves | Source |
|---|---|---|
| Finitely many prepared colours | For every n ≥ 0, at least 4ⁿ cyclic orders have least positional period 168 + 64n and at least 4ⁿ have period 216 + 64n. This holds whenever the cyclic palette begins `LLRLRRLLL` on repetition, including `LLRLRRL` and `LLRLRRLL`. | [Argument](seeded/) · [Multiplicity](seeded/Multiplicity.lean) · [Interactive routes](https://lcww1.github.io/turmite-highway-atlas/data/sweep/seeded/explorer.html) |
| Blank grid | At lengths 14 and 15 the two stated phases make expanding squares. The visited area divided by elapsed moves tends to ⅛ and the fill fraction tends to one. No time shift or grid symmetry identifies the two tails. | [Squares](squares/) · [Statements](squares/Results.lean) |
| Specified local fields | `LRRLRLLR` translates by (8, −8) every 1,580 moves. Lean proves two finite launches and computes onsets and later areas under the stated entrance and history hypotheses. The independent 3.624-trillion-move blank replay is computational evidence. | [Exit](exit/) · [Results](exit/Results.lean) · [Area calculation](exit/Checkpoint.lean) |
| Single right from blank | Each of 16 further lengths relative to the earlier 608-case list has the predicted least period. Six overlap another branch. The general onset theorem explains why a colour match can lag a position match. | [Reconciled progress](classification/) · [The 16 cases](https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/docs/single_right_low_16.md) |

## Rebuild

From this folder use a fresh destination for each build. The commands use Lean 4.34.1, Lake and Python. The exit check imports the pinned earlier model from Git history, so fetch commit `b778a82591a37b917489a9938c323fc2fde68c0d` if cloning shallowly.

~~~sh
(cd seeded && bash check.sh)
(cd squares && bash build.sh ../square-run)
(cd exit && bash build.sh ../exit-run ../../..)
python3 classification/reconcile.py
~~~

Each of the three directories includes the proof statements, assumptions, build script, recorded checks and a SHA-256 manifest. Replaying the proof objects is separate from rerunning the long trajectories. The single-right proof sources and their build instructions are on the two branches identified in the [ledger](classification/). The accompanying [experimental checker](kernel-test/) measures verification cost and contributes no theorems about the physical orbit.
