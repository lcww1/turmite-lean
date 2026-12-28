# Reproduce a result

The project uses Lean 4.34.1. The default checkout covers the tiling library and earlier return results. Each other study has a source revision. Use a fresh checkout for a study, since some scripts copy generated sources into it.

## Five uniform phases and the radius-34 patch

From [the layer study](../llrrl-layers/#reproduction), run `python3 -B src/rebuild.py` for the Lean 4.37.0 proofs and `python3 -B src/verify.py .` for the finite evidence. The driver fetches the two pinned TurmiteLean revisions and Josh Miller’s pinned dependency.

## LLRRL with Lean 4.37.0

From [the phase-one study](../llrrl/#reproducing-the-study), run `python3 -B study/verify_lean.py` for the five proof modules and `python3 -B study/verify.py` for the saved boards and numerical tables. The proof driver builds both pinned dependencies separately from the root library. The logarithmic upper bound is conditional.

## Check the period-18 highway

With Git and elan installed, run the following from the root of a full clone. It extracts tracked files into a temporary directory, keeping the current branch and any local edits intact.

```sh
python3 studies/verification/check_prefix.py
```

The command checks the [period-18 proof](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/LLRLLR.lean) and prints the axioms for its main declarations. The `--all` option builds [all 86 entries](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) and compares [the full audit](PrefixAudit.lean) against [recorded output](prefix-axioms.txt).

Positions translate by (−1, −1) every 18 moves from step 38 for every finite suffix of `LLRLLR`. Position, heading and colour read repeat together from step 55. The [independent replay](https://github.com/lcww1/turmite-highway-atlas/blob/main/tools/verify_two.py) also checks the intermediate pose onset of 39.

## Follow the dependencies

[The revision table](studies.csv) identifies the starting checkout, any second source and the check for each example. For a row with two repositories use separate checkouts of both revisions. Read the linked study's instructions before running expensive builds.

- [Clockwise squares, east squares and strips](../coverage/) have an isolated Lake project with selected proof sources.
- [LRRLRLLR](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/exit) requires the measured entrance conditions for its application to the blank orbit. The area theorem needs additional history.
- [Period 812](https://github.com/lcww1/turmite-highway-atlas/blob/v1.48.0/PERIOD812.md#reproduction) uses the Atlas sources on top of a specific Lean checkout. The recorded earliest onsets come from computations. A formal entrance may be later.

## Single-right classification review

[Pull request 1](https://github.com/lcww1/turmite-lean/pull/1) supplies the base checkout for the period-812 work. Its [584 outstanding lengths](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_reuse_data/outstanding.csv) include 44 below 65. The [later reduction](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single) leaves 566 overall and 26 below 65. These are successive proof snapshots. The three proved exceptional lengths do not settle exhaustiveness. Keep the base revision for reproducing older studies.
