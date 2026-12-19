# Blank-start exclusion proofs

Start with `LRLLLRRLRLL`. On an all-zero lattice the ant reaches opposite corners of expanding squares at arbitrarily late times. This excludes a path that eventually repeats with a fixed nonzero displacement. The [proof](TurmiteLean/Highways/LRLLLRRLRLL.lean) includes the literal word, the corner clocks and the exclusion.

This is a standalone Lake project. In a fresh checkout with elan installed, run the following from this directory. The first command is for macOS. On Linux use `sha256sum -c SHA256SUMS`.

```sh
shasum -a 256 -c SHA256SUMS
lake build TurmiteLean.Highways.LRLLLRRLRLL
printf '%s\n' 'import TurmiteLean.Highways.LRLLLRRLRLL' '#print axioms TurmiteLean.Highways.LRLLLRRLRLL.literal_no_highway' | lake env lean --stdin
```

## Choose a second example

| Result | Lake target after `lake build` | How to read the result |
|---|---|---|
| Widening strip `LLRLRLL` | `TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLL` | Apply [Family.noHighway](TurmiteLean/Highways/GrowingStrips/Family.lean) to [the checked family](TurmiteLean/Highways/GrowingStrips/Witnesses/LLRLRLL.lean). [AtlasGrowth](TurmiteLean/Highways/AtlasGrowth.lean) collects all 69. |
| East square `LLRLL` | `TurmiteLean.Highways.LLRLL.Geometry` | [no_highway](TurmiteLean/Highways/LLRLL/Geometry.lean) follows from the circuit and four frontiers. [Captures](TurmiteLean/Highways/LLRLL/Captures.lean) treats repetitions. |
| Additional east squares | `TurmiteLean.Highways.LLRLL.EastAtlas.Cluster` | The [sixteen individual members](TurmiteLean/Highways/LLRLL/EastAtlas.lean) and [fifteen sharing a circuit](TurmiteLean/Highways/LLRLL/EastAtlas/Cluster.lean) use different enumerations. |
| Clockwise squares | `TurmiteLean.Highways.AtlasClockSquares` and `TurmiteLean.Highways.AtlasSquareCaptures` | Check the panel membership and opening agreement in [square](TurmiteLean/Highways/AtlasClockSquares.lean) or [consequences](TurmiteLean/Highways/AtlasSquareCaptures.lean). |

For all selected modules run `lake build` here, then `lake env lean Audit.lean`. Individual witnesses can be expensive. [Axiom output](axioms.txt) records the declarations in [Audit.lean](Audit.lean), with the standard Lean axioms used by each. This audit used the archived compiled modules after matching their source digests. A fresh build checks the terms from source.

## Provenance and limits

[SHA256SUMS](SHA256SUMS) identifies the 293 unmodified Lean source files and three project files extracted from research revision `4dfb9ed5b15224cd3408a292366dda3ea16a4fa4`. This directory supplies the import closure, its own umbrella module and the audit driver. Use the public revision containing this directory to build it. The original research revision is a provenance identifier.

The [Highway Atlas roster](https://github.com/lcww1/turmite-highway-atlas/tree/main/data/coverage/proofs) includes additional cases whose full proof modules are outside this selection. A row or an audit digest alone cannot reproduce a kernel check. The Python check reconstructs roster membership independently of the Lean builds.
