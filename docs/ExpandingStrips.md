# Growing a square by copying exterior strips

**[Follow-up · 14 December 2026](../studies/eight-trillion/)**. The new proofs carry the dynamics all the way from blank for the twelve- and sixteen-letter clockwise squares and a progression of east squares. The six-letter check starts at the published rim.

[Field study](https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/two-trillion/#square) · [Lean source](../TurmiteLean/Highways/GrowingStrips/StripGeometry.lean) · [Six-letter induction](https://github.com/lcww1/turmite-field-atlas/blob/main/data/short-sweep/two-trillion/squares/PROOF.md) · [Twelve-letter check](https://github.com/lcww1/turmite-field-atlas/tree/main/data/short-sweep/two-trillion/crosscheck)

Opposite sides of a square walk may require different cuts. If a straight passage is lengthened by copying a strip, one original cell can have several images. To carry colour and visit information forward unambiguously, each new exterior cell must have exactly one original source.

In namespace `StripGeometry`, a `Plan` specifies an omitted integer rectangle and a positive step s. Each cut lies inside the rectangle with room for 2s cells. The horizontal cut is constant above the rectangle and constant below it. The two constants can differ. The corresponding vertical cuts can differ to the east and west. `Exterior m` means strictly outside the rectangle enlarged by m on all sides. `Expand n` is the relation obtained from the two one-dimensional strip maps.

| Theorem in `Plan` | Claim for n ≥ 0 |
|---|---|
| `compose` | For an exterior source, expansion by n+1 factors exactly into one expansion followed by n expansions. |
| `outward` | For an exterior source related to its image, being outside margin m ≥ 0 is equivalent to the image being outside margin m+ns. |
| `unique_preimage` | Every cell outside margin ns has exactly one exterior source under expansion by n. |

The four concrete plans discharge all cut and spacing conditions. Their names refer to the length of each literal rule.

| Plan | Rule | s | Added width per block |
|---|---|---:|---:|
| `six` | `LRRRLR` | 2 | 4 |
| `eight` | `LRRRRLLR` | 19 | 38 |
| `eleven` | `LRLLLRRLRLL` | 2 | 4 |
| `twelve` | `LRLLLLLLLLRL` | 2 | 4 |

These are the geometric steps in the Field Atlas inductions. They are independent of the Truchet reconstruction theorem and require no manuscript hypotheses about the dynamics. No condition is placed on the omitted interior. A dynamical proof must still establish the entrance from blank or seed, the trace through the joins, the read colours and any claimed visit counts. The [existing eleven-letter proof](../TurmiteLean/Highways/LRLLLRRLRLL.lean) supplies a separate formal example of the dynamics.

## Reproduce

On `lean/expanding-strip-geometry`, using the pinned Lean 4 toolchain, run

```sh
lake build
lake env lean TurmiteLean/Highways/GrowingStrips/StripGeometry.lean
```

The last three commands in the source print the axiom dependencies of the three theorems. The module imports only `Std`.
