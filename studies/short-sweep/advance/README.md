# Highways, permanent expansion and the limits of an LLRR bound

[Atlas guide](https://lcww1.github.io/turmite-highway-atlas/sweep-results.html) · [Full study, measurements and interactive files](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance) · [Earlier sweep proofs](../)

Two length-nine rules behave differently on the blank grid. The starting phase is colour zero, the initial head faces north, and time counts completed moves. The proofs also distinguish a path from its heading and the colour it reads. A proof with a prepared starting grid has a separate hypothesis.

| Question | Result | Start here |
|---|---|---|
| Does LLRLRRLLL ever become a highway? | No. From blank it grows in a triangle, with limiting discovery rate 3/20 and limiting fill 1/2. | [Geometry, side clocks and limits](triangle/) · [Theorems](triangle/Results.lean) |
| Can that triangle appear on other palettes? | One finitely supported board gives the same head trajectory to every palette starting LLRLRRLLL on cyclic repetition. The count of 26,188 painted cells comes from the accompanying extraction. | [Prepared family](triangle/family/) · [Shared grid](triangle/family/Shared.lean) |
| Which highway periods are possible? | For displacement (−2, +2), every multiple of four from 872 is realised on a suitable finite colouring of LLRLRRLLLRLL. A narrower family starts at 808. These thresholds need not be optimal. | [Period and counting theorems](routes/) · [Parity](routes/lean/Parity.lean) · [Earlier periods](routes/lean/Earlier.lean) |
| When does LLLLLLLRL first translate from blank? | Its least period is 452. The first path, pose and full-read clocks are 756,289,068, 756,289,069 and 756,289,256. | [Length 9](nine/) · [First onsets](nine/lean/TurmiteLean/Highways/SingleRight/NineOnsets.lean) |
| How much of the single-right law remains? | The union of two batches left 574 obligations. [Lengths 41 and 45](classification/) reduce that to 572. Length 9 leaves 571, including 31 below 65. | [Combined theorem](nine/lean/TurmiteLean/Highways/SingleRight/NineProgress.lean) · [Remaining rows](nine/data/remaining.csv) |
| Can the older LLRR square conjecture hold for every gap? | Two computed blank gaps violate it. The kernel verifies arithmetic on extracted values and also proves general bounds on terminal pieces and radial tests. | [Scope and finite witnesses](joint/) |

The period graph gives a construction from finite paint. Its precise multiplicity theorem is [Cofinite.lean](routes/lean/Cofinite.lean). The stronger base 5.3746 uses an [external exact-integer argument](routes/METHOD.md#weighted-returns). The 13 additional expanding schedules at lengths 19 and 20 are [computer-assisted proofs](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/growth), separate from the nine-letter Lean proof. The claim that length 65 is the first exception to the ordinary single-right law remains open.

## Checking the development

These are separate Lean 4.34.1 projects or overlays. The default Lake target builds the inherited library. For these additions follow each study's own commands in a fresh directory. Some proofs are too large for routine CI. Only portable sources, proposals, extracted data, hashes and logs are included.

* [Triangle replay](triangle/REPRODUCE.md) covers the blank theorem and both families. [Prepared-order proofs](routes/REPLAY.md) also provide an independent scalar verifier.
* [Length 9 replay](nine/README.md) installs on the pinned single-right development. The matching [earlier overlay](classification/) contains the joins for lengths 41 and 45. The latest [axiom audit](nine/evidence/Audit.log) checks 17 declarations. Inherited modules were matched by hashes for this run.
* [LLRR arithmetic and proof generation](https://github.com/lcww1/turmite-field-atlas/tree/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/advance/joint/REPLAY.md) use the independently recorded trajectory tables. A verified inequality on one row does not by itself prove that the dynamics produced that row.
