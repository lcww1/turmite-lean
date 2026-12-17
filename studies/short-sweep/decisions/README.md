# Memory, expansion and the remaining single-right cases

17 December 2026 · [Highway Atlas](https://lcww1.github.io/turmite-highway-atlas/sweep-decisions.html) · [Complete evidence](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions) · [Preceding development](../advance/)

A walk can start repeating after billions of moves. What determines that it will go on repeating? The memory criterion gives one answer. For a valid cyclic word using both turns and any finite initial paint, an eventual highway exists **if and only if** there is a fixed window in which every sufficiently late nonzero read finds a previous departure at the same site. We store the actual old colours because several colours can give the same turn.

## Where to find the results

| Question | Formal result | Evidence and remaining assumptions |
|---|---|---|
| How much past history suffices? | [Criterion](memory/TurmiteLean/Highways/Memory/Criterion.lean), [least window](memory/TurmiteLean/Highways/Memory/Compute.lean) and [remote reads](memory/TurmiteLean/Highways/Memory/Remote.lean) | [Guide and audit](memory/). The criterion does not supply a decision procedure for arbitrary starts. |
| Can this window grow quadratically with the period? | [Bounds on the moving-gap family](quadratic/code/Squeeze.lean) and [template checks](quadratic/code/Templates.lean) | [Construction and limiting argument](quadratic/). The geometric extraction and the limit 3/256 are justified separately. |
| Which palettes preserve an expanding path? | [Transfer under a change of word](expansion/lean/PrefixTransfer.lean) | [Shared finite grids](expansion/) and [two distinct memory laws at rate 1/6](expansion/LAG.md). The specific grids and weak limits use external calculations. |
| Why does the 19-letter clock change? | [First-exit reduction and stacked tiles](columns/), [population identities and a 60-move loop](breaktest/) | [The break at column 135,608](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/breaktest). The all-time exit hypothesis is open. |
| Can LLRR discover sites in quadratic time? | [Conditional clock bound and doubling-band criterion](gaps/) | [Physical evidence through 250 billion moves](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/gaps). The premise about the sum over future gaps is open. |
| Is 65 the first single-right exception? | [Five new proofs](single/) and [the combined reduction](single/lean/TurmiteLean/Highways/SingleRight/After61x38x55x48x42.lean) | The proofs leave 26 cases below 65, 566 overall. [Split arithmetic](support/) checks the extracted memory inequalities. |

[The five final period proofs and the combined theorem](single/evidence/AuditAfter61x38x55x48x42.log) use only the usual Lean axioms. All 508 segments and the intermediate joins passed independent kernel replay. The [physical ledger](single/evidence/literal.csv) also contains the 26 outstanding lengths. Agreement of the independent physical verifier is insufficient to mark those proofs complete.

## Reproduction

These are separate studies on pinned source trees using Lean 4.34.1. The branch's default Lake build covers its inherited library. Follow the local guides for the additions. The expensive single-right chain uses the same finite development as the [previous length-nine proof](../advance/nine/).

For a short replay use fresh paths in an authorised scratch directory. Start here with SCRATCH set to its absolute path. The memory and transfer scripts each build their pinned imports. Each geometry script creates its own lean-check directory.

~~~sh
here="$PWD"
bash memory/replay.sh "$SCRATCH/memory"
bash expansion/lean.sh "$SCRATCH/transfer"
mkdir "$SCRATCH/columns" "$SCRATCH/breaktest"
(cd "$SCRATCH/columns" && bash "$here/columns/proof/check.sh" "$here/columns/proof")
(cd "$SCRATCH/breaktest" && bash "$here/breaktest/proof/check.sh" "$here/breaktest/proof")
python3 -B single/tools/status.py
~~~

The last command checks the published statements, receipts and physical witnesses. For a new full kernel build see [single-right instructions](single/README.md). The [SHA-256 manifest](SHA256SUMS) covers this directory.
