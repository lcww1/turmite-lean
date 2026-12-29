# Home trips and the layer-26 prediction

**Liam Welsh (lcww1) · 29 December 2026 · Prepared with OpenAI Codex**

[Interactive six-trip explorer](SIX.html) · [LLRRL analysis](LLRRL.md) · [LRRLL crossing](LAYER26.md) · [Radius 53](WEST.md) · [Reproduction](REPLAY.md)

## Completed walks

| Rule | Previous checkpoint | New endpoint | Independent checks on the extension |
|---|---:|---:|---|
| LLRRL | 6 trillion | **12 trillion** | Scalar CPU walk, separate block replay, 357,628 Radeon Vulkan blocks |
| LRRLL | 12 trillion | **24 trillion** | CPU walk, 11,444,092 blocks each on Radeon Vulkan and Apple Metal |

Both endpoints are at (0,0) facing north. The final states are [LLRRL](evidence/twelve/test.end) and [LRRLL](evidence/lrrll/end.bin). GPU block starts came from the CPU. All 2,794 LRRLL stages agreed, including the visit records, rare blocks, crossing and endpoint. [Comparison](evidence/comparison.txt).

**LRRLL** first qualified on layer 26 at move **20,956,390,820,350**. The LRRLL-based forecast missed by −0.0662893% using observed divided by predicted, minus one. Both single-phase forecasts passed the ±1% test, while the pooled one missed. [Original prediction](https://github.com/lcww1/turmite-lean/blob/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips/forecast26.txt) · [Replayed crossing](evidence/crossing.txt). The final layer-26 count was 2,334,173. Layer 27 was still below threshold at 1,244,376 of 2,117,151 visits.

The site radius remained 53. A second ascending pass changed the turn at each of 50 sites. The original radius-54 forecast is pending. [Lean proves](west/src/SecondPass.lean) the forecast sweep would require at least 150 more visits across those cells. [Only two approaches](west/src/TwoWays.lean) could cross immediately with the present column unchanged.

**LLRRL** added 141 new faces. All 424 new local checks passed on one height. Lean proves both global home-trip inequalities through **12,405,772 moves** from blank at every height. It isolates the six exceptional trips for all times at starting heights 4–15 for A and 4–14 for B. The twelve-trillion evidence is computational. The proof of either global inequality for all heights and all time is open. [Exact outstanding hypotheses](horizon/src/Future.lean) · [Joint comparison](advanced/src/SharedHeight.lean).

A separate literal blank replay through 8,551,472,546 moves resolves the last two difficult activation checks in the measured record. They occurred on the same trip and the second height left five places to spare. That conclusion depends on a finite replay, separate from the Lean prefix.

## Prospective test for layer 27

[Three forecasts](forecast27.txt) were fixed at the 24-trillion checkpoint. The primary estimate uses LRRLL’s own cumulative rate. The two comparisons use the earlier LLRRL trillion-move record and the four other phases at equal exposure. [Recalculate the forecasts](src/next27.py) from this checkout.

## Scope and attribution

This study extends [the published home-trip results](https://github.com/lcww1/turmite-lean/tree/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips). Earlier work includes Josh Miller’s proved RRRLL model and Tim McNamara’s shifted-phase crossing experiments. See [credits and licences](LLRRL.md#credits). The accompanying checksums cover the supplied sources and results, excluding the checksum manifest itself.
