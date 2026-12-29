# A second pass changes the radius-54 test

**LRRLL · Liam Welsh (lcww1) · 29 December 2026**

This is separate from the layer-26 result. Radius uses the ant's lattice site. The layer counter uses the pre-turn face. Either can change without the other.

## What the walk did

At move 6,719,958,685,197 the ant first reached radius 53 at (−53, 32), facing west. On x = −53 it wrote a strip of ones. Two later ascending passes both covered rows −22 through 27. They were 50 reads of this column spread over 98 physical moves each.

| Pass | First read | Last read | Old → new | Turn on the following read |
|---|---:|---:|---|---|
| First | 8,016,328,927,034 | 8,016,328,927,131 | 1 → 2 | Right |
| Second | **13,477,354,072,662** | **13,477,354,072,759** | 2 → 3 | Left |

The first pass preserved the turns needed for the published prediction. The second reversed all 50. Among 21 completed transitions from radius 32 through the landing at 53, 16 had no extra pass and five had one. This is the first double pass in this monitored series. The transition to radius 54 is still open.

The frozen [original forecast](evidence/after53.txt) predicted a west-facing landing at (−54, 33), 28 repetitions of LLRR followed by LLL, and the break at offset 114. There was no timing claim. That forecast is still to be scored at the actual landing. We retained it separately from the [new conditional tests](evidence/after-second.txt).

## What a return can do now

Suppose the next contact comes from the east to (−53, y) heading west, with this column unchanged, the outer column blank and site radius still 53. Parity forces even y. The 53 possibilities from −52 through 52 give just two immediate westward exits. In the remaining 51 cases the ant is back on x = −52 after two moves. After that the column has been written again and the classification must be recomputed.

| Entry y | Pose after two moves | First turns from landing | First turn differing from repeated LLRR | First different position |
|---:|---|---|---:|---:|
| 32 | (−54, 33) west | LLRR LLRR LLRL | 11 | 12 |
| −22 | (−54, −23) west | LLL | 2 | 3 |

Offsets begin at zero at the landing. At the upper exit the ant first reads a 3 at (−53, 27) facing south. At offset 12 it is at (−52, 27), facing east. The comparison uses the forecast pattern as a reference. Both entries remain hypothetical. [All hypothetical entries](evidence/approaches.csv) · [Counterfactual check](src/approach.py) · [Lean classification](west/src/TwoWays.lean).

## What would restore the long sweep?

The earlier [transfer theorem](https://github.com/lcww1/turmite-lean/blob/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/west-returns/src/Transfer.lean) assumed at most one intervening visit at each protected interior site. That assumption has now failed. The theorem itself remains valid.

For a west-facing landing at (−54, 33), **each of the 50 repainted cells must be read another 3 or 4 times modulo 5 before the landing** if all 28 LLRR blocks are to occur. A cell currently at 3 must reach 1 or 2. This gives an unconditional minimum of **150 further visits** to that set for this geometry. A total of 150 could be distributed incorrectly. No global wait time or number of complete passes follows.

[SecondPass.lean](west/src/SecondPass.lean) proves the converse of the strip test, a modular visit-count formula, the minimum and the equivalence for all 28 blocks when the outer column stays blank and the remaining six inner cells turn right. The final LLL tail has extra requirements at the end. The proof does not assert the future landing or any particular regeneration sequence.

## Verification

Both GPU implementations replayed the CPU blocks and flagged the western reads. A separate Python replay reconstructed [the entire 1,048,576-move block](evidence/lrrll/rare.csv) and the [edge trace](evidence/lrrll/edge.csv). The column was compared at the 12-trillion checkpoint, just before the rare block, after it and at the endpoint. Golly 5.0 [matched](evidence/westGolly.txt) the head and nonzero board immediately before the second pass, at its final read's endpoint and at block end. The formal results are conditional on the measured column. [Reproduction](REPLAY.md).
