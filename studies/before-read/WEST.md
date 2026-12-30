# The cost of returning to the west column

**Liam Welsh (lcww1) · 30 December 2026 · Prepared with OpenAI Codex**

LRRLL made **no read at x ≤ −47** during the 24-to-48-trillion extension. The 50 sites at x = −53, y = −22 through 27, were still colour 3 at the endpoint. The site radius remained 53. No proposed radius-54 landing has been confirmed or ruled out by the elapsed time.

## Conditional lower bound

The [earlier study](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height/WEST.md) found that 28 LLRR blocks from (−54,33) facing west require all 50 overwritten sites to be right-turn sites again. Each starts at 3 and therefore needs at least three reads. That gave a 150-read lower bound on this band.

We can account for neighbouring sites as well. [Landing.lean](proof/src/Landing.lean) proves the following for the physical walk from blank, subject to explicit hypotheses.

1. Start to the east of x = −53 with the column profile after the second pass. The sites at y = −23 and 28 through 32 have colour 1, y = −22 through 27 have colour 3, and all remaining rows have colour 0.
2. Up to the final approach the ant remains at x ≥ −53. It reaches (−53,32) facing west and then (−53,33) facing north.
3. It lands at (−54,33) facing west and makes 28 LLRR blocks.

Then **at least 188 reads on x = −53 precede the final two**, giving at least 190 including the exit. No date, scheduled order of actual returns, or eventual occurrence follows from the theorem. The minimum of 188 concerns the whole column. The 150 bound still describes the 50 overwritten sites alone.

## Why 94 pairs are necessary

A returning contact begins on an even row, facing west. LL uses the odd row below, while RR uses the odd row above. Unequal turns would enter the next column. [PairsOnWall.lean](proof/src/PairsOnWall.lean) derives the conservation of left and right reads for each such pair from the physical steps, including both interval ends. Each odd read is associated with only one even row by its turn.

| Even rows | Minimum reads before the exit | Reason |
|---|---:|---|
| −24 | 3 | Row −23 must use two right turns before supplying three left turns to −22. Row −24 starts with a left turn. |
| −22 through 26 | 75 | Each of 25 even rows starts at 3 and needs at least three reads. |
| 28, 30, 32 | 15 | Row 27 needs three left reads from 28. The two preceding right turns at 28 change row 29, and restoring 29 imposes the same condition on 30. The argument repeats at 32. |
| 34 | 1 | Row 33 starts at zero and needs its initial left read before it can accept a right-turn pair from 32. |
| **Total** | **94** | Each counted even read has a distinct companion on an odd row. |

[Wall.lean](proof/src/Wall.lean) proves the count from these conservation laws. The resulting bound is sharp in a model where one may choose each new even entry row, ignoring interior access. [wall.py](src/wall.py) checks an explicit word of 94 returns. Take −24 three times, each even row from −22 to 26 three times in increasing order, then 28 and 30 five times each, 34 once, and 32 five times. A further entry at 32 exits and gives the originally predicted 115 turns. This construction does not demonstrate that the walk from blank can visit those entry rows in that order.

## What to watch

The [two immediate exits](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height/west/src/TwoWays.lean) on the unchanged column remain possible. They would reach (−54,−23) or (−54,33), with a first disagreement with the LLRR word at offset 2 or 11 respectively. The new lower bound concerns the latter landing **with all 28 blocks**. At the next approach, record the entry row and first two turns, then check whether rows −24, 28, 30, 32 and 34 begin the necessary preparation. [Checks](evidence/wall.txt) · [Physical record scan](evidence/record.txt).
