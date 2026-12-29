# Which LLRRL trips really need the third height?

**Liam Welsh (lcww1) · 29 December 2026 · Prepared with OpenAI Codex**

[Explore the 16 activations](SIX.html) · [First six trips](SIX.md) · [Final theorems](horizon/src/Future.lean) · [Exact 12-trillion checks](evidence/twelve/last.csv) · [Reproduction](REPLAY.md)

## Findings

**The third height does two jobs.** In the early A shortfall it supplies exactly two additional trips. In the longer B shortfall it supplies 18 at the tightest moment. Any choice of 74 from that local pool must reach back to at least six height-9 trips that predate the first visit to the triggering site. Even the full eligible pool forces at least four such early trips. [Lean proof of the sharp minima](src/OldTrips.lean). These counts apply to the aggregate choice of trips. They say nothing about storage needed by a simulator.

For the blank LLRRL walk let F(k) count activated faces beyond shell k and M(k) count earlier home trips reaching height k or higher. A trip becomes eligible only at the next home departure. Its maximum height counts once. See [the conventions](SIX.md) for the precise pre-turn face, shell and activation definitions.

| Question | Result | Evidence |
|---|---|---|
| Does **A**, F(k) ≤ M(k) + 2, hold for every k ≥ 1? | Through move **12,405,772**, at every move from blank | [Lean](horizon/src/Extent3.lean), `every_height` |
| Does **B**, 2F(k+1) ≤ M(k), hold for every k ≥ 1? | Same unconditional prefix | Same theorem |
| When must a local comparison use three peak heights? | At starts 4–15 for A and 4–14 for B, exactly the two intervals below, for all time | [Lean](horizon/src/Future.lean), `windows_all`, `only_six` |
| Are both whole-exterior bounds valid to 12 trillion? | Yes, subject to the finite walk and replay checks | [Tables](evidence/twelve/) · [Recompute](src/heights.py) |
| Does either inequality hold indefinitely at every height? | **Open.** A sufficient condition is given below. | [Remaining hypotheses](horizon/src/Extent3.lean) |

The all-time local statement refers to the number of adjacent peak heights needed for sufficient comparisons. At heights 1–3 the predecessor study supplies a three-height test. No claim about the minimum widths there is intended.

## Six decisive activations

For a comparison starting at k, one height counts only trips of peak exactly k. Two heights add peak k+1. Three heights add peak k+2. A charges one trip per active face starting in shell k+1. B charges two, starting in shell k+2. Each extra height also adds a shell to the demand. Throughout the two intervals the third shell is empty. The [frontier proof](src/FrontierCases.lean) shows why nothing can be hidden farther out.

A needed three heights from move **5,336 through 5,539** inclusive. B did so from **46,098 through 62,240**. New activations occurred on six trips. The intervals themselves touched many more trips. Each row below uses the last new activation in a group with unchanged supply.

| Test and k | Home trip | Activations | Decisive move | Trips required | First two heights | Added at third height | Spare |
|---|---:|---:|---:|---:|---:|---:|---:|
| A, 5 | 327 | 2 | 5,340 | 19 | 17 | 2 | **0** |
| B, 7 | 2,648 | 4 | 46,110 | 62 | 55 | 16 | 9 |
| B, 7 | 2,672 | 2 | 46,590 | 66 | 56 | 16 | 6 |
| B, 7 | 2,952 | 4 | 51,809 | 74 | 61 | 18 | **5** |
| B, 7 | 3,233 | 3 | 56,760 | 80 | 70 | 18 | 8 |
| B, 7 | 3,401 | 1 | 59,970 | 82 | 77 | 18 | 13 |

At a fixed two-height trip count the supply from each of the two individual heights is fixed. The demand can only increase. Finite shell capacity ensures that a last increase exists even if the ant never returns home again. A two-height payment at that last increase covers all earlier increases in the group. For the six exceptional trips we separately verified equality of the **three-height** counts. This justifies testing the last of the 16 activations in each of six groups. [General argument](advanced/src/Batches.lean) · [Same home trip and same third supply](advanced/src/SixLast.lean) · [Exact dates](advanced/src/EdgeCredit.lean).

## A common test for A and B

Compare A starting at height i with B starting at height i−1. Both look at the same shells. Let n be the number of active faces in shell i+1, and N the combined number in shells i+1 and i+2. Let g, f, h be the numbers of eligible trips peaking **exactly** at i−1, i, i+1. In each alternative comparison the same f plays a different role.

* A can stop after one height if f ≥ n, or two if f+h ≥ N. It requires f ≥ min(n, max(0, N−h)).
* B can stop after one height if g ≥ 2n. Otherwise it requires f ≥ max(0, 2N−g).
* Both short tests pass exactly when f covers the larger of these two requirements. We take the maximum because these are alternative estimates, without pooling or assigning the same trip twice within one estimate.

| Move | Shared height i | Available f | Required f | Margin |
|---|---:|---:|---:|---:|
| 5,340 | 5 | 12 | 14 | −2 |
| 51,809 | 8 | 26 | 39 | −13 |
| 3,624,913 | 15 | 27 | 14 | +13 |
| 8,550,909,267 | 27 | 25 | 20 | +5 |

At move **3,624,913**, 29 faces were active, the second shell was empty, and g, f, h were 57, 27, 15. Both first heights failed separately. A needed 14 of the 27 middle trips after allowing for the upper neighbour. B needed only one after allowing for the lower neighbour. [Shared formula and early examples](advanced/src/SharedHeight.lean) · [Lean certificate for the simultaneous event](horizon/src/Twin.lean) · [Early table](evidence/shared.csv). The last row is an independent computational result.

### The remaining implication

Lean reduces the joint short-width approach to i ≥ 16 and moves after 12,405,772. At a new increase in those two shells, consider an arm only when its first height is short and its two-height supply is still below the permanent capacity threshold. It suffices to test the shared inequality at the last such increase at a fixed supply for either arm. The final increase can be different for the two arms. [`SharedLater` and `common_target`](horizon/src/Future.lean) give the precise statement. It would imply both global inequalities, infinitely many home departures and Θ(log t) growth.

There is a weaker route for one arm at a time. Even if both short widths fail, a three-height payment at the last critical increase at fixed three-height supply suffices for that group. For A only, if the third shell is empty, the two global allowance places can close the comparison once, since no exterior demand remains. For B the allowance is zero. [`Payment` and `RescueTest`](advanced/src/EdgeCredit.lean) formalise the transfer. Proving either `Extent3.Need0` or `Extent3.Need1` uniformly would suffice for recurrence and growth. A local failure would call for another argument and would not itself refute either original inequality.

## The 12-trillion walk

Extending from six to twelve trillion preserved all 2,396 earlier greedy choices and added **141** representatives. Of the **424** new activation checks, all 207 A checks and 217 B checks passed on one height. At the closest new B check, move 7,121,949,323,627, there were 81 earlier trips of peak 36 for 76 required. The closest new A margin was 14. The new width-three capacity thresholds were reached by 9,282,452,987,596 at A start 35 and by 10,436,801,427,923 at B start 34. These are sufficient stopping times from the profile. They do not locate the first qualifying move. [Checks](evidence/twelve/flexible.csv) · [Coverage](evidence/twelve/bands.csv) · [Assignment verifier](src/change.py).

Beyond the initial formal horizon of 2,561,920, 15 higher activation tests needed a second height. They grouped into eight closed comparisons on seven trips. The enlarged formal prefix covers all but **two activations on one trip**, 489,180,528. The first occurred at move 8,550,909,263. Four moves later, 25 peak-27 trips covered 25 of 27 faces. Seven peak-28 trips gave five to spare. All seven came **after** the first reads of the two triggering sites on trip 209,036,159. This contrasts with the early B case where some of the older height-9 supply is indispensable. The new trip itself became eligible only at move 8,550,909,387, too late to contribute at either activation. A fresh blank walk through move 8,551,472,546 gave identical transcripts on the Ryzen and M5. [Trace](evidence/twelve/direct.txt) · [Scalar replay](src/direct.cpp) · [Grouped checks](evidence/twelve/last.csv).

The separate maximum matching that restricts each trip to one representative in its own first-to-third-read interval at exact depth still leaves 13 unmatched. This stronger timing restriction differs from counting all eligible earlier trips. [Obstructions](evidence/twelve/obstructions.csv).

The next theoretical target is the supply of peaks immediately on the two sides of a newly activated shell. The shared threshold makes a potential failure precise. Neither the small number of late challenges nor the size of the completed walk proves the threshold at every future activation.

## Credits

Liam Welsh (lcww1), with OpenAI Codex. This builds on Josh Miller’s RRRLL formal model at `281f753996d91165139c4d9750fe4defdf0fe660`, the [reflected phase bridge](https://github.com/lcww1/turmite-lean/tree/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/llrrl) and questions from Tim McNamara’s [shifted-phase crossing research](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md). [Public predecessor](https://github.com/lcww1/turmite-lean/tree/0e7e54be7e522eab6f4281a2ee1067f14f071d10/studies/home-trips) · [Project licence](src/TURMITELEAN-LICENSE) · [Miller licence](src/MILLER-LICENSE) · [Notice](src/MILLER-NOTICE).
