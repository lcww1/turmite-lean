# LRRLL through three trillion moves and a return theorem for LLRRL

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Illustrated summary](VIEW.html) · [Proof and limitations](PROOF.md) · [Reproduction](REPRODUCE.md) · [Audit](audit.txt) · [Kernel replay](kernel.txt)

## LRRLL on the physical clock

Layer 23 first qualified on **move 2,815,979,917,351**, when the pre-turn face count reached 1,803,551. The word starts blank at (0,0) facing north. The face is (x + [S or W], y + [E or S]) in physical coordinates and its layer is the maximum absolute coordinate. Each physical read counts once. The strict threshold is 78,400r + 350 here, using the established factor of two for LRRLL.

The [three forecasts](https://github.com/lcww1/turmite-lean/blob/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/west-returns/forecast23.txt) were fixed before continuation. Errors below are observed minus predicted, with percentages taken relative to the exact forecast.

| Rate source | Predicted move | Signed error in moves | Error |
|---|---:|---:|---:|
| LRRLL | 2,817,197,409,115.996 | −1,217,491,764.996 | −0.0432164% |
| LLRRL | 2,817,317,695,722.672 | −1,337,778,371.672 | −0.0474841% |
| Other four pooled | 2,812,989,370,620.499 | +2,990,546,730.501 | +0.1063121% |

All three met the declared ±1% tolerance. The same-rule estimate was closest. The block began at 2,815,979,657,216 with 1,803,547 visits. The last sub-threshold read was at (−23,−8) east on 3. One move later the ant read (−23,−7) north on 2 and qualified. Both pre-turn faces were (−23,−7). The [independent block check](src/check23.py) recomputed all 1,048,576 moves and matched the complete endpoint. A separate [continuous CPU replay](evidence/continuous.txt) spanning 12,884,901,888 moves across three entire groups matched all three terminal boards, poses and every layer statistic, including the first qualifying time. Visit 1,803,552 came at move 2,815,992,335,083.

The continuation began at the published 1.5-trillion endpoint. A CPU chain and separate Metal replay matched on all 1,430,512 blocks in 202 groups. The move total, position, heading and all cell colours were checked. The crossing block replay is independent of the Metal implementation. The count entering the block is inherited from the chain. [Scalar replay](src/check23.py) · [Metal reports](evidence/lrrll/replay.txt) · [Final layers](evidence/lrrll/terminal.csv)

The [Golly 5.0 checks](evidence/golly.txt) matched the independently evolved endpoint grid and pose for every listed interval. These spot checks validate literal dynamics. They do not measure historical visits.

## The west strip

| Radius | First move at radius | Position and direction | LLRR groups | First different turn | First different position | Break |
|---:|---:|---|---:|---:|---:|---:|
| 51 | 2,066,138,084,813 | (-51, 30, W) | 25 | 98 | 99 | 102 |
| 52 | 2,543,768,542,675 | (-52, 31, W) | 26 | 102 | 103 | 106 |

Offsets begin at zero on arrival. Compare each record with its predecessor after translating by (−1,+1). A break is the first place a further four-turn group would require R but reads a blank and turns L. The [radius 51 forecast](https://github.com/lcww1/turmite-lean/blob/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/west-returns/evidence/next.txt) was public before this extension. The [radius 52 forecast](evidence/next.txt) was recorded locally during the run. Neither predicted a landing time.

The r=50 and 51 west columns went 918,765,847,138 and 477,630,457,758 intervening moves respectively without a read. There are 20 recorded transfers from radius 32, 15 untouched and 5 with one additional pass. [All transitions](evidence/survival.csv) · [Prediction for 53](evidence/next53.txt)

## LLRRL on the physical clock

The [proof](PROOF.md) converts a return-history question into a test on the board and read support. It explains why a completed flagged face with no outward switch requires two consecutive-site passages, and how to pay for the cases with a clear gap. It gives a new equivalent condition for logarithmic radius growth. **Proving that condition indefinitely remains open.**

* Across all prefixes of the first trillion moves, the largest observed ratio of flagged faces to crossing count was 6/51 = 2/17 at cut 0, move 324. Zero denominators were handled by integer inequality. The scan processed 4,746,529 retained moves, with 7,428,651 updates across cuts. A second implementation using 1,435,227 relevant moves reproduced all 37 cut maxima. The factor was fitted after the first scan.
* All 666 cut tests at the first 36 site records and 36 further tests at the one-trillion endpoint passed. We matched all 42,393 earlier per-site counts and the complete endpoint grid. [Record table](evidence/records.csv) · [All cuts](evidence/cuts.csv) · [Per-cut peaks](evidence/finite.csv)
* The five observed completed unopened examples all had a clear gap. The first and last intermediate switches were on the next inward ring and all ten were distinct. [Payments](evidence/payments.csv)
* With controls one column farther in, 198 starts suffice and are necessary to reproduce the original 108 exterior reads. The smallest count leaving a strictly positive signed total is 202. Both schedules supply 39 units of gross inner credit, the minimum in this model. Four additional silent starts can be repeated on successive pairs of rows. After n groups the joint net loss is 4n−3 with no change in the outer trace or gross credit. This is a controlled experiment. No free relocation is assumed in the blank-walk theorem.

## Next tests

The final site radius was 52. Layer 23 had 1,922,349 visits. Layer 24 had 1,026,687 of 1,881,951. The next same-rule estimate is move 5,499,098,556,814.297 for layer 24. See the [three frozen predictions](forecast24.txt). No run beyond three trillion is included.

For LLRRL, first separate flags where C or D switched from interrupted returns. Test whether a bounded number of such flags can share the same earlier inward crossing. Keep the 17V ≤ 2Y estimate fixed on any future extension. A violation there would disprove the fitted constant but would not settle growth.

## Credit

- [Josh Miller](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplied the RRRLL framework, site clock, weights, window inequality and diagonal arguments. [Licence](src/MILLER-LICENSE) · [Notice](src/MILLER-NOTICE).
- Tim McNamara developed shifted-phase arguments and studied [parallel crossings and continuity](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md) and [driven excess](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/DRIVEN_EXCESS.md). These motivated the local return and control tests.
- [Liam Welsh](https://github.com/lcww1/turmite-lean) supplied the literal walker, reflected bridge, existing layer and crossing studies and this follow-up. [Licence](src/TURMITELEAN-LICENSE).
