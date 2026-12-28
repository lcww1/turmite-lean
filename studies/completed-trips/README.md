# Two shifted walks on the physical clock

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Interactive comparison](VIEW.html) · [Proof and open step](PROOF.md) · [Reproduction](REPRODUCE.md) · [Audit](audit.txt) · [Kernel results](kernel.txt)

## LLRRL and completed returns

At each boundary, group the exterior sites by their farther face. Take the first site of each face to switch, on read three. Can we assign each face a different trip that leaves across that boundary and returns strictly between reads one and three?

Through **1.5 trillion moves** the answer is yes. The original assignments were frozen at one trillion moves. We kept them all, added 2,646, and checked the 90,422 separate switch times in the resulting certificate. This is a statement about time intervals. It does not suggest the assigned trip must reach that face.

| Literal LLRRL | At 1 trillion | At 1.5 trillion |
|---|---:|---:|
| Read sites | 4,227 | 4,399 |
| Rings with claims | 34 | 35 |
| Face assignments summed across rings | 42,565 | 45,211 |
| Missing assignments | 0 | 0 |
| Missing if the start is postponed until after read two | 1,386 | 1,747 |
| Most crowded block | 8 in 9 | 8 in 9 |

The eight-in-nine block is visible by move 114. The kernel checks a valid assignment and the failure when starting after the second read. The largest ratio over all blocks through both endpoints is independently checked in [density.py](src/density.py). The ratio was observed in the first analysis. The prespecified test on fresh data required that all faces fit.

The new [ring-34 example](evidence/test/tight.csv) is especially instructive. Sites (5,−36) and (7,−36) were first read on trip 170, next on 173, and first switched on 174. Either could be assigned any of trips 171 to 173. We used 171 and 172. Four distinct places for the two faces would be impossible. The assigned trips began at (−34,−2) and (33,11), on distant parts of the ring.

The old 17V ≤ 2Y colour bound also held in the fresh segment. The direct check used 1,847,282 exterior events and 10,417 evaluations on the seven unsaturated rings. On the other 30, even the final number of possible owners was small enough compared with the initial switch count. The CPU and GPU agreed on all 29,803 new block endpoints and ring totals. [Frozen test](evidence/holdout.txt) · [Original intervals](evidence/limits.csv) · [Later intervals](evidence/test/limits.csv) · [Colour check](evidence/test/flags.csv) · [Metal](evidence/test/metal.txt)

**What Lean proves.** Each face has at most two sites that it owns. Its cost is at most four. Each assigned completed trip contributes two distinct switches. The resulting bound S ≤ 2Y implies 70 C_(d+1) ≤ 69 C_d + 140. The [growth theorem](src/TripStrict.lean) needs success on only a fixed positive fraction of the boundaries at each first-radius record, up to an additive constant. No proof that such a fraction persists indefinitely is claimed.

A separate site-by-site experiment shows the cost of restricting which trips are eligible. Allowing the complete interval from first to fourth read requires two places per trip, or one plus two spare places per ring. Insisting on actual contact at one of those four reads requires six in the worst ring. Restricting to the first two switches requires nineteen. These are exact finite worst cases. The more economical face scheme uses different eligibility windows. [Capacities](evidence/test/capacities.csv) · [Two kinds of collision](evidence/shared.csv)

## LRRLL at six trillion moves

Layer 24 qualified at **5,502,930,142,979** on visit **1,881,951**. The pre-turn site was (−9,23), facing south on old colour 4. The face was (−8,24). Adjacent visits occurred one move before and after on that same face.

| Frozen source | Forecast, rounded | Observed minus forecast, rounded | Relative error |
|---|---:|---:|---:|
| LRRLL at three trillion | 5,499,098,556,814 | +3,831,586,165 | +0.0696766% |
| LLRRL at one trillion | 5,501,332,982,548 | +1,597,160,431 | +0.0290322% |
| Pooled other four phases | 5,498,919,755,950 | +4,010,387,029 | +0.0729305% |

All three [frozen estimates](evidence/lrrll/forecast.txt) were inside the ±1% comparison band. The single other phase was closest on this layer. This one comparison is insufficient to rank the estimators generally. Independent scalar replay followed all 1,048,576 moves in the threshold block and matched the endpoint and the count. A continuous 12,884,901,888-move replay from the earlier checkpoint matched all three group ends. The initial count is inherited from the full chain. [Threshold](evidence/lrrll/crossing.csv) · [Long bracket](evidence/continuous.txt) · [End state](evidence/lrrll/terminal.csv)

Radius 53 had not arrived by six trillion moves. The monitor saw no reads at x ≤ −47 throughout the extension. The west strip at x = −52 still has 54 ones from y = 31 down to −22, bounded by zeros. The [radius-53 forecast](https://github.com/lcww1/turmite-lean/blob/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/return-costs/evidence/next53.txt) remains untested. It predicts (−53,32,W), 27 LLRR groups then LLL, a turn difference at 106, the first different position at 107 and the break at 110. It makes no timing claim.

The CPU continuation and Metal replay matched 2,861,023 blocks in 699 groups. Layer 24 ended with 2,051,625 visits. Layer 25 had 1,095,147 of 1,960,351. Its next same-rule projection is move 10,740,207,478,996. [Prospective estimates](forecast25.txt) · [GPU reports](evidence/lrrll/replay.txt) · [Independent Golly checks](evidence/golly.txt)

## Where to look next

The smallest informative cases are the eight faces on the home boundary, and the two new ring-34 faces. Investigate what constrains simultaneous first reads and first switches inside the same short run of trips. The shortest violation of the assignment rule must satisfy three precise conditions in [the proof note](PROOF.md). A targeted search can look for those conditions before another long extension.

## Attribution

Josh Miller’s [RRRLL work](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) supplies the transferred clock, geometric estimates and Lean framework. [Licence](src/MILLER-LICENSE) · [Notice](src/MILLER-NOTICE). Tim McNamara’s [shifted-phase and paired-crossing research](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/CONTINUITY.md) motivated the question of how to account for returns. Liam Welsh (lcww1) supplied the literal walkers, reflection, previous [return study](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/return-costs) and the new tests and proofs. [Licence](src/TURMITELEAN-LICENSE)
