# Five phases, exterior weight and the west edge of LRRLL

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Interactive comparison](VIEW.html) · [Published starting point](https://github.com/lcww1/turmite-lean/tree/21eec0759860f9ed683337b86f35f7d0e1e9bf73/studies/layer-visits) · [Numerical checks](audit.txt) · [Lean replay](kernel.txt)

At equal exposure all five phases spend almost the same share of their time on the inner layers. The difference is in how far individual excursions travel. The strongest candidate for an all-time proof is now **LLRRL**. Its exterior credit covered demand at every tested time and every cut below its current radius for a trillion moves. That condition would be sufficient for logarithmic growth if proved at all future records. The experiments cannot settle it.

## Layer 21 qualified

At move **731,611,633,693**, LRRLL made its 1,646,751st pre-turn visit to layer 21. The ant was at (−22, 2) heading south, reading colour 3. Its attached face was (−21, 3). Move numbers begin at one. The time just before that read was 731,611,633,692.

| Published forecast | Predicted move, rounded | Observed minus predicted | Relative to prediction |
|---|---:|---:|---:|
| Transfer from LLRRL | 732,026,906,107 | −415,272,414 | −0.0567291% |
| LRRLL’s own rate | 731,605,884,208 | +5,749,485 | +0.0007859% |

Both passed the predeclared 1% tolerance. The own-rate forecast was about 72 times closer by absolute move error. The transfer had been closer for layer 20. We cannot pick a general winner from these two results. [Frozen forecast](https://github.com/lcww1/turmite-lean/blob/21eec0759860f9ed683337b86f35f7d0e1e9bf73/studies/layer-visits/transfer/next.txt) · [Block counts](evidence/lrrll/crossing.csv) · [Independent replay](src/check_forecast.py)

A CPU continuation from the published 377,957,122,048-move state reached exactly **750,000,000,000**. A separate Metal implementation matched all 1,419,231 blocks, including the final 248,832 moves. A scalar Python replay from time 731,611,398,144 counted visits 1,646,725 to 1,646,752 and matched the complete ending state. The earlier cumulative count comes from the monitored chain. The endpoint was (0, 4), north, with site radius 47. Layer 21 had 1,688,678 visits and layer 22 had 900,180 of the 1,725,151 required. Layers 1–21 already cover the quarter-layer test up to radius 84 if reached. This says nothing about when those radii will be reached.

The [next comparison](forecast22.txt) fixes three estimates at this endpoint. The four other phases pooled predict layer 22 at 1,436,271,604,132, the own rate at 1,437,338,365,660 and the LLRRL threshold transfer at 1,441,280,410,894. Use the same 1% tolerance for all three. No run beyond 750 billion is included.

## What transfers between phases

[Comparison plan](plan.txt) · [All pairs](evidence/pairwise.csv) · [Layer counts](evidence/layer_counts.csv) · [Window sensitivity](evidence/sensitivity.csv)

Each rule ran from the blank start for **274,877,906,944 = 2³⁸** physical moves. We compared the pre-turn counts at each individual face and after grouping them by layer, without fitting a time shift, rotating the axes or truncating tails. The distances below are maxima over the ten pairs. Total variation is half the sum of absolute differences in visit frequencies. At one layer, spread is the largest count divided by the smallest, minus one. We leave the ratio blank for a zero minimum.

| Interval | Face distance | Layer distance | Worst spread in layers 0–12 |
|---|---:|---:|---:|
| First 2²⁸ | 0.063917% | 0.037188% | 0.64388% |
| First 2³⁴ | 0.006695% | 0.003266% | 0.07738% |
| First 2³⁸ | 0.001664% | 0.000800% | 0.05032% |
| Final 2³⁷ alone | 0.001950% | 0.000930% | 0.04731% |

The planned 1% inner-layer test passed for the full interval and the final half. The trend is not monotone. The inner spread exceeded 1% at 2²⁹. For the full exposure the most distant pair on both measures was LRRLL and RLLLR. Across 64 disjoint windows of 2³² moves the median worst face distance between phases was 0.012489%. The counterpart between adjacent windows of the same phase was 0.012431% over 63 comparisons. The two layer distances were 0.005836% and 0.005803%. The differences are of similar size. The windows and phases are deterministic and two phases had already been run. These comparisons provide no independence or asymptotic guarantee.

| Word | Max site radius | Longest completed absence from home | Layer 30 visits | Passing cuts at last record |
|---|---:|---:|---:|---:|
| LLLRR | 34 | 668 | 1,777 | 34/34 |
| LLRRL | 34 | 644 | 1,953 | 34/34 |
| LRRLL | 45 | 1,224 | 2,792 | 24/45 |
| RRLLL | 38 | 1,892 | 3,830 | 21/38 |
| RLLLR | 37 | 1,048 | 2,630 | 25/37 |

The cumulative layer spread first exceeded 1% at layer 23 (1.106%). In the final half the first such layer was 22. A follow-up check omitted the same 2³²-move window from each rule, cycling through all 64 choices. The first exceedance was at layer 23 in 59 cases and layer 24 in five. **Layer 26** was the first individual layer over 1% in every omission. Layer 30 retained at least 73.10% spread. Only LRRLL reached face layer 40, in five separate windows. Rare excursions make very little difference to total variation. These observations do not establish a phase-independent limiting distribution or a permanent boundary at 23.

A second exploratory test used the LLLRR profile at 2³⁶ as a template for every phase's last 2³⁷ moves. The worst inner-layer error was 0.04551% or less. [Template results](evidence/template.csv)

## Two site records on the same trip

| Arrival | Move | Landing | Heading |
|---|---:|---|---|
| R = 45 | 193,632,821,369 | (−45, 24) | W |
| R = 46 | 748,138,018,115 | (−46, 25) | W |
| R = 47 | 748,138,019,241 | (−47, 26) | W |

After 554,505,196,746 moves without a new radius, the next two records were only **1,126 moves apart**. They fell between home-face visits on moves 748,138,017,568 and 748,138,020,069. The 2,500 intervening moves formed the longest completed absence from home through 750 billion. They touched 1,310 sites and consumed a net 1,265 weight units. Between landings the path never went inside face layer 25. It stayed outside layer 21 for 2,204 moves across the pair. [Full excursion](evidence/lrrll/double.csv) · [Block replay](src/double.py)

Offset zero is the next pre-turn state on each landing site. Translate the first position by (−1,+1). The colours and turns agree at offsets 0–81. At offset 82 the poses still align, but the first pass reads 0 at (−45, −16) and turns left. The second reads 1 at (−46, −15) and turns right. The first pass had written that 1 on move **748,138,018,196**, at its offset 80. The first unequal translated positions occur at offset 83. The repeated part is finite.

### Why four turns are added at each successive landing

[West.lean](src/West.lean) · [All 16 record boards tested](evidence/west.csv) · [Board checker](src/west.py)

At each radius r from 32 to 47 the new westward landing was (−r, r−21). Put n = r−26. The outer column is blank. In the next column inward, the first 2n cells below the landing row all read 1 or 2, both right turns. The next cell is zero. Two left turns on the edge and two right turns inside move the ant two rows south, still heading west. This repeats n times. The next two left turns bring the ant to the inner zero. The first departure from the repeated LLRR pattern is a left turn at offset 4n+2. The number of matching turns for the 15 adjacent pairs increases from 26 to 82. Earlier colours can differ without changing a turn.

Lean proves the two-column rule for arbitrary strip length on the literal walker. **prepares** proves that immediately after the last two edge turns, the outer column has 2n+2 consecutive ones followed by a zero. That is the inner column needed one step west and one row north for n+1 groups. The theorem assumes the landing and the stated colours. A separate numerical check supplies those hypotheses on the record boards. It does not show that the ant will return to the next landing or preserve the strip indefinitely.

**Frozen test for R = 48.** At 750 billion the actual column x = −47 still has 44 ones from y = 26 through −17 and zero at −18. Predict (−48, 27) west, then 22 LLRR groups and two more left turns, with the first departure from LLRR at offset 90. Relative to R = 47 the first different turn should be at offset 86 and the first different translated position at 87. Check the landing, the column and the turns separately. In particular the arrival can change a 1 to a 2 and keep its right turn. No arrival time is predicted.

## A condition for logarithmic growth

[Outflow](src/Outflow.lean) · [PhaseFlow](src/PhaseFlow.lean) · [ReverseFlow](src/ReverseFlow.lean) · [Cut data](evidence/cuts.csv) · [Counts by record](evidence/density.csv)

Use one north-facing ant, x east and y north. Read the old colour, turn, increment modulo five and advance. R is the largest Chebyshev site radius through the landing. The face label is the upper-right corner of the face on the left of the incoming heading. Add (0,0), (0,1), (1,1), (1,0) to the site for N, E, S, W respectively. The home face is (0,0). A face layer is its maximum absolute coordinate. A site's ring is max(|x|, |x+1|, |y|, |y+1|). The two accessible incident faces realise the two extremes of each coordinate. Their larger layer is the site's ring.

For phases p = 0,…,4 in table order use weights w = (0,2,4,6,3). A site with colour c has weight w[(p+c) mod 5]. Write H_d for time at face layers at least d. For cut d let D_d be the initial weight minus the final weight on the sites read whose ring exceeds d. Let F_d count reads on such sites from a face at layer d. All other reads on these sites are from outside. In **any interval** of any of the five uniform-start walks, the local turn bound and the exact change in weight give

    2 H_(d+1) ≤ 98 F_d + 49 D_d + 700.

One additive constant covers every excursion in the interval. For a prefix of length T call a cut passing if 49 D_d ≤ H_(d+1). Since F_d ≤ H_d − H_(d+1), a passing cut gives 99 H_(d+1) ≤ 98 H_d + 700. At any other cut H cannot increase. If G of the R cuts 0 ≤ d < R pass, Lean proves G ≤ log(T)/log(99/98) + 702 for T ≥ 1.

**flow_iff** proves R(T) = Θ(log T) for a given phase exactly when some fixed natural numbers k and b give R ≤ kG+b at every first radius record. For the reverse direction, a failed cut bounds T by 20,000,000 (R+1)² (28/3)^(d+1) using the diagonal bound and the finite stock of weight. Thus logarithmic growth eventually forces a positive proportion of inner cuts to pass. The existence of such constants for the shifted phases remains open.

The common-exposure sample has 188 record boards and 3,669 cuts. For R ≥ 30 at least 40% passed at each sampled record. That is a retrospective minimum. Separately, LRRLL passed 28 of 46 and 28 of 47 cuts at the new records. The first 25 cuts passed at each. [Additional cuts](evidence/extension-cuts.csv)

## LLRRL throughout the first trillion moves

[Block summaries](evidence/deficit/summary.csv) · [CPU refinements](evidence/deficit/refined.csv) · [Metal and CPU code](src/deficit.mm) · [Independent first block](src/deficit.py)

For LLRRL a colour 4 costs two units and colours 1, 2, 3 supply 2, 4, 1 respectively. For every positive T through 10¹² and **every d < R(T)** the computed exterior demand was at most the exterior credit. The maximum signed deficit was zero, first attained on move 534 at d = 4, R = 5. For 2d < R it was at most −2, attained at the first move. The earlier sufficient condition therefore needs no inward allowance or unpaid budget in this range. This concerns totals with unrestricted angular distance. It is compatible with the earlier local two-hop failure at R = 34.

For each 262,144-move block and each ring, Metal accumulates the net change in signed loss (+3 on a right turn, −2 on a left) and its greatest prefix increase, including zero. For any cut the starting loss plus the sum of these increases over exterior rings bounds every prefix, even if their maxima occur at different times. Testing up to the ending radius covers all cuts required earlier. We keep ring R+1 in the sum because ordinary states can include reads there. All 3,814,698 blocks matched the CPU poses and entire boards. The last block has 69,632 moves. The CPU also checked the first block in each of 26 chunks move by move and compared the ring maxima. Only the very first block left room for a positive outer deficit. A Python replay from blank checks every cut there, verifies the upper bound of 78 and finds a true maximum of zero. The offline checker reviews the other blocks via their summaries. A complete independent reproduction needs the full pass.

The next mathematical question is whether a first positive loss can be ruled out at records, or even at every time. One specific target is a right turn increasing a previously nonpositive exterior total by three. Only preceding margins of 0, 1 or 2 units can cross zero at a fixed cut. A proof must also handle newly admitted cuts at a radius change. For LRRLL the immediate question is how the prepared west column survives until the next arrival.

## Verification and scope

- Run `python3 -B src/verify.py` from the unpacked Study directory with assertions enabled. It checks the manifest if present, three short replays, the planned forecasts, face totals, scalar controls and nine reconstructed tables. It uses temporary copies. Run `python3 -B src/view.py` to regenerate the self-contained viewer.
- Run `python3 -B src/rebuild.py` with Git and Lean/Elan available to obtain the pinned dependencies and run the kernel checks. We used clean pinned local checkouts and the previously built Miller dependencies with Lean 4.37.0. A fresh local build and kernel replay checked all 22 new axiom reports. They use only propext, Classical.choice and Quot.sound. Computed board data are independent numerical evidence.
- The original five-way comparison reused the 2¹⁸-move CPU blocks for phases 1 and 2 and generated fresh 2²¹-move blocks for 0, 3 and 4. Metal recomputed all five histograms and checked all 2,490,368 complete block states. Scalar C++ agreed through 2³⁰ for each rule. The 128-wide fresh path matched all five at 2²⁸. Record boards for 1 and 2 come from the linked study through the common horizon. All earlier boards through 2³⁴ were compared with the preceding release.
- For a full Apple Silicon replay with Xcode command-line tools, Metal, macmon and about 40 GiB free, use `bash src/replay.sh /absolute/path/to/studies/layer-visits /new/run/path`. The arguments are the pinned public study and a fresh destination. This wrapper regenerates all five CPU chains at width 128 and the extension. The full runs used the component stages. For the separate trillion-move deficit pass, use the 26 block files generated by the published layer-visits replay, following [the instructions](REPLAY.md). Follow local job storage policy on the M5.
- The raw checkpoint chains stay outside this package. Two reporting errors concerned the final file copy for LRRLL and a shell command after the first LLRRL pass. We copied the verified final state and regenerated its report, then repeated the full deficit pass with the corrected script and compared both sets of summaries. A transient read error on a Lean dependency during an intermediate check cleared on the full rebuild.

## Attribution

- [Josh Miller's Wander proof](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) provides the RRRLL model, diagonal comparison, phase weights, site clock, parity machinery and local window bound. [MIT licence](src/MILLER-LICENSE) · [Miller's AI provenance notice](src/MILLER-NOTICE)
- [Tim McNamara's shifted starts and proof notes](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/PROOF.md) give the uniform parity observation, expanding-ball and matching arguments, and bounded unpaid extension.
- [Liam Welsh's Lean walker and record-board method](https://github.com/lcww1/turmite-lean/tree/ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513/studies/llrrl) and the linked five-phase study supply the conventions, reflection, layer bound and capped allocation. [Licence](src/TURMITELEAN-LICENSE). No claim of priority is made.
