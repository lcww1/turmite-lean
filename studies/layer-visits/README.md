# Layer visits, home excursions and unmatched demand

**Liam Welsh (lcww1) · 28 December 2026 · Prepared with OpenAI Codex**

[Explore first arrivals](VIEW.html) · [Published starting point](https://github.com/lcww1/turmite-lean/tree/ae3d984c256e2f212a5f98f4f8d6cce6f4e8f7fe/studies/llrrl-layers) · [Kernel replay](kernel.txt) · [Numerical checks](audit.txt)

## What changed

**The one-layer condition characterises logarithmic growth for these five starts.** Our earlier result gave one implication. Lean now checks the converse as well. We still need to prove the condition for a shifted start. No finite trajectory, however long, settles that question.

The [separate 167-word theorem list](https://github.com/lcww1/turmite-lean/blob/400fdcfff057d85e3ca6ca031f86b5779fee4ffd/studies/logarithmic/theorems.csv) includes the unshifted LLLRR control. Neither LLRRL nor LRRLL appears in that list. The [infinite family for finite seeds](../delayed/) also leaves both of those shifts open. Rotation changes the starting phase on the whole infinite background.

The most useful empirical distinction is between waiting *inside* a layer and travelling *outside* it. At LRRLL layer 12, the longest completed inside wait was 156,961 moves. The longest outside trip lasted 1,116 moves. During that long inside wait the walk visited the home face 34,856 times. The outward record trip was short enough to replay from a single small board.

## Finite results

| Rule and endpoint | Site radius reached | Last quarter miss | Consecutive ready layers at endpoint | Quarter tests already covered if reached |
|---|---:|---:|---|---:|
| LLRRL at 1,000,000,000,000 | 36 | 17 | 1–22 | through R = 88 |
| LRRLL at 274,877,906,944 | 45 | 29 | 1–19 | through R = 76 |
| LRRLL forecast extension at 377,957,122,048 | 45 | 29 | 1–20 | through R = 80 |

**The main-run gains in the quarter test were predictable from the earlier data.** Before this run LRRLL had 15 ready layers at 2³⁴, enough through radius 60. LLRRL had 20 at 2³⁸, enough through 80. We checked all the new records, but counting them as independent confirmations would overstate the evidence. In each new record the quarter layer gave the highest visit-to-threshold ratio between a quarter and half the radius. The stronger two-fifths test passed for LRRLL from radii 32 to 45. That fraction was chosen retrospectively.

### LRRLL and the home face

At R = 28 the selected layer was 7. At R = 29, on move 62,292,278, the test moved out to layer 8. It had 469,537 visits and needed 627,551. It qualified at move 83,321,763. At R = 30, on move 84,588,784, its count was 637,003. No alternative between a quarter and half rescued R = 29.

Only records 7 and 8 shared a single absence from the home face. Record 45 arrived at (−45,24) on move 193,632,821,369. Layer 12 had already qualified on move 1,487,337,719. The enclosing absence from home lasted 1,224 moves, touched 897 sites and consumed 607 units of weight. It contained the longest completed outward gap for every tested layer 0 to 15 in the main run. The longest inward gap at layer 12 included 34,856 home-face visits. From R = 35 through 45 even the conservative maximum-gap test alone sufficed. [Side-by-side data](lrrll/witness.csv) · [Excursions](lrrll/excursions.csv)

### A prospective test across phases

The inner-layer visit rates in the two main runs were close. We used the LLRRL time of the 784,351st visit to layer 20 and multiplied it by 1,568,351 / 784,351 to predict the corresponding LRRLL threshold. We saved the [plan](transfer/plan.txt) locally before simulating the next 103,079,215,104 LRRLL moves. This is an internal forecast on one deterministic trajectory.

| Forecast | Predicted move, rounded | Actual minus prediction, relative to forecast |
|---|---:|---:|
| Transferred from LLRRL | 371,608,104,912 | −0.009108% |
| Constant LRRLL rate at 2³⁸ | 371,092,036,148 | +0.129947% |

**Actual move 371,574,259,805** began at (−20,12), heading north. Both forecasts passed the 1% tolerance. A Python replay from the [saved block](transfer/crossing-start.bin) checks the qualifying visit and the complete endpoint using the [starting count](transfer/crossing.csv). CPU and Metal agreed across all 393,216 fresh blocks. This agreement does not establish a common limiting distribution.

### LLRRL allocation

The two new site records were R = 35 on move 296,981,238,985 at (−35,8) and R = 36 on move 407,214,860,820 at (0,−36). None of the 342 inner-half cuts had a nonnegative score. The capped two-hop allocation missed only at R = 34, with two unpaid units from one site. Three hops paid every record. Two hops with one ring of inward allowance also paid every record. The uncapped outward-only rule failed at radii 17, 19 and 34. Unrestricted two-hop matching had no failures, consistent with McNamara's direction-free approach. These checks concern record boards only. The maximum-gap test sufficed from radius 27 through 36.

## Where to go next

1. Prioritise a bound on **outward excursions** using the weight consumed between visits. The large measured waits occurred inside, where repeated home visits can restore weight. Discharging a fixed amount per trip still allows an arbitrarily long sequence of trips. A proof must constrain the replenishment or the available sites as the record advances.
2. [Next prospective test](transfer/next.txt) predicts LRRLL layer 21 at move 732,026,906,107. Compare against 731,605,884,208 from the rule's own rate. Record both errors. For now this is a prediction only.
3. For LLRRL target the total deficit for a fixed inward allowance. A lone missed two-hop allocation cannot by itself refute the logarithmic criterion.

## Definitions

Use the atlas blank start, one north-facing ant, x east and y north. The head reads the old colour, turns, increments the colour modulo five and advances one site. Move t starts at time t−1. R(T) is the largest Chebyshev site radius up to and including landing T. A record is a first arrival at a new radius. Our first positive record is at T = 1.

The attached face is on the left of the incoming heading. Use its upper-right corner as its label. For headings N, E, S, W add respectively (0,0), (0,1), (1,1), (1,0) to the current site. Home means face label (0,0), which is different from the origin site. The maximum absolute component of the label is its layer. B(r,T) is the number of pre-turn visits to layer r in moves 1 through T. We use Miller's reflected coordinates in Lean. In that convention the face is on the right.

The five rules LLLRR, LLRRL, LRRLL, RRLLL, RLLLR correspond to uniform phases 0 through 4 of Miller's RRRLL. The respective initial weights w are 0, 2, 4, 6, 3. A layer is **ready** when B(r,T) > 19,600 w r + 350. The quarter test takes r = ⌈R/4⌉. Site radius, face layer and the ring of a site incident to two faces are distinct quantities.

## Lean results

### Why finding one layer is enough, and necessary

For each phase the following three statements are equivalent.

1. R(T) has order log T.
2. There exist fixed k and b such that at every first record R > b there is some ready layer r with R ≤ kr.
3. For some fixed positive integer k and cutoff b, at **every time** with R > b, every layer 1 through ⌈R/k⌉ is ready.

The constants can differ. The theorem does not prescribe k = 4. The previously published upper bound on B proves 2 implies 1 together with Miller's lower bound. Statement 3 directly gives 2. Here is the new direction.

- [Exterior](src/Exterior.lean) uses Miller's window estimate to bound the time H spent at distance at least r by 50 B plus a cost bounded in terms of the observed area.
- [Diagonals](src/Diagonals.lean) and [Lower](src/Lower.lean) compare visits to neighbouring diagonal levels, stopping the comparison at a chosen layer. Summing the resulting geometric bound gives, for every positive r and every T,

      T ≤ (10/3) (28/3)^r [50 B(r,T) + 98 w (R+1)² + 350 + 8(R+1)].

- [Thin](src/Thin.lean) shows that a missed test with 1 ≤ r ≤ R requires T ≤ 20,000,000 (R+1)² (28/3)^r. This is an unconditional but conservative bound.
- [Equivalent](src/Equivalent.lean) shows that if eventually R ≤ A log T, any integer k > A log(28/3) works in statement 3. A persistent miss at those distances would contradict the preceding inequality. In particular A < 4/log(28/3) suffices for the quarter test. Establishing such an A is open for LRRLL and LLRRL.

### Waiting times and weight

[Gaps](src/Gaps.lean) proves that qualifying is permanent. If the ready layers include 1 through m, every subsequent quarter test with 1 ≤ R ≤ 4m is already covered. A second test uses the shortest G such that every G consecutive pre-turn instants in the prefix contain a visit to r. Compute G as the maximum of the first visit, the largest difference between consecutive visit numbers, and T + 1 minus the last visit. Use T + 1 if the layer is unvisited. Lean proves that (19,600 w r + 351) G ≤ T suffices. Failure of this test is inconclusive.

[Energy](src/Energy.lean) retains the ending weights in Josh Miller's site clock and propagates the required parity through an arbitrary restart. In any interval of n moves of any of the five walks, let h count visits to the home face and let D be starting weight minus ending weight summed over the distinct sites read there. Lean proves

    2n ≤ 100 h + 49 D + 700.

Thus a home-free interval longer than 350 moves must consume net weight. If it touches s distinct sites its length is at most 147 s + 350. This finite relation works on the shifted infinite background. It leaves open how many fresh sites a long excursion can consume.

### How much of the allocation may fail

[Budget](src/Budget.lean) and [Relaxed](src/Relaxed.lean) address LLRRL. Colour 4 demands two units. Colours 1, 2, 3 respectively supply 2, 4, 1. The ring of (x,y) is max(|x|,|x+1|,|y|,|y+1|). For each required cut 2(d+h) < R, demand beyond ring d+h may exceed credit beyond d by at most M. One way to certify this is a single partial allocation with at most M unpaid units and no reused supply. For a payment from y to x require

    ring(y) + h ≥ min(ring(x), ⌈R/2⌉).

Here h is a fixed radial allowance. There is no limit on angular distance in the theorem. Hops in the experiment count links between sites sharing an accessible face. In particular a one-ring allowance is different from adding a hop.

At one record the contraction gives

    2R ≤ 4(h+1) (log T / log(50/49) + 1) + 49 M + 704.

For fixed positive integer k and constant b, it suffices at every record that 49 k M + R ≤ 2 k R + b. Thus any fixed budget works, as does a linear budget with slope strictly below 2/49 and a fixed additive constant. The conclusion is logarithmic order, exclusion of a nonzero-drift highway and the atlas DeepRead property. This sharpens the earlier sufficient slope 1/99 at h = 0. Tim McNamara had already explained the bounded deficit argument. The extension here combines an enlarged radial cut, a subcritical linear budget and explicit Lean proofs. We have no all-record bound on the deficit.

## Checks and reproduction

At one trillion moves LLRRL was at (−4,−2), heading south. All 3,814,698 CPU blocks matched the Metal replay. The LRRLL main run matched across 1,048,576 blocks and the extended run ended at (0,−2), heading south.

The main tables include exact first-record boards, positions, headings, layer histograms, first threshold times and visit gaps. [Plan](plan.txt) · [LLRRL](llrrl/records.csv) · [LRRLL](lrrll/records.csv) · [Metal replay log](replay.txt) · [Matching certificates](matching/matching.csv) · [Excursion witnesses](lrrll/witness.csv)

- On the M5 Pro, scalar CPU checkpoints supplied the start of every 262,144-move block. An Apple Metal program applied the literal rules and compared the entire board, position and heading against the next CPU state. Blocks with records or qualifying visits were refined on CPU. The final LLRRL block contains 69,632 moves. Raw chains remain in the working directories. Compact endpoint boards are included here. The main CPU run reused the validated LLRRL chain through 2³⁸. The reproduction wrapper regenerates that prefix.
- For the LRRLL main run a second GPU pass split completed absences by side for layers 0 to 15. Its maxima agree with the original pass. Each saved witness begins just before the earlier bracketing visit. The Python check replays both bracketing visits and the intervening moves. Separately we reversed each first-record board to the last home face, then replayed it through the record to the next home face. Visits in the CSV files use one-based move numbers. A gap of g between visits contains g−1 absent moves.
- The assignment verifier uses the distances between incident face labels, independently of the search's neighbour expansion. It checks every paid slot and, for each shortage, checks a deficient set with matching shortfall. The test covers all four direction choices and hop limits 1 through 3.
- The trajectory data are external to Lean. We rebuilt the bridge and the new modules against the pinned upstream proofs, with a previously replayed Miller checkout, then ran the kernel checker. All 30 new axiom reports contain only propext, Classical.choice and Quot.sound. The package includes the scripts and check output. The 1,048,576-move smoke test exercised the packaged replay wrapper on both words. The full study used the individual stages.

From this directory, Python 3.10 or newer suffices for the offline checks. The optional Lean rebuild needs Git, elan, network access and space for Mathlib. The long trajectory rerun needs Apple Silicon, clang++, Metal, macmon and around 55 GiB of free space. Use fresh directories. On the M5, launch through the installed turmite-job wrapper.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B src/verify.py .
python3 -B src/rebuild.py
bash src/replay.sh NEW_SMOKE --smoke
bash src/replay.sh NEW_FULL
```

An optional second argument to verify.py is the directory studies/llrrl-layers at the published starting commit. This enables comparison against the published boards and visit counts. Download VIEW.html to use the self-contained explorer. Its records stop at the main run endpoints.

## Attribution

- [Josh Miller's Wander proof](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660) provides the RRRLL model, diagonal comparison, phase weights, site clock, parity machinery and local window bound. [MIT licence](src/MILLER-LICENSE) · [Miller's AI provenance notice](src/MILLER-NOTICE)
- [Tim McNamara's shifted starts and proof notes](https://github.com/timClicks/turmite-autoresearch/blob/5bb9d76c815394e5b94321d708c6b95d2f9eec30/experiments/active/2026-12-rrrll-shifts/PROOF.md) give the uniform parity observation, expanding-ball and matching arguments, and bounded unpaid extension.
- [Liam Welsh's Lean walker and record-board method](https://github.com/lcww1/turmite-lean/tree/ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513/studies/llrrl) and the linked five-phase study supply the conventions, reflection, layer bound and capped allocation. [Licence](src/TURMITELEAN-LICENSE). No claim of priority is made.
