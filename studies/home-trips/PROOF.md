# Which home trips are enough?

**Liam Welsh (lcww1) · December 2026 · Prepared with OpenAI Codex**

Both global claims are open. We prove a sufficient test on three consecutive heights, verify the first three instances of each test for every future time, and prove counterexamples to the corresponding two-height tests. A separate theorem shows what would happen if home returns were ever to cease.

## Geometry and clock

Use literal LLRRL from blank at (0,0), initially facing north, x east and y north. Move i reads the site at time i−1, turns on the old colour, advances the colour modulo five and moves. Time t means t completed moves. The current face is (x + [S or W], y + [E or S]). Its height is its maximum absolute coordinate. A right turn changes face. Each site is shared by two faces with even coordinate sum, one level apart. Its shell r is the height of its farther face, called the owner.

Josh Miller’s RRRLL convention reflects the site to (−x,−y) and shifts the colour to (1+c) mod 5. We work with his uniform phase-one start. The earlier [phase-one study](https://github.com/lcww1/turmite-lean/tree/79ce03a8a623b609d3919b1468cee03a8a09990c/studies/llrrl) explains why his finite-start upper bound alone cannot settle this case. We use his proved local and lower estimates through that bridge. The attribution and licences are retained in src.

For each owner, use its earliest owned site to reach three reads. This is its first switch. Once selected, the representative never changes. Use F(k) for the number of such owners of shells strictly greater than k. A home trip starts when the face leaves (0,0). M(k) counts distinct home trips that reached height at least k and have a **strictly smaller trip number** than the current one. We exclude the latest trip even when the ant has just come home. In Lean d = k−1, so F(k) counts leaders d and M(k) counts reached d.

## Claims under test

| Claim, for k ≥ 1 | Meaning | Formal statement |
|---|---|---|
| F(k) ≤ M(k) + 2 | Exact depth, two extra faces | [Allow 2 d t](src/Allowance.lean) |
| 2 F(k+1) ≤ M(k) | One level nearer home, two trips per face | [Enough d t](src/Heights.lean) |

These compare totals. They permit trips before a particular owner’s first read. A stricter test assigns one home trip after read one and before read three to each owner. [SixFaces](src/SixFaces.lean) proves that assigning a distinct trip reaching height r−1 fails at move 288. Six owners in shell 3 have the same endpoints, trips 11 and 26. Only trips 12, 21, 22, 24 and 25 reach height two in between. This obstruction persists forever. Even after dropping individual time windows, at move 328 there are ten faces versus eight trips at k=2. Lean proves that two is the smallest possible constant allowance there. Neither counterexample defeats the two claims above.

The [older per-cut assignment](https://github.com/lcww1/turmite-lean/tree/79ce03a8a623b609d3919b1468cee03a8a09990c/studies/completed-trips) lets each boundary choose a different trip. Its success is compatible with failure of one common home assignment. [HomePlan](src/HomePlan.lean) and [DepthBudget](src/DepthBudget.lean) also show why a fixed amount of depth tolerance and fixed trip capacity would still suffice.

## A reduction to three consecutive heights

Take k ≥ 1. Count only earlier home trips with peak height exactly k, k+1 or k+2. This is E = M(k) − M(k+3). Each trip contributes at most once, regardless of how often it crosses the same height.

* A. Charge one for each owner in shells k+1 to k+3. Demand must be at most E, with two extra places only when k = 2.
* B. Charge two for each owner in shells k+2 to k+4. Demand must be at most E.

Apply a test at k, k+3, k+6 and so on. Distinct terms refer to disjoint sets of peak heights and disjoint sets of shells. The inequalities telescope, and the two spare places can be used at most once. At any finite time, eventually the owner set is empty. [Bands](src/Bands.lean) proves both implications. The converse is not assumed.

Why three? [TwoFail](src/TwoFail.lean) checks the failures of both analogous width-two conditions in the kernel. At move 1,634, for A starting at 3, demand is 24 and supply 23. At move 1,517, for B starting at 2, demand is 40 and supply 39. These are counterexamples to narrower sufficient conditions. They leave open whether three always works.

### A permanent stopping rule

A face of height r lies on one of four half-open sides of the square. Parity allows r positions on each side. A band thus has at most 12k+24 owners for A, or 12k+36 for B. A trip in E cannot later acquire a higher peak because it already has a successor. [Saturation](src/Saturation.lean) proves that once E reaches 12k+24 (less two at k=2) or 24k+72 respectively, that band is safe forever. Before that threshold, only a new representative in the band could cause a first failure. [Exposure](src/Exposure.lean) proves this restriction.

### Infinite time, fixed bands

The following proofs start on the blank lattice. They divide the finite initial segment into intervals. For each interval, supply at its start covers demand at its end. The final checkpoint covers even the largest possible future demand. These are sufficient checkpoint times, which can be later than the first actual saturation.

| k | A certified from move zero, last checkpoint | B certified from move zero, last checkpoint |
|---|---:|---:|
| 1 | [463](src/Inner.lean) | [2,059](src/Offset.lean) |
| 2 | [1,445](src/Second.lean) | [5,030](src/ShiftTwo.lean) |
| 3 | [3,536](src/Third.lean) | [12,195](src/ShiftThree.lean) |

[Fast](src/Fast.lean) proves the equivalence of a sparse evaluator to the original infinite-lattice walk. [BandWitness](src/BandWitness.lean) and [BandSchedule](src/BandSchedule.lean) allow short lists of high visits. For a conservative lower bound they subtract all completed pairs of crossings at the disqualifying height. All numerical witnesses are checked with `decide +kernel`. No native evaluation or run files are trusted in these proofs.

**Remaining sufficient statement.** Pick A or B. For every k ≥ 4, a newly activated owner in the three shells must fit the supply whenever it is below the stopping threshold. This is `Outer 0 1` or `Outer 1 2` in [Outer](src/Outer.lean). There is no allowance in either remaining test. The exact bound’s small exception is already discharged. A first failure of a remaining band would invalidate that proposed route and would require a separate check of the global claim.

### Choosing the width as the walk develops

There is a weaker sufficient hypothesis than always paying the three-height test. At each starting height k ≥ 4 and each activation in the three shells before the stopping threshold, **at least one** of the widths 1, 2 or 3 must pay. Both demand and supply use the same width, starting at the same k. A choice of width one is valid even when the new activation lies in the second or third shell. Those outer shells will be counted in later terms of the sum.

[Flexible](src/Flexible.lean) proves this implication for A and B separately. Between activations in those three shells, any previously successful width still works because its demand is unchanged and its supply can only increase. After saturation width three always works. At any chosen time, start at k, take a paying width w, continue at k+w, and repeat until no outer representative remains. The intervals mesh without overlap or gaps. Every width is positive and the representative set is finite. The allowance at k=2 cannot be used twice. Neither the width at another height nor yesterday’s choice constrains today’s choice. This proves that `Flexible 0 1` implies A and `Flexible 1 2` implies B. Each implies unbounded home departures and Θ(log t) growth. Proving either hypothesis uniformly remains open.

A uniform limit of two heights is too narrow even with this freedom. [Fifth](src/Fifth.lean) proves two exact examples. At move 5,340 for A at k=5, demand in widths 1, 2 and 3 is 16, 19 and 19. Earlier trips supply 12, 17 and 19. Only three works, with equality. At move 1,634 for B at k=2 the margins are −1, −5 and +6. This latter band is among the six covered for all times by the fixed-width proofs.

Across the six-trillion record, [the adaptive scan](evidence/six/flexible.csv) uses the same conservative lower bounds as the fixed-width scan. It records only k ≥ 4, with width three below its stopping threshold. The first successful widths for A occurred 3,792, 33 and 2 times. For B they occurred 3,898, 85 and 14 times. A short direct replay of the blank walk confirms all 16 occasions requiring three heights, the last at move 59,970. This retrospective scan does not turn that date into a cutoff for future exceptions. All 417 new checks beyond three trillion succeeded already at width one.

**What paid the shortfall?** The 16 cases were concentrated in just six home trips, numbered 327, 2,648, 2,672, 2,952, 3,233 and 3,401. In every case the third shell had no active representative yet. Adding it increased supply without adding demand. For A the two trips peaking at 7 filled the entire two-trip shortfall at move 5,340. For B at move 51,809, the 18 trips peaking at 9 more than filled a shortfall of 13. Only six of those trips came strictly after that site's first home-trip number. This illustrates why allowing earlier trips matters. [Direct comparison](src/small.py)

A concrete question about the dynamics is whether, for every k ≥ 4, simultaneous shortfalls at widths one and two force the third shell to be empty and at least the missing number of earlier trips to peak at k+2. This would suffice. It is stronger than the adaptive condition, so a counterexample need not refute either original bound.

## What either global claim would imply

If the current maximum site radius is R, then F(k) ≥ R−k−2. To reach a new face height the walk must switch at a site of the intervening shell. That switch requires at least three reads. Its owner supplies a representative. [Necessary](src/Necessary.lean) formalises this and uses Miller’s unconditional lower bound. At any one fixed height, if new departures from home ever cease, the supply is bounded while demand becomes unbounded. Both global inequalities then fail permanently at that height.

[EndTest](src/EndTest.lean) gives an exact equivalence for each fixed height. The all-time inequality holds if and only if home departures continue arbitrarily late and the inequality holds just before each departure. During a trip the supply is unchanged while demand can increase. Recurrence is a conclusion of either all-time bound and cannot simply be assumed.

Every earlier high home trip contains its own completed crossing pair at the cut. The earlier bound on the cost of an owner is four. Consequently A gives S_(d+1) ≤ 2Y_d + 8, and B gives S_(d+2) ≤ Y_d, where Y counts switches at the cut and S is the signed excess from the [previous proof](https://github.com/lcww1/turmite-lean/blob/79ce03a8a623b609d3919b1468cee03a8a09990c/studies/completed-trips/PROOF.md). B gives the two-level contraction 60 C_(d+2) ≤ 59 C_d + 140. The existing budget theorem then gives Θ(log t) for either uniform condition.

The large-run counts are outside the kernel. At a measured stopping time, the permanent implication depends on the correctness of the physical replay. Permanently covering a fixed band does not settle the whole exterior of a cut, which includes infinitely many possible later bands.
