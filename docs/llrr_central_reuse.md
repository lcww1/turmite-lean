# What limits reuse near the gate?

**There are two ways to keep charging the same line.** Successive central charges can climb through new integer heights. To charge again at the same or a lower height, the raw score must first fall far enough to recover **strictly more than twice the tolerance**. In the largest observed example, 1,641 of 1,743 repeated source uses set new line records. The main question is how high a climb can go.

Lean proves a bound on the actual central demand using only the raw scores, together with an exact test for which clocks are removed by line growth. It also gives a route to the eventual area bound that allows central demand to keep growing. **The two dynamical estimates needed for that route remain open.**

## What grows during a gap

Use the [radial conventions](llrr_radial_expansion.md#what-is-counted) for blank LLRR. The opening area is $m$. Exclude both discovery departures. The interval has $s$ distinct departure sites. On line $\ell$ let $s_\ell$ be the number of these sites assigned to the line and let $b=\lfloor s_\ell/8\rfloor$. Horizontal exits belong to columns, vertical exits to rows. Omit the gate row $y=-1$.

Start the **raw score** $F$ at zero. Each complete phase-aligned pair of equal exits on this line adds one if outward and subtracts one if inward. Other events leave it alone. Separately add the same increments to a score constrained to $[-b,b]$, clipping at the ends. A unit lost at the upper end is one outward charge. Keep every such charge whose landing has $|x|+|y+1|<512$. Call the retained count on one line $D$, the sum $D_0$ and the rest $O_{\rm ext}=O-D_0$.

The final $b$ applies **from the opening**. Reaching eight more distinct sites can change the status of a much earlier clock when the longer trace is evaluated. Repeated departures on their own do not add any tolerance. In what follows a height is always the raw score just after the step.

## Which clocks disappear?

For a proposed step to height $h$, read the previous raw scores backwards. Stop just before the first value at least $h$. Let $a$ be the least score in the values read, including the opening zero if reached. Use $a=h$ if none were read. Let $r=h$ if the step sets a new record above every previous score, including zero. Otherwise put $r=0$. The critical tolerance is

```math
G=\max\left(r,\left\lceil\frac{h-a}{2}\right\rceil\right).
```

[CentralThreshold.lean](../TurmiteLean/Parity/CentralThreshold.lean) proves that **this clock charges exactly when $b<G$**, equivalently $s_\ell<8G$. This is stronger than monotonicity of the total. At a larger fixed tolerance the charged clocks form a subset, even after selecting a particular source or radius. The raw history up to the clock must stay fixed.

To see why, let $z$ be outward minus inward units clipped so far. The next outward charge requires $z+b<h$. Upon processing an earlier score $y$, the centre $z$ is projected onto $[y-b,y+b]$. A value $y\ge h$ makes that test false. A value $y+2b<h$ makes it true. All intermediate values preserve it. If neither intervenes, the initial test is $b<h$. This gives the backwards rule and explains the strict inequality at a recovery.

[CentralExpansion.lean](../TurmiteLean/Parity/CentralExpansion.lean) retests each clock at the fixed tolerance earned through that departure. This is a separate replay from the opening for each clock. Let $c$ be its line population then. The theorem `growth_identity` partitions the candidates exactly.

* A candidate has $c<8G$ and a central landing.
* Later growth erases it if $c<8G\le s_\ell$.
* The rest are precisely the original $D_0$ charges, with multiplicity.

These comparisons use the same support list to compute the score at all widths. A site untouched up to a clock has no exits there. The theorem does not use a ledger whose width changes online.

## Why a restart is costly

Read the central charges of a single line in order, ignoring any exterior charges in between. Count a **restart** whenever the new height is at most the preceding central height. Include ties. Write $N$ for the number of restarts. Reusing the same cell at a higher height can happen without a restart.

For a restart to height $h$, there is an intervening score $y$ with $y+2b<h$. Thus the raw score has fallen and risen by at least $2b+1$ in that interval. Different consecutive-charge intervals have disjoint steps. [CentralSwing.lean](../TurmiteLean/Parity/CentralSwing.lean) proves an exact lower bound on what the narrower ledger must have spent. Write $O_\ell(b-d)$ for **all** outward charges on the line when replayed at width $b-d$. For $0\le d\le b$ and $D>0$,

```math
D+d(1+2N)\le O_\ell(b-d).
```

The first surviving charge costs at least $d+1$ units. An increase costs at least one, and a restart costs at least $2d+1$ more units after the preceding central charge. At width zero every outward reinforcing pair counts. The cost is in repeated traffic. Converting that traffic into distinct sites is a separate problem.

## A bound from the raw walk alone

Compute the following on each line without running either clipped counter. Keep the global minimum $L$ from opening zero. At steps which increase $F$ and land in the central band, sample

```math
K=\max (F-L-2b)_+,\qquad
H=\max\left(K,\max (F-b)_+\right).
```

Here $L$ means the minimum **so far at that sample**. Use zero for an empty maximum. Also keep a peak, initially zero. Count one fall whenever $F$ is strictly more than $2b$ below the peak and reset the peak to $F$. Otherwise retain the greater of the peak and $F$. Call the count $J$. This uses all steps on the line, including exterior steps.

The theorems `line_budget` and `central_le` give

```math
N\le J,\qquad D\le H+NK,\qquad
D_0\le X:=\sum_\ell (H_\ell+J_\ell K_\ell).
```

The first run can use the opening allowance or recover from an earlier low. Its starting height therefore has positive excess of one of the two kinds. Each strict increase increases that excess by at least one. A later run starts with a genuine recovery, so it has at most $K$ charges. Each restart consumes a separate fall. The bound can overcount because the largest recovery on a line may be available during only one of its falls.

## How a growing central allowance suffices

The [earlier fixed-band test](llrr_radial_expansion.md#what-remains-open) has room for at most 7,677 charges even in a full central supply diamond. A bound proportional to $\sqrt{s}$ need never stay below that ceiling. [CentralArea.lean](../TurmiteLean/Parity/CentralArea.lean) proves the following alternative.

For any $q>64$ and $C\ge0$, suppose

```math
X^2\le Cs,\qquad qO_{\rm ext}\le s.
```

Then $64O\le s$ once $(q-64)^2s\ge(64q)^2 C$. Indeed the central part costs at most $(q-64)s/q$ and the exterior at most $64s/q$ after multiplying both demands by 64. This calculation shares one global budget.

| Premises with $C=40$ | Sufficient touched population |
|---|---:|
| $512 O_{\rm ext}\le s$ | 213,996 |
| $77 O_{\rm ext}\le s$ | 5,776,000 |

The 512 in the first row is an exploratory exterior factor. It is independent of the width used to define a band. For the second row, `exterior_of_bands` lets $77D_k\le A_k$ on occupied **positive-index** bands suffice by itself for the exterior premise. No band-zero supply hypothesis enters either row.

The theorem `eventual_raw` uses the earlier escape and duration results to turn the touched-site condition into sufficiently late fresh openings or sufficiently long intervals. The opening threshold is existential. The explicit time threshold is `durationLimit` of the chosen touched population. Neither row asserts a universal bound on $X$ or exterior demand. This is a result about the outward component of the exploration budget, and leaves the separate duration conjecture and re-gluing manuscript unchanged.

## A restart at exactly the threshold

At $m=7{,}472{,}366$ the gap touched 1,241 sites on column zero, so $b=155$. That column alone produced 1,331 central charges, 463 from the origin. The [clock trace](llrr_lap_range_evidence/central_column.csv.gz) shows just **one** restart.

| Column-zero charge number | Departure clock | Raw score after the step | Distinct column sites so far |
|---:|---:|---:|---:|
| 1 | 157,175,118,412 | 156 | 912 |
| 1,093 | 157,259,023,440 | 1,248 | 1,211 |
| Intervening low | 157,288,950,272 | 835 | |
| 1,094 | 157,301,437,444 | 1,146 | 1,235 |
| 1,196 | 157,340,875,796 | 1,248 | 1,239 |
| 1,197 | 157,344,628,228 | 1,249 | 1,241 |
| 1,331 | 157,356,023,252 | 1,383 | 1,241 |

The low at 835 permitted the next charge at $835+2\cdot155+1=1{,}146$. For that clock $G=156$. Seven more distinct sites beyond the final 1,241 would have suppressed it for this raw history. The second run paid 103 times through the old high and then set 135 more records. Across the whole column, later growth erased 72 candidates. The 1,215 repeated source uses on this column therefore tell us very little about how many times the score reversed.

The clocks also illustrate the slack in the raw bound. Here $H=1{,}228$, $K=1{,}158$ and $J=2$. The upper estimate allows two full recoveries. The actual repeated heights fit within one much shorter recovery.

## What happened through 300 billion steps?

Starting blank, **10,877,627 complete discovery gaps** contained 130,471 with positive overflow. The gap still open at 300 billion is excluded. The 250-billion cutoff had fallen inside the gap at $m=9{,}780{,}368$. Replaying it from its opening departure at 249,918,631,095 includes its entire interval through the arrival at the next new site at 250,004,938,302.

Across the positive gaps there were 7,620,082 central charges. Count a source again every time it charges centrally after its first such charge in the same gap. Of 1,098,371 repeat uses, **984,660 (89.6%)** were at new raw line records above tolerance. Of 61,321 gaps with a repeated source, 46,667 had no line restart at all. These are different tests. A recovery from below can charge at a fresh high at or below tolerance. The record column counts only fresh highs above tolerance.

Of 22,331,610 prefix candidates in these gaps, later line growth erased **14,711,528 (65.9%)**. As a separate fixed-history calculation, adding one unit to every final line tolerance leaves 6,321,596 central charges. Adding eight leaves 3,399,440. These are changes of the counting rule on the same walk. They do not assert that the corresponding numbers of new sites will be visited.

### Where the restarts occur

The [tolerance table](llrr_lap_range_evidence/central_widths.csv) counts each line separately in each gap. The first two rows contain **91.1% of all restarts**. Lines with $b\ge8$ supplied 1,032,773 repeat uses and only 1,944 restarts.

| Final $b$ | Lines charging centrally | Charges | Repeated source uses | Restarts |
|---|---:|---:|---:|---:|
| 0 | 91,140 | 148,597 | 31,779 | 36,553 |
| 1 | 130,862 | 179,826 | 5,172 | 14,062 |
| 2–7 | 329,612 | 670,555 | 28,647 | 3,003 |
| 8–31 | 395,961 | 2,285,178 | 242,266 | 1,154 |
| 32–63 | 171,844 | 2,281,459 | 351,525 | 525 |
| 64 and up | 91,773 | 2,054,467 | 438,982 | 265 |

The largest restart count in a gap was 34 at $m=10{,}712{,}496$. All came from four rows with six or seven touched sites each. At $b=0$ a single contrary pair can reset the height test. That gap had only 51 central charges.

### The raw test and its limits

| Opening area | $s$ | $D_0$ | $\sum H$ | $\sum JK$ | $X$ | $O_{\rm ext}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 85,144 | 45,143 | 567 | 567 | 6 | 573 | 0 |
| 357,342 | 149,535 | 1,460 | 1,448 | 937 | 2,385 | 2 |
| 5,909,750 | 3,423,567 | 2,480 | 5,634 | 154 | 5,788 | 5,484 |
| 7,472,366 | 4,416,741 | 6,041 | 9,975 | 2,355 | 12,330 | 6,761 |
| 8,063,730 | 5,418,567 | 5,239 | 9,575 | 874 | 10,449 | 7,276 |
| 9,780,368 | 3,443,510 | 2,002 | 2,567 | 106 | 2,673 | 741 |
| 10,831,196 | 6,408,419 | 4,611 | 8,212 | 1,122 | 9,334 | 5,504 |

* $X^2\le40s$ failed at opening areas 64, 94, 290, 452, 796 and 832. The largest later ratio was $2{,}385^2/149{,}535\approx38.04$ at 357,342. The largest central demand and the tightest square test were in different gaps.
* $512O_{\rm ext}\le s$ held throughout. The least $s/O_{\rm ext}$ for positive exterior demand was about 624.28 at 5,909,750. The two raw-route tests with the 213,996 threshold cover 100,720 positive gaps.
* Directly replacing $D_0$ by $X$ in the linear test would still fail six times above 55,776, last at 428,212. This illustrates why the size qualification matters. The actual $64O\le s$ had 137 failures, last at 55,776.
* The additional 1,097,260 completed gaps had 11,753 positive cases. All 26,396 occupied bands in these cases satisfied $77D_k\le V_k$, with $V_k$ the visible supply. All passed the dense-band and full-area tests. The highest new $D_0$ was 4,611. The earlier maximum of 6,041 stands.

The extension checked the previous radial tests on fresh clocks of the same deterministic trajectory. The raw-score statistics, constants and cutoffs are exploratory. The earlier cutoff of 55,776 is an opening area, the 832 cutoff is specific to the observed square test, and 213,996 is a proved **conditional touched-site threshold**.

## Next proof

The [aggregate height follow-up](llrr_aggregate_heights.md) proves the clock correction and an exact record trigger, including a close examination of the tightest prefix through 350 billion steps.

Focus first on the **sum of heights** $U=\sum H_\ell$. On the measured gaps above 55,776, $U^2/s$ peaked at 29.39 at area 1,434,966. The recovery term $V=\sum J_\ell K_\ell$ peaked in $V^2/s$ at 8.20 at 88,124. Even the weaker separate targets $U^2\le30s$ and $V^2\le9s$ would give $X^2\le72s$ by $(U+V)^2\le3U^2/2+3V^2$. The general theorem allows this change in constant.

The [raw cut identity](../TurmiteLean/Parity/OutwardPeak.lean) splits twice the score into signed cut traffic and the unmatched-pair correction. For each contributing line choose the prefix attaining its opening rise or the two clocks attaining its recovery. Can large rises on adjacent cuts share the same traffic at **different** attaining clocks? A useful next lemma would bound the cost of changing the chosen clock between neighbouring cuts. A bound at one common clock would miss precisely that issue.

## Evidence and reproduction

* [CentralCensus.lean](../TurmiteLean/Parity/CentralCensus.lean) checks the arithmetic of [2,514 minimum-supply groups](llrr_lap_range_evidence/central_minima.csv) above opening area 832. Kind zero fixes $X$, kind one fixes exterior demand. Each kind accounts for 130,434 positive gaps. Every row gives the minimum $s$ in that group and an attaining opening area. The kernel checks the inequalities, weighted totals, multiplicities and narrowest cases. The simulation, coverage, grouping and minima are external.
* The [summary](llrr_lap_range_evidence/central_summary.txt), [split endpoints](llrr_lap_range_evidence/central_parts.csv), [positive gaps](llrr_lap_range_evidence/central_gaps.csv.gz) and [new occupied bands](llrr_lap_range_evidence/central_bands.csv.gz) report the counters. In the gap table `opening` is just **after** the opening departure, `closing` is the clock at the fresh arrival, `D,A,V` are central demand, stock and visible stock. `absorbed` counts erased candidates, `fixed` counts survivors already at the final tolerance at their step, and `extra` is the largest $G-b$ among central survivors. `slack` is $\sum(H+NK)-D_0$. `nonrise` counts line restarts, while `source_nonrise` compares successive charges at the same source.
* The [line table](llrr_lap_range_evidence/central_lines.csv.gz) includes all positive-$H$ lines for gaps with $D_0\ge1000$, at least 25 restarts or $X^2\ge30s$, plus selected examples listed in the [reconciliation script](../scripts/summarize_central.py). Axis zero means column, one means row. The [column inspection](../scripts/central_column.cpp) runs all fixed tolerances from zero through the final one on column zero for five examples. It scans backwards directly for each surviving central charge. In the clock trace `lap` counts returns since the opening and `bottom_time` is a departure clock attaining the intervening low, or zero for the opening baseline.
* The [ledger scan](../scripts/central_scan.cpp) pairs on rotor phase and checks each critical width against direct clipping. A stack stores minima for previously reached heights above the current score. The [raw scan](../scripts/central_swing.cpp) uses equality of consecutive turns and exits and computes $H,K,J$ without a ledger. Both use the same phase walker and [split states](../scripts/central_splits.cpp). Gaps without a return are skipped using [directed-edge uniqueness](llrr_outward_excursions.md). The script joins every positive gap against the previous [radial evidence](llrr_radial_expansion.md#evidence-and-reproduction) through 250 billion and a [second walker](../scripts/radial_bands.cpp) with reversed row indexing for the extension. The second walker checks demand, supply and visibility. It does not certify the dynamic hypotheses.

For a fresh replay, supply the two pinned Atlas inputs described in the [radial reproduction instructions](llrr_radial_expansion.md#evidence-and-reproduction) and an unused output directory. From the repository root run

```sh
lake build
lake env leanchecker -v
bash scripts/central_replay.sh "$joint" "$gaps" "$out"
```
