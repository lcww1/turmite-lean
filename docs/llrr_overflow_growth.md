# Does directional overflow force exploration?

**Thousands of overflows in the same direction can occur without touching a single additional site.** The sign matters. Repeated inward overflow can be paid for by returning to the central lines. The new Lean bound measures these central visits and the smaller outward contribution separately.

For the blank LLRR ant, a discovery is the first departure from a cell in its entire history. A gap consists of the $n$ steps after one discovery departure and before the next. Its opening footprint has $m$ sites. Of these, $s$ are touched by departures in the gap and $u=m-s$ are left untouched. A first touch *in the gap* adds to $s$ and shrinks $u$. Forcing such a visit alone would not pay for the inequality $B+E\le u$.

## What happens at a single overflow?

Use the [aligned-pair and overflow conventions](llrr_reflected_traffic.md#bounding-the-other-lines). Only a pair of identical exits contributes a sign, scored on the second departure. On each line clip the accumulated signed balance to the interval from $-b$ to $b$, where $b$ is the number of touched sites on that line divided by eight, rounded down. Count each discarded unit in its direction. Sum the larger directional count on each line, omitting the vertical exits at $y=-1$, to obtain $E$. For that return row we keep the previous gate budget $B$, at most half the number $r$ of north-facing returns.

[OverflowRepeats.lean](../TurmiteLean/Parity/OverflowRepeats.lean) proves two results.

- `overflow_repeats` shows that the current directed edge was used earlier in this gap. Both the source and the destination have already been departed from. Even the step immediately after an overflow therefore starts on a previously touched cell.
- `repeat_budget` charges each line at most one unit per departure after the first at each site. The gate can use the same accounting on the excluded row. Thus $B+E+s\le n$. In particular **$n\le m$ implies $B+E\le m-s$** (`short_budget`). This uses the block-aligned lap clock for counting returns and requires no area threshold.

## A long stretch with no new touches

In the 194,005-lap example, consider the steps from clock **24,840,069,598** up to but excluding **24,841,854,887**. The pair phases and balances continue from the opening of the whole gap.

| Measurement | Count |
| --- | ---: |
| Physical steps | 1,785,289 |
| Distinct sites previously touched in the gap | 1,491,881 |
| Distinct sites used during the stretch | 130,798 |
| Additional sites touched | **0** |
| Returns | 16,579 |
| Westward overflows on column $x=1$ | **4,537** |
| Eastward overflows on the same column | **0** |
| Inward overflows on all included lines | 33,520 |
| Outward overflows on all included lines | 118 |

These are successive overflows on the specified line. Other moves and non-overflowing pairs intervene. The [direction-tape check](../scripts/audit_overflow_slice.cpp) also measures the central traffic. There are 22,078 east departures from column zero and 27,485 vertical departures from the return row. The distance identity below accounts exactly for the observed excess of 33,402 inward over outward overflows.

## Why the direction matters

Measure Manhattan distance from the gate $(0,-1)$ by $\rho(x,y)=|x|+|y+1|$. On columns left of zero orient east positively, and to the right orient west positively. Break the tie at zero in favour of east. On rows above $-1$ orient south positively, and below $-1$ orient north positively. Omit the return row. For brevity call these positive directions inward, including the tie convention.

At most steps the inward sign is exactly the fall in distance. There are two corrections.

1. East at $x=0$ increases distance but scores $+1$, a correction of two.
2. A vertical departure at $y=-1$ increases distance but is omitted, a correction of one.

Let $X$ and $V$ count those respective steps, and put $A=2X+V$. The signed total of individual departures is $A+\rho_{\rm start}-\rho_{\rm end}$. This identity holds for any physical interval.

To convert individual departures into overflows, use the following totals over the included lines.

| Symbol | Meaning |
| --- | --- |
| $T$ | Signed raw departures minus twice the signed completed-pair score, summed over lines |
| $Z$ | Sum of the final retained balances in inward orientation |
| $I,O$ | Total inward and outward overflow counts |
| $D$ | Sum of the positive parts of outward minus inward overflow on each line |
| $J$ | Sum of the clipping tolerances |

The first correction $T$ comes from unmatched first and last reads. The second $Z$ comes from completed pairs whose bias remains within the bands. [OverflowDistance.lean](../TurmiteLean/Parity/OverflowDistance.lean) proves the exact identities

```math
\begin{aligned}
2(I-O)&=A+\rho_{\rm start}-\rho_{\rm end}-T-2Z,\\
E&=I+D,\qquad 0\le D\le O.
\end{aligned}
```

For the stretch above, use changes in $T$ and $Z$ from its opening to its closing clock. The result is $2(33520-118)=71641-3-738-2(2048)=66804$. The 71,641 units of central traffic explain how the ant can sustain the inward bias while exploring no further sites.

## When exploration is forced

[OverflowGrowth.lean](../TurmiteLean/Parity/OverflowGrowth.lean) keeps the original clipping bands and pair alignment across both ends of a slice. If the slice visits $h$ distinct departure sites, the unmatched-read correction changes by at most $2h$. Sites outside the slice contribute no change. The retained balance changes by at most $2J$. Thus `slice_growth` gives

```math
2\Delta I\le 2\Delta O + A + \rho_{\rm start}-\rho_{\rm end} + 2h + 4J.
```

Here $A$ counts only the slice, while $J$ uses the whole gap. If there were $p$ previously touched sites and no new touch, we could use $h\le p$. Exceeding that bound **forces a first touch** (`force_growth`).

Each unit of distance lost also needs a distinct departure radius. Hence the distance drop is at most $h$. If $g$ additional sites are touched and $\Delta I_\ell$ is the inward overflow on any one line, `line_exploration` gives

```math
3g\ge 2\Delta I_\ell-2\Delta O-A-4J-3p.
```

This guarantees growth only when the right side is positive. The large central term makes the test inconclusive in the example above. The example rules out charging every inward overflow to a contemporaneous first touch. It does not rule out an area-dependent bound on how long such a stretch can last.

## A sufficient bound on all lines together

The previous identities remove the need to count inward overflows on the right of the bound. Let $T_{\rm abs}$ sum the absolute values of the line residuals and let $Z_-$ sum the negative parts of the retained balances. The `conservative` theorem uses $2B\le r$, $D\le O$ and the nonnegative closing distance. It gives

```math
2(B+E)\le r + A + \rho_{\rm start} + 4O + T_{\rm abs} + 2Z_- .
```

If the right side is at most $2u$, `budget_of_counts` proves the target. There is no assumption on the signs of the endpoint corrections. The stronger `area_of_distance` theorem joins this estimate to the earlier [odd-lap criterion](llrr_reflected_traffic.md#the-remaining-mathematical-target). With the same freshness, opening away from the gate, reflected-contact and touched-area hypotheses, it gives $C\le 2u$ and $s+\lfloor R/2\rfloor\le 2m$.

An alternative theorem, `budget_of_sparse_outward`, splits the remaining problem into four estimates.

```math
T+2Z\ge0,\qquad s\le 4u,\qquad
64O\le s,\qquad 4(A+\rho_{\rm start}+r)\le7u.
```

Indeed $4O\le s/16\le u/4$, and the last inequality leaves that much room. The constants are sufficient choices suggested by the first 50 billion moves. **There is no general proof yet that the blank dynamics enforces these estimates.** In particular, the sign condition concerns the sum. The residual $T$ itself is negative in 13 of the measured cases above area 59,300 with $n>m$.

This points to two distinct questions. How often can a line accumulate outward overflow, which moves against the observed bias? And how often can the ant reuse the central lines while leaving very little of its original footprint untouched? A proof that every long run adds sites would still need to address the second question.

## The 60-billion-move census

The blank replay closed **4,254,537 gaps**. It excludes the unfinished gap at the cutoff. The duration theorem covers 4,247,448 gaps with $n\le m$. The [direction scan](llrr_lap_range_evidence/overflow_scan.csv) measured the other 7,089, including 4,028 with $m<n\le2m+1$ that the earlier long-gap selection would omit.

Among those 7,089, the following are all the measured failures of $B+E\le m-s$, listed by opening area.

```text
16, 34, 64, 94, 140, 164, 290, 400, 452, 528, 730, 1682, 3830, 59300
```

At area 140, $n=229$ and the charge is 27 against 26. This is the only additional failure from the shorter intervals. These failures concern a sufficient test. The [raw range test](llrr_lap_prefix_ranges.md) has different hypotheses and can still succeed.

For all **6,647** measured gaps above area 59,300 with $n>m$, both sufficient tests passed. The conservative column below rounds the upper bound down to whole charge units.

| Area | Returns | Outward overflows | Actual $B+E$ | Conservative bound | Untouched $u$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 59,300 | 7,358 | 444 | 17,846 | 23,044 | 17,079 |
| 71,500 | 6,902 | 555 | 17,277 | 22,536 | 22,926 |
| 430,988 | 34,762 | 1,684 | 84,872 | 111,365 | 117,177 |
| 2,538,664 | 194,006 | 5,687 | 485,879 | 597,939 | 961,690 |
| 3,092,822 | 156,424 | 2,098 | 384,109 | 472,799 | 1,826,319 |
| 4,236,194 | 195,700 | 1,227 | 469,813 | 607,854 | 1,767,078 |

The closest pass above the cutoff was at area 71,500. The largest same-direction count on one line between first touches was **4,934 westward overflows on column 1**, from clock 34,854,616,654 through 34,856,554,298 inclusive. At both endpoints the gap had touched exactly 1,118,145 distinct departure sites. This gap also had the largest total between first touches, 37,545 overflows across the included lines. These maxima need not occur in the same time interval.

The first 50 billion moves supplied the threshold and the tests. The [extension to 60 billion](llrr_lap_range_evidence/overflow_summary.txt) added 458 measured gaps with $n>m$, including the gap open at the earlier cutoff. The maximum observed ratio $(B+E)/u$ in this extension was 0.266 rounded to three decimal places. The 59,300 threshold is a finite observation about opening area. No estimate here rules out later exceptions.

The [outward excursion analysis](llrr_outward_excursions.md) follows up on $64O\le s$. It covers the short gaps too, shows where excursions reuse heavily visited cells and proves an eventual implication from a quadratic estimate on $O$.

## Evidence and reproduction

The proof statements use the existing physical departure and lap definitions. No new manuscript assumptions have been added. [OverflowWitness.lean](../TurmiteLean/Parity/OverflowWitness.lean) checks the exception list and both sufficient tests on the imported numbers. Its reader compares the original 2,842 long gaps to the previous traffic table and checks the distance identity on the recorded line totals. The trajectory, completeness of the discovery census, first-touch stamps and overflow counts are external computations.

The [phase replay](../scripts/measure_overflow.cpp) reads the earlier gap clocks and actual phases. The [separate scan](../scripts/check_overflow.cpp) finds the gaps from blank and infers pair alignment from consecutive equal turns. It uses a separate board implementation and updates the clipped interval centre using the cumulative score. All 2,842 [overlapping records](llrr_lap_range_evidence/overflow.csv) agree on the shared measurements. The direction-tape check uses the [previously generated gap tape](llrr_flexible_alignment.md#reproduce).

In both tables, `largest_quiet_line` counts successive overflows of one sign on one line while the total number of distinct departure sites touched so far stays fixed. `largest_quiet_all` counts all overflows during one such interval, including the minority directions. `quiet_groups` counts distinct first-touch stamps with any overflow. In the direction scan, the last six fields identify the first longest run found, with inclusive clocks. Ignore these fields if `largest_quiet_line` is zero.

From the repository root, with a fresh output directory, run

```sh
lake build
mkdir -p out/overflow
ev=docs/llrr_lap_range_evidence
out=out/overflow
c++ -std=c++17 -O3 scripts/measure_overflow.cpp -o "$out/measure"
"$out/measure" "$ev/measured.csv" "$ev/traffic.csv" > "$out/overflow.csv"
cmp "$out/overflow.csv" "$ev/overflow.csv"
c++ -std=c++17 -O3 scripts/check_overflow.cpp -o "$out/check"
"$out/check" 60000000000 > "$out/overflow_scan.csv" 2> "$out/overflow_summary.txt"
cmp "$out/overflow_scan.csv" "$ev/overflow_scan.csv"
cmp "$out/overflow_summary.txt" "$ev/overflow_summary.txt"
c++ -std=c++17 -O3 scripts/audit_overflow_slice.cpp -o "$out/slice"
"$out/slice" out/flex/tapes/24802392524.bin > "$out/overflow_slice.txt"
cmp "$out/overflow_slice.txt" "$ev/overflow_slice.txt"
```
