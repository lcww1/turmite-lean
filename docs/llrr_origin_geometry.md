# LLRR cancellation around the return edge

**Only one site on the row below the origin can contribute positive pairs.** The entire row's signed prefix range can be recovered to within one unit from counts of returns, south departures at that site and reads elsewhere on the row. Lean proves this for arbitrary time intervals of the blank walk, including partial laps.

The geometry also suggests where to allow wider groups. Keep one central group per line in a rectangle centred on the return edge. In the 50-billion-move census, a radius of 24 allowed groups of at most 14 eligible slots outside, a radius of 64 allowed nine, and a radius of 256 allowed **two**. Each choice worked in all 2,838 completed long gaps above opening area 94. These are finite tests. The eventual area bound remains open.

## Why the return edge matters

Use the [signed pair convention](llrr_spatial_cancellation.md#what-is-being-bounded). Pair departures at each site starting in LLRR phase 0 or 2. Skip an unmatched first read at phase 1 or 3. Score equal exits at the second departure, north and east positive, south and west negative. For a group of sites, its width $W$ is the maximum signed prefix score minus the minimum, including the empty prefix. The sum over whole lines is $C$.

The canonical lap starts at the origin heading north. Its last step goes from the **gate** $(0,-1)$ to $(0,0)$. Reflection across $y=-1/2$ sends $(x,y)$ to $(x,-1-y)$. The following dynamical results assume a block-aligned, reflection-invariant starting symbol field, as in the existing lap and reflection theorems. The blank start satisfies both hypotheses. A later interval uses the actual symbol phases at its start.

[OriginRow.lean](../TurmiteLean/Parity/OriginRow.lean) proves three restrictions on the line of vertical departures at $y=-1$, whose eligible sites have even $x$.

1. A north departure is possible only at the gate, where it completes a return. Reflection excludes the other northward crossings (`row_exit`, `gate_iff_return`).
2. Two south departures at the gate have a north departure strictly between them. The same south exit cannot occur twice in one lap, and leaving that lap requires a north exit (`south_separated`). Thus a gate pair scores zero or $+1$.
3. Every eligible site away from the gate always exits south. After skipping any initial orphan, every two visits contribute $-1$ (`off_gate_score`). Such sites cannot save width by merging with one another. Their minima all occur at the end (`exterior_width`).

Write $G$ for the number of north pairs at the gate and $Q$ for the number of south pairs away from the gate. The signed score on the row is $G-Q$ at each prefix. Both counts are nondecreasing. A rise from low to high is at most the total $G$, and a fall from high to low is at most the total $Q$. Thus `row_width_le_gain` bounds the width by $\max(G,Q)$.

### What can be read from counts alone?

Let $r$ count northward returns during the interval and $d$ count individual south departures at the gate. A south departure there always reads an even symbol phase. This follows because both directional exit counters have the parity of the current lap index just before that departure (`gate_south_even`). Thus it opens a pair and consumes a return, except possibly at the right endpoint. Each north pair costs two further returns. Lean proves $2G+d\le r+1$ and $2G\le r$.

```math
\begin{aligned}
 B(r,d)&=\min\left(\left\lfloor\frac{r}{2}\right\rfloor,
                  \left\lfloor\frac{r+1-d}{2}\right\rfloor\right),\\
 G&\le B(r,d)\le G+1,\\
 W_{-1}&\le\max(B(r,d),Q).
\end{aligned}
```

The reverse estimate follows by counting north minus south. Each aligned pair contributes twice its sign, with at most two unmatched reads at the endpoints. See `return_charge`, `gate_budget_tight` and `row_width_le_returns`.

There is also a timing result. Form $H(t)=B(r(t),d(t))-Q(t)$ at each physical prefix. The true score lies between $H(t)-1$ and $H(t)$, so **the width of $H$ and the true row width differ by at most one** (`row_width_from_counts`). The two extrema may have different times. For $Q(t)$, each off-gate site contributes half its read count rounded down after any initial orphan is discarded. The counts at the final time alone need not determine the width.

In the gap with 194,005 complete internal laps there are 194,006 returns, since the opening partial lap also ends in a return. With $d=32{,}623$, the gate bound is 80,692 and the actual gain is 80,691. The other sites contribute 47,897 negative pairs. Their difference is 32,794 and the row width is 32,795.

## What happens at the reflected sites?

[OriginMirror.lean](../TurmiteLean/Parity/OriginMirror.lean) proves that the reflected departure position for offset $j$ of a lap of length $L$ occurs at $L-1-j$. Reflection reverses the path, exchanging arrival and departure. In particular, every departure from $(x,-1)$ has a **strictly earlier** partner at $(x,0)$ in that lap (`mirror_clock`, `lower_has_earlier_mate`).

For nonzero even $x$, the upper site always receives the ant heading south. With fixed input, successive aligned LLRR pairs turn in alternating directions. Its signed width is at most one over **any** interval (`upper_width`). Between two canonical returns the reflected sites have equal read counts and matching initial phases. The lower signed score is then the negative of the **unsigned** number of reinforcing pairs above (`mirrored_pair_balance`). The equality of counts can fail on a clipped lap. The two sites also belong to different lines, so their scores cannot simply be cancelled in $C$.

## Separating the centre from the exterior

For radius $k$, take the rectangle

```math
-k\le x\le k,\qquad -k-1\le y\le k .
```

Its centre is the midpoint of the return edge. On each line keep all central sites together. Optimise the two exterior intervals separately by the [final-cut recurrence](llrr_spatial_cancellation.md#where-should-the-cuts-go). Lines missing the rectangle use one interval problem. No group can cross the boundary. Consecutive eligible slots are two lattice spacings apart, and an empty slot still uses space. A larger rectangle can lose cancellation at a new boundary, so monotonicity in $k$ is not assumed.

[OriginGeometry.lean](../TurmiteLean/Parity/OriginGeometry.lean) proves that the rectangle is invariant under reflection (`core_reflect`) and that the sum of central and exterior widths bounds $C$ (`split_bound`). The earlier uniform limit of 15 slots applied to every group. Here only the exterior groups have a length limit.

The opening footprint contains $m$ distinct cells. Let $s$ count distinct departure sites in the gap. Of 2,842 complete gaps with duration $n>2m+1$, four at areas 16, 34, 64 and 94 exceed $2(m-s)$ even on whole lines. Above 94, the sum for individual sites already fits in 2,749 gaps. Combining any of these sites on the same line preserves that upper bound. This leaves **89 gaps** to test.

| Radius | Exterior limit in slots | Failures among 89 | Cost at area 430,988 |
| ---: | ---: | ---: | ---: |
| 23 | 14 | 1 | 235,016 |
| 24 | 14 | 0 | 234,293 |
| 64 | 9 | 0 | 233,389 |
| 128 | 5 | 0 | 224,002 |
| 256 | 2 | 0 | 147,068 |
| 256 | 1 | 6 | 155,548 |

At area 430,988 the allowance is 234,354. Moving the boundary from 23 to 24 increases the central cost by 386 and reduces the exterior cost by 1,109. That turns a deficit of 662 into a margin of **61**. At area 2,538,664, the two-slot test with radius 256 costs 1,897,940 against 1,923,380. [All radii and exterior costs](llrr_lap_range_evidence/cores.csv)

## A sufficient condition for the area bound

Remove the entire return row from both sums. Let $A_k$ be the remaining central cost and $E_{k,w}$ the sum for chosen exterior groups of at most $w$ slots per group on the remaining lines. Lean's `return_split_bound` gives

```math
C\le A_k+E_{k,w}+\max(B(r,d),Q).
```

For a footprint containing the whole interval, `area_of_return_split` allows any common upper bound $b$ on $B$ and $Q$. If $A_k+E_{k,w}+b\le 2(m-s)$, it proves both $C\le 2(m-s)$ and $s+\lfloor R/2\rfloor\le 2m$. The [earlier transfer](../TurmiteLean/Parity/SinglePassPairs.lean) then bounds the signed-pair surplus $P$ on every slice by $2m$. The lengths and cut positions can depend on the gap.

The [return counts](llrr_lap_range_evidence/origin.csv) satisfy $Q\le G$ in all 2,842 gaps. The row width equals $G-Q$ in 1,903 cases and never exceeds $G-Q+7$. **These last observations are empirical.** The proof does not assume that either inequality holds universally.

For a conservative test replace only the central part of the row by $B$, retaining even the exterior row charges that the theorem lets us discard. Both $(k,w)=(40,14)$ and $(128,5)$ pass in all 88 gaps above area 400 that needed grouping. Two examples explain the effect.

- At area 430,988 and $(40,14)$ the ordinary cost is 223,466 including 6,069 for the central part of the row. Using half of 34,762 returns instead costs 234,778, exceeding the allowance by 424. Discounting 5,932 south departures gives $B=14{,}415$ and a total of 231,812, leaving **2,542**.
- At area 400 the whole cost is 128 and the allowance is 134. Replacing the row width of 9 by $B=16$ costs 135. The measured width still suffices. The replacement costs seven extra units.

**Next proof target.** In gaps where the individual-site bound fails, control $Q$ by using the earlier reflected visits, then bound the remaining central and exterior costs by the unused allowance. For example, $Q\le B$ together with $A_{128}+E_{128,5}\le 2(m-s)-B$ would suffice. If the return count alone is too expensive, the one-unit comparison with the range of $H$ preserves timing information. Neither the remaining aggregate estimate nor an eventual fixed radius or group size has been proved.

The [odd-lap analysis](llrr_reflected_traffic.md) now gives an exact formula for $Q$ in terms of reflected visits and initial orphans. It bounds the other lines together by counting excess signed bias on each whole line.

## Evidence and reproduction

[OriginWitness.lean](../TurmiteLean/Parity/OriginWitness.lean) checks the finite arithmetic on the imported numbers. It matches the 89 gaps to the [earlier spatial table](llrr_lap_range_evidence/spatial.csv), checks the return-row inequalities, the three passing tests at radii 24, 64 and 256, the radius-23 exception and the two estimates using $B$ above area 400. These results extend the physical lap model without any new manuscript assumptions. The gap selection, trajectories and computed interval minima come from replay outside Lean.

The [main replay](../scripts/origin_geometry.cpp) follows the blank walk to the last recorded closing discovery of the [50-billion-move census](llrr_lap_prefix_ranges.md). It uses actual symbol phases and checks the clocks, discoveries and site counts. For the 89 selected gaps it also checks the whole-line and singleton costs. In `cores.csv`, radius $-1$ means no central rectangle. The unfinished final gap is excluded.

The [direction check](../scripts/check_origin.cpp) infers alignment from turns, checks reflection on each complete internal lap and recomputes the splits at radii 24 and 64 by merging time-stamped events. It uses the four [direction tapes](llrr_flexible_alignment.md#reproduce) and generates the additional area-430,988 headings with the same blank walker as the main replay. All five return rows and the four overlapping sets of split costs agree. [Direction results](llrr_lap_range_evidence/origin_tapes.csv)

From the repository root, with the tapes in `out/flex/tapes` for the final check, run

```sh
lake build
mkdir -p out/origin
evidence=docs/llrr_lap_range_evidence
c++ -O3 -std=c++17 scripts/origin_geometry.cpp -o out/origin/measure
out/origin/measure "$evidence/measured.csv" "$evidence/spatial.csv" out/origin/cores.csv > out/origin/origin.csv
cmp out/origin/origin.csv "$evidence/origin.csv"
cmp out/origin/cores.csv "$evidence/cores.csv"
c++ -O3 -std=c++17 scripts/check_origin.cpp -o out/origin/check
out/origin/check out/flex/tapes > out/origin/origin_tapes.csv
cmp out/origin/origin_tapes.csv "$evidence/origin_tapes.csv"
```
