# Can neighbouring cuts peak at different times without exploring new sites?

**Yes.** At opening area 7,472,366 the heights on columns $-115$ and $-114$ first reached 183 and 60 at clocks **1,441,438 steps apart**. The walk had touched exactly 3,805,635 sites in the gap at both clocks. Every intervening departure reused one of them.

Lean now gives the exact cost of switching clocks, a local geometric bound within a lap, and two sufficient tests for $U^2\le30s$. It also identifies the precise step that could cause a first failure. **The eventual inequality remains open.** Neither the local strip bound nor the finite census proves that the tests hold indefinitely.

## The quantity being bounded

Use the [central-band convention](llrr_central_reuse.md#what-grows-during-a-gap). Start blank, facing north. The opening area $m$ includes the discovery departure that opens the gap. Count the $s$ distinct departure sites between the two discoveries, excluding both discovery departures. Horizontal departures belong to columns and vertical departures to rows. Omit the vertical gate row $y=-1$.

On line $i$, each complete phase-aligned pair of equal exits changes the raw score $F_i$ by one, outward positive. Write $L_i(t)$ for its running minimum from zero. With $b_i$ the line's touched population divided by eight and rounded down, put

```math
p_i(t)=\min(b_i,L_i(t)+2b_i),\qquad q_i(t)=(F_i(t)-p_i(t))_+.
```

Whenever $F_i$ increases and the landing satisfies $|x|+|y+1|<512$, sample $q_i$. Let $H_i(t)$ be the largest sample so far, initially zero. Write $U(t)=\sum_i H_i(t)$. The question is about the final $U$. This includes the possible rise from an earlier low already present in the [definition of $H$](llrr_central_reuse.md#a-bound-from-the-raw-walk-alone). The separate repeat term $\sum_i J_i K_i$ is excluded.

There are two meaningful prefix calculations. The first uses each line's **final** tolerance throughout the gap. The second, denoted $\widehat U(t)$, recomputes every height using the sites known at $t$. They agree at the closing clock. Their intermediate behaviour is different.

## What changing clocks costs

Take two consecutive column or row indices $z,z+1$ with the **same** outward sign $\epsilon$, positive for east or north. Let $C_z(t)$ count east or north crossings of the shared cut from $z$ to $z+1$ through clock $t$. Suppose $v,w$ attain the two heights. [HeightClocks.lean](../TurmiteLean/Parity/HeightClocks.lean) proves the existence of actual attaining clocks for positive heights. Applying the [signed cut identity](../TurmiteLean/Parity/SignedCutSurplus.lean) at those clocks gives

```math
\begin{aligned}
2(H_z+H_{z+1})={}&\epsilon\big(C_{z+1}(w)-C_{z-1}(v)\big)\\
&+\epsilon\big(C_z(v)-C_z(w)\big)+A_z(v)+A_{z+1}(w).
\end{aligned}
```

Here $A_i$ is the signed unmatched-exit correction plus the outward endpoint correction minus $2p_i$. The shared cut cancels at equal clocks. At different clocks its contribution is **exactly** its one-way crossings between them, with a sign. For positive outward orientation the contribution is nonpositive if the left line peaks first. For negative orientation the order reverses.

In the example above the clocks relative to the start of the interval were 131,941,455 and 133,382,893. The shared count went from 40,352 to 41,045. The sign was negative, giving a positive correction of 693. The two heights satisfy

```math
2(183+60)=483+693+2-28-2\cdot332=486.
```

The correction alone can exceed the combined height. Its sign and the other cut terms matter. Among 106 adjacent same-orientation pairs in [six inspected gaps](llrr_lap_range_evidence/height_pairs.csv), 53 corrections were positive and six pairs attained their heights with no change in the gap's touched population between the two clocks.

### Crossing a cut within one lap

Let $N$ be the absolute shared-cut correction. Within a piece of one canonical lap, [HeightCut.lean](../TurmiteLean/Parity/HeightCut.lean) proves

```math
4N\le s_{\rm strip}+3,
```

where $s_{\rm strip}$ counts distinct departure sites **in the two adjacent columns or rows during the intervening piece**. The proof uses three facts.

1. At least $N-1$ crossings go in the reverse direction by endpoint conservation.
2. No directed departure repeats in a lap piece. On one cut, the departure sites determine the crossing edges uniquely, and so do the landings. The checkerboard puts all sources and all targets in opposite colour classes. Thus the crossing edges have disjoint endpoints.
3. All these endpoints except possibly the last landing were departure sites.

Across $r$ lap pieces the proved estimate becomes $4N\le r(s_{\rm strip}+3)$ using one common strip support. Sites can be reused between laps. The 693-crossing example spans 9,545 pieces. Even the stronger single-lap statement concerns sites used **during** the piece. Some or all may have been seen earlier in the gap.

## Accounting for different clocks in the square

Adjacent-line products made up only 0.205% of the sum of $U^2$ over this census. It is important to count pairs of heights on distant lines too. For a fixed final tolerance let

```math
a(t)=\sum_i\min(H_i(t),q_i(t)),\qquad f(t)=U(t)-a(t).
```

The first count is the amount still supported by the current scores. The second counts previously attained height no longer supported. At a record step let $d=U(t)-U(t-1)$. A central step after an exterior climb can add several units. The new units are always present, so $a(t)\ge d$.

[AggregateHeights.lean](../TurmiteLean/Parity/AggregateHeights.lean) proves the exact split

```math
U^2=\underbrace{\sum_t d(2a(t)-d)}_{\text{present together}}+
     \underbrace{2\sum_t d f(t)}_{\text{earlier height lost}}.
```

Here and below each summand uses the value of $d$ at its own clock. Each ordered pair enters when its later member arrives. At $m=7{,}472{,}366$, the sum of the separately attained heights was 9,975. The largest simultaneous count was only 4,886. Across the entire census, 50.95% of the square came from pairs in the second term.

### Two independent upper estimates

For line $i$ at its last record $v$ before or at $t$, its missing height equals

```math
\min\left(H_i(t),\big[F_i(v)-F_i(t)-(p_i(v)-p_i(t))\big]_+\right).
```

A lower running minimum **reduces** the amount lost. The theorem `missing_at` expresses the score drop as reverse signed traffic across the neighbouring cuts with the unmatched and endpoint corrections. There is also an upper estimate that does not require finding $v$. Take the high score over **all** earlier clocks, including exterior steps. Define

```math
Q(t)=\sum_i q_i(t),\qquad
D(t)=\sum_i\min\left(H_i(t),\max_{u\le t}F_i(u)-F_i(t)\right).
```

The maxima include the opening zero. We have $a(t)\le Q(t)$ and $f(t)\le D(t)$. The following estimates can now be studied separately.

```math
A=\sum_t d(2Q(t)-d),\qquad B=2\sum_t dD(t).
```

[HeightLimit.lean](../TurmiteLean/Parity/HeightLimit.lean) proves $U^2\le A+B$ and both of the following sufficient tests.

| Sites used as the budget | Simultaneous excess | Drawdown |
|---|---:|---:|
| All $s$ in the gap | $2A\le31s$ | $2B\le29s$ |
| $s_*$ touched by the first attainment of final $U$ | $8A\le125s_*$ | $8B\le115s_*$ |

A counterexample must already exceed one of the second row's allowances at that last increase. Both rows use final tolerances. The constants were chosen after examining the data. The raw bounds can be strictly larger than the actual square. At area 7,472,366 their sum was 108,532,847 against $U^2=99{,}500{,}625$.

### Connection to the area bound

With $V=\sum_i J_iK_i$ as in the [central proof](llrr_central_reuse.md#a-bound-from-the-raw-walk-alone), the theorem `envelope_square` proves that $U^2\le30s$ and $V^2\le9s$ imply $(U+V)^2\le72s$. This uses $(U+V)^2\le3U^2/2+3V^2$. Together with $512O_{\rm ext}\le s$ this suffices for $64O\le s$ at $s\ge385{,}192$. The theorem `eventual_height` states the resulting conditional bound for sufficiently late fresh openings or long intervals. The two raw estimates, recovery estimate and exterior estimate all remain hypotheses. This work is separate from the re-gluing reconstruction theorem in the manuscript.

## The exact trigger at a moving tolerance

[HeightGrowth.lean](../TurmiteLean/Parity/HeightGrowth.lean) proves that the prefix calculation needs only two raw maxima for each line. Let $P$ be the greatest score and $R$ the greatest rise from a previous minimum, each sampled only at central upward steps and each starting at zero. At any tolerance $b$ the line height is

```math
\max(0,P-b,R-2b).
```

A unit of new tolerance therefore removes either one or two units from a positive height. Future sites have no effect on the earlier raw scores. With distinct line keys, **each new site can erase at most two earlier units in total**. If $s'$ is the population at an earlier clock and $\widehat U$ is the height computed then, the closing height satisfies

```math
\widehat U\le U+2(s-s').
```

The theorem `repair` turns any excess over the square test into a necessary amount of further exploration if the closing gap is to pass.

The sharper result is [HeightTrigger.lean](../TurmiteLean/Parity/HeightTrigger.lean). With the line set fixed and every tolerance recalculated at each prefix, $\widehat U$ increases **if and only if** all of these conditions hold on a counted line.

* The landing is central.
* At this source an outward half-pair is waiting, and the current exit is outward.
* Just **before** the step, $F_i\ge p_i+H_i$ with the current prefix tolerance.

This comparison includes equality. The score can be above the threshold already if an exterior step went unsampled. The theorem `first_failure` shows that the first violating step must pass this test and leave the touched set unchanged. An immediate spatial expansion on that same step cannot explain the bound.

## One unit from failure

The tightest gap opened at $m=1{,}434{,}966$. All three measurements below refer to the same trajectory. Clocks in this section count steps from the start of the interval, after the opening departure.

| Measurement | Height | Sites | Height squared / sites |
|---|---:|---:|---:|
| Closing value | 2,752 | 257,670 | 29.3923 |
| At step 6,088,317 using final tolerances | 2,752 | 253,131 | 29.9193 |
| At step 6,088,317 using only sites then known | 2,755 | 253,131 | 29.9846 |

After step 6,053,250 the touched count stayed at 253,131 as $\widehat U$ climbed from 2,726 to 2,755. This is the last integer height allowed by $30s$ at that population.

```math
2755^2=7{,}590{,}025\le7{,}593{,}930=30\cdot253{,}131<2756^2.
```

Another unit would require **54 more distinct sites** to pass at the new clock. What prevented it?

During the [next 424 steps](llrr_lap_range_evidence/height_window.csv) 77 departures encountered a pending outward match. The ant completed 36 outward pairs. At every step the pre-step margin $p_i+H_i-F_i$ was at least one. At those 36 completions it was at least **four**. The path was crossing lines whose scores had room to rise before they could contribute. The 54th new site arrived at step 6,088,741. No additional height was gained before the gap closed. One width increase on column 40 and two on column 62 each erased one unit, leaving 2,752.

[HeightWindow.lean](../TurmiteLean/Parity/HeightWindow.lean) checks the reported clocks, counts and margins arithmetically. An [independent tape replay](../scripts/height_tight.cpp) recomputes the whole signed history of a line whenever its tolerance changes. The [tape summary](llrr_lap_range_evidence/height_tight.csv.gz) records every change of total height and first visits from 253,100 touched sites onwards for this gap.

## Census through 350 billion steps

There were **11,909,107 complete gaps**, including 1,031,480 closing after the earlier 300-billion cutoff. The gap at area 10,877,628 was replayed from its opening, and the gap still open at 350 billion was excluded. Of the complete gaps, 142,535 had a positive height at some prefix with current tolerances. Of those, 138,721 retained a positive final height.

All complete gaps passed $U^2\le30s$. Both prefix conventions passed at every measured step. A ratio can increase only when the height increases, so the scans test all such steps. The strongest ratio in the extension was 16.1363 with current tolerances at area 11,260,048. For the final heights the extension maximum was 6.9671 at 11,046,950. These are further observations on the same deterministic trajectory.

| Opening area | $s$ | $U$ | Most present together | $A$ | $B$ |
|---|---:|---:|---:|---:|---:|
| 1,434,966 | 257,670 | 2,752 | 1,308 | 3,947,252 | 3,626,634 |
| 7,472,366 | 4,416,741 | 9,975 | 4,886 | 59,717,531 | 48,815,316 |
| 8,063,730 | 5,418,567 | 9,575 | 3,722 | 45,251,165 | 57,177,776 |
| 10,831,196 | 6,408,419 | 8,212 | 3,639 | 35,603,362 | 37,254,022 |
| 11,046,950 | 2,136,345 | 3,858 | 1,687 | 6,040,092 | 8,994,574 |

The largest increase in $\widehat U$ at unchanged population was **512** at area 10,831,196. A proof that demands a new site for every new unit would fail on this walk. Both raw tests passed throughout, including at the first attainment of final $U$.

### Next proof

The narrowest window suggests studying the **first possible record after reaching the last affordable integer height**. A line is ready when its margin is nonpositive. Over a stretch with no new sites the widths stay fixed. The [pending-pair lap bound](llrr_outward_peaks.md#what-can-enter-from-a-new-lap) limits positive increments to sites already pending at lap entry. The new trigger further restricts which of those increments matter. The next question is whether, before the footprint grows enough to afford another unit, the order of first exits forces outward matches to occur on lines with strictly positive margins. The 424-step window supplies a concrete case to explain. Across many laps, pending sets can be replenished, so a one-lap bound alone would be insufficient.

## What was checked

* [HeightCensus.lean](../TurmiteLean/Parity/HeightCensus.lean) verifies the arithmetic of [840 grouped extrema](llrr_lap_range_evidence/height_limits.csv). Each block covers 100,000 consecutive opening areas by integer division. Kinds 0–2 maximise the closing, fixed-tolerance prefix and current-tolerance prefix square ratios. Kinds 3–4 maximise $A/s,B/s$, and 5–6 maximise $A/s_*,B/s_*$. The last two omit zero final heights. The checks certify the supplied rows and total multiplicities. Group membership, the claimed maxima, the scans and the physical trajectory remain external.
* The [record scan](../scripts/height_scan.cpp) uses actual rotor phase and departure direction. The [raw scan](../scripts/height_raw.cpp) recognises aligned pairs by equal consecutive turns and equal exits. The [prefix scan](../scripts/height_online.cpp) uses changing populations and the two-maxima formula. They share the phase walker and [split states](../scripts/height_splits.cpp). The [reconciliation script](../scripts/summarize_heights.py) joins the final heights, clocks and populations, including all 128,154 previously measured positive heights through 300 billion. The extension tests the initial heights, not the separate recovery and exterior hypotheses.
* The [gap table](llrr_lap_range_evidence/height_gaps.csv.gz) includes every gap with a positive current-tolerance prefix. `opening` is the clock after the opening departure and `closing` is the next fresh arrival. Other times are relative. `peak_U` and `online_U` are the heights at the respective maximum **ratios**. `held` and `faded` give the exact square split. `raw_live` and `raw_drop` give $A,B$. `raw_back` instead measures a capped drop from the last attaining score. `full` is the maximum unrestricted $Q$, with −1 for an unreported zero-final-height gap. `adjacent` includes both orders of each pair on consecutive parallel lines. `released1` and `released2` count width changes erasing one and two units. `flat_gain` measures the largest rise at constant touched population.
* The [line data](llrr_lap_range_evidence/height_lines.csv.gz) cover the six inspected gaps and gaps with $U\ge3000$ or $U^2\ge10s$. Axis 0 is a column and axis 1 a row. `from` is zero for an opening rise or the previous low clock for a recovery. `end` is the first attaining clock. The [shared-cut audit](../scripts/height_pairs.cpp) snapshots the two one-way counts and verifies the signed formula. [Split endpoints](llrr_lap_range_evidence/height_parts.csv) and the [summary](llrr_lap_range_evidence/height_summary.txt) give the coverage and final state.

For a full serial replay, use the two pinned Atlas inputs from the [radial reproduction instructions](llrr_radial_expansion.md#evidence-and-reproduction) and a fresh output path. From the repository root run

```sh
lake build
lake env leanchecker -v
bash scripts/height_replay.sh "$joint" "$gaps" "$out"
```
