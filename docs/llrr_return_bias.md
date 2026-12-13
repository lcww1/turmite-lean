# Cumulative outward bias between returns

**Inward drift can cancel outward gains many laps later.** In the gap at opening area 2,538,664, individual laps supplied 1,468,274 units of positive net drift. Earlier losses on the same line cancelled 1,395,176 of them. Of the 73,098 units left, the line tolerances absorbed 67,906. The aggregate excess at returns was **5,192**.

The [matching audit](llrr_lap_range_evidence/return_matches.csv) used the most recent available inward unit first. It found 187,800 matches across a single return, 740,568 across at least 100 returns, and one spanning 192,011 returns. These are matches between units of signed **line drift**. They do not identify a pair of physical visits to the same cell.

Lean proves exactly how much inward drift must be retained to reproduce a line’s boundary peak. One unit per distinct site on the line worked throughout the 60-billion-step blank census. This last observation is a conjecture about the dynamics.

## What can change at a return?

Use the [outward conventions](llrr_outward_excursions.md#what-one-overflow-forces) and [prefix scores](llrr_outward_peaks.md#what-controls-the-peak). A discovery gap starts immediately after a first-ever departure from a cell and ends just before the next such departure. Split it at north-facing returns to the origin. Include both endpoints, so the first and last lap pieces can be partial. A line is a column for horizontal departures or a row for vertical departures. Omit vertical departures from $y=-1$.

The outward score counts completed aligned LLRR pairs with equal exits, outward positive and inward negative. Carry both the score and the pairing phase through each return. On one line write $F_i$ for the score at boundary $i$, starting at $F_0=0$, and $d_i=F_{i+1}-F_i$. Since a directed departure cannot repeat within a lap, a reinforcing pair can close only on the **first exit from its site** in this piece. A previous half-pair must already be pending.

[ReturnBias.lean](../TurmiteLean/Parity/ReturnBias.lean) proves `lap_drift`. Count the sites where the pending sign and first exit agree outward. Subtract the count where they agree inward. The difference is exactly $d_i$. The order within the piece no longer matters for its final score. It still matters for [peaks between returns](llrr_outward_peaks.md#using-the-order-of-completions).

Write $s_\ell$ for the number of distinct sites on line $\ell$ with a departure during the gap. With $b_\ell=\lfloor s_\ell/8\rfloor$, the quantity of interest is

```math
L=\sum_\ell \left(\max_i F_{\ell,i}-b_\ell\right)_+ .
```

Each line chooses its own maximizing return. The notation $(x)_+$ means $\max(0,x)$.

## How much history matters?

Keep a reserve $r$ of earlier inward drift for each line. Start it at zero. A loss replenishes the reserve up to a capacity $c$. A gain uses it first. For a signed lap increment $d$, accumulate the following unmatched gain and update the reserve.

```math
u=(d-r)_+,\qquad r'=\min(c,\max(0,r-d)).
```

For example, take the increments $+4,-3,+2,-5,+4$. The boundary scores are $0,4,1,3,-2,2$. The true peak is 4. A reserve of 3 lets one unit of the last rise through and gives 5 unmatched units. A reserve of 4 gives the exact answer. Even though the largest fall was 6, only 4 units of it were needed later.

Let $U_c$ be the sum of unmatched gains on a line. It always bounds its peak $h$ from above and decreases or stays constant as capacity increases. The surprising part is the **exact threshold**. Pick any occurrence $t$ of the maximum.

```math
K=\max\left(
  \max_{i\le j\le t}(F_i-F_j),
  \max_{t\le i\le j}(F_j-F_i)
\right),\qquad
U_c=h\ \Longleftrightarrow\ c\ge K .
```

Before the peak, losing credit on a fall forces a later cost because the line must recover to $h$. After the peak, retained credit only needs to cover subsequent climbs. The proof allows ties. Equivalently, without choosing a maximum,

```math
K=\max_{i\le j\le k}\bigl(\min(F_i,F_k)-F_j\bigr).
```

A deep fall matters only to the extent that the score also recovers. [ReturnReserve.lean](../TurmiteLean/Parity/ReturnReserve.lean) proves the update rule and the peak split. [ReturnValleys.lean](../TurmiteLean/Parity/ReturnValleys.lean) proves the test on ordered triples. Repeating a boundary or using the same index twice adds at most zero to the required capacity.

For the late gap, column zero required 416 units. Its tolerance was 103, so a capacity of four times tolerance missed by four. This was the only line in that gap for which four times tolerance was insufficient. The column had 831 touched sites.

## The aggregate bound

For capacities $c_\ell$ fixed throughout the interval, let

```math
T(c)=\sum_\ell(U_{c_\ell}-b_\ell)_+ .
```

[ReturnMatching.lean](../TurmiteLean/Parity/ReturnMatching.lean) proves an exact accounting identity. The sum of all positive lap drifts equals the sum of the earlier inward units used, the units absorbed by the tolerances and $T(c)$. Thus $L\le T(c)$ for **every** choice of capacities. Equality holds if every two-sided dip on each line fits its capacity. This condition recovers the unthresholded peaks as well.

Take $c_\ell=2b_\ell$ and write $T=T(c)$. The physical clipping interval from $-b_\ell$ to $b_\ell$ has that width. Its inward counter can pay for discarded credit, and its outward counter plus the initial tolerance covers unmatched gains. The theorem `physical` gives the unconditional sandwich

```math
L\le T\le O ,
```

where $O$ is total outward overflow at all physical steps, including between returns. The same inequalities hold for larger capacities. The first two numerical columns below are different bounds using no reserve and twice tolerance.

| Opening area | No reserve | Twice tolerance $T$ | Four times tolerance | Site count | Actual $L$ | Full $O$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 368,482 | 144,476 | 1,693 | 1,693 | 1,693 | 1,693 | 1,831 |
| 1,434,966 | 162,506 | 2,488 | 2,488 | 2,488 | 2,488 | 2,752 |
| 1,802,580 | 739,553 | 4,468 | 4,336 | 4,336 | 4,336 | 4,820 |
| 2,538,664 | 1,285,395 | 5,409 | 5,196 | 5,192 | 5,192 | 5,687 |
| 4,236,194 | 1,069,642 | 1,176 | 1,161 | 1,161 | 1,161 | 1,227 |

## Towards the square bound

Use the [earlier decomposition](llrr_outward_peaks.md#from-peak-excess-to-total-outward-overflow) $O=H+V$, where $H$ sums the peak excess at all physical prefixes and $V$ is the extra cost of recovery after inward clipping. Let $J_1$ bound $H$ by one round of cancelling adjacent inward–outward completions inside each lap. Set

```math
D=J_1+V-T=(J_1-H)+(O-T).
```

Both terms on the right are nonnegative. In particular $O\le T+D$. With $s_{32}$ counting distinct sites used between one and 32 times during the gap, [ReturnSquare.lean](../TurmiteLean/Parity/ReturnSquare.lean) proves

```math
T^2\le30s_{32},\qquad 3D^2\le2s_{32}
\quad\Longrightarrow\quad O^2\le40s_{32}.
```

This follows by expanding $6(T^2+5D^2)-5(T+D)^2=(T-5D)^2$. The theorem `eventual_of_returns` feeds these two estimates into the previous large-area or long-gap implication for $64O\le s$. It does not establish either estimate beyond the measured gaps.

### What the census establishes

The [per-gap table](llrr_lap_range_evidence/return_bias.csv) covers 56,598 completed blank gaps with a return through step 60 billion. The other 4,197,939 completed gaps have zero outward overflow by the earlier no-return theorem. The final unfinished gap is excluded. [ReturnBiasWitness.lean](../TurmiteLean/Parity/ReturnBiasWitness.lean) checks the imported numbers by kernel reduction.

- **The boundary test $L^2\le30s_{32}$ passed every row.** The largest measured ratio was about 29.21 at area 1,434,966.
- With twice the tolerance as capacity, $T^2\le30s_{32}$ failed only at area 64. The remainder test failed at areas 94, 290, 452, 528, 796 and 832. All 56,558 measured return gaps above area 832 passed both tests. The two tests are sufficient. The [original square test](llrr_outward_excursions.md#what-was-checked) also passed the seven exceptions.
- With one unit per touched site on each line, the recorded number of lines with $K>s_\ell$ was zero in every gap. The [summary](llrr_lap_range_evidence/return_summary.txt) counts 36,571,949 line and gap combinations with positive required capacity. Of these, 9,118 needed more than four times their tolerance to recover the exact peak.
- The aggregate bound with twice tolerance was exact in 44,456 gaps and summed to 3,043,656 units against 2,989,141 actual boundary excess units. This is a total over separate gaps. It does not assert a uniform percentage error.

**The outstanding question is why so few gains remain unmatched after using earlier inward drift and tolerance.** The shallow-dip condition explains how much history must be retained to count these gains. It cannot control a persistent outward rise. The theorem `monotone_example` gives abstract boundary scores $0,1,\ldots,h$ with zero required reserve and arbitrary peak $h$. There is no claim that this sequence occurs on the blank orbit. A useful next target is the outward first-exit matches on laps that set a fresh line record, since only those laps increase the boundary peak.

The [record-lap analysis](llrr_record_laps.md) follows up on these first exits. It gives the exact gain at a return, proves a restriction on repeat contributors and checks a split bound on the two kinds of record.

## Evidence and reproduction

The [phase replay](../scripts/return_bias.cpp) accumulates the actual aligned pair scores on each line, nets them at returns and tracks the largest fall before the first maximum and largest rise after it. It compares the predicted capacity threshold with seven reserve scans. Omitting zero increments leaves the scores and the repayment calculation unchanged.

The [independent audit](../scripts/check_return_bias.cpp) reconstructs signs from consecutive equal turns and exits on the [four archived tapes](llrr_flexible_alignment.md#reproduce), then uses a separate blank walker for the gap at area 1,434,966. It pairs each positive unit with the latest unmatched negative unit on that line. For each line it measures the largest number of these matches spanning a common return. The resulting sums and maxima agree with the reserve calculation in all five examples. The matching spans depend on the choice of pairing. The extraction of the trajectories, matches and required capacities is external to Lean. The analytic proofs use the existing physical LLRR definitions and add no manuscript assumptions.

In the [detailed examples](llrr_lap_range_evidence/return_cases.csv), `gains` and `losses` count the positive and negative parts of the net lap increments. `records` sums the maxima before tolerance and `absorbed` is the part paid by tolerance. The fields `c0`, `c1`, `c2` and `c4` use capacities of zero, one, two and four times tolerance. `cs`, `c2s` and `c4s` use one, two and four times the line site count. `need` sums $K$ across lines. `before` and `after` sum the two separate swings. `over4` and `overS` count lines exceeding four times tolerance and the site count respectively. `axis` and `line` identify a line with largest $K$ when positive. `extra4_zero` gives the excess cost of using four times tolerance on column zero.

From the repository root with the four tapes in `out/flex/tapes` and a fresh output directory, run

```sh
lake build
ev=docs/llrr_lap_range_evidence
out=out/bias
mkdir -p "$out"
c++ -std=c++17 -O3 scripts/return_bias.cpp -o "$out/scan"
c++ -std=c++17 -O3 scripts/check_return_bias.cpp -o "$out/check"
"$out/scan" 60000000000 > "$out/bias.csv" 2> "$out/summary.txt"
"$out/check" out/flex/tapes > "$out/matches.csv"
python3 -B scripts/summarize_return_bias.py "$out/bias.csv" "$out/matches.csv" "$ev" "$out/report"
for f in return_bias.csv return_cases.csv return_matches.csv return_summary.txt
do
  cmp "$out/report/$f" "$ev/$f"
done
```
