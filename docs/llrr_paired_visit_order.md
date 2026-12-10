# What cancels on the five LLRR plateaus?

Five complete-lap plateaus in the 20–200 million move holdout have more than two failed pairs per opening cell. On all five, cancelling opposite failures **within aligned groups of four visits to the same cell** already brings the count below twice the area. A second test, pairing consecutive failures on each coordinate line, also covers the earlier 64-cell plateau where cancellation within cells is insufficient. The all-scale conjecture is still open. [Original definitions and selection of the plateaus](llrr_paired_departures.md)

## Four visits at one cell

Read local visits in physical time, starting a fresh block at each site's first departure in the interval. In each quartet pair slots 1 and 3, and slots 2 and 4. Two reads apart, the LLRR turn switches from left to right or from right to left. The arrival axis at a cell is fixed. Thus equal arrival headings give opposite exits, and opposite arrival headings give identical exits, a failed pair.

At cell $(0,1)$ in the first later plateau, the ant made the following four departures. Headings describe the direction of travel on arrival.

| Departure clock | 25,158,959 | 25,158,963 | 25,168,539 | 25,168,543 |
| --- | --- | --- | --- | --- |
| Arrival | E | W | W | E |
| Turn | R | R | L | L |
| Exit | S | N | S | N |

Slots 1 and 3 contribute one south-going failure. Slots 2 and 4 contribute one north-going failure. Both use row $y=1$, so their sum is zero. More generally, write $\bar h$ for the heading opposite $h$. The alternating exits $d,\bar d,d,\bar d$ occur exactly when the arrivals are $h,\bar h,\bar h,h$ if the first two turns agree, or $h,h,\bar h,\bar h$ if those turns differ. Lean checks this equivalence for all four opening phases. [Four-visit and lap lemmas](../TurmiteLean/Parity/PairedVisitOrder.lean)

Lap geometry forces some of this structure. Two distinct departures from one cell during one canonical lap have opposite exits. They are on the same axis, and equal exits would repeat the next directed half-edge of the lap. Consequently, an aligned quartet supplied by two visits in one lap and two in another always has zero signed contribution. If the first exits of the two double visits agree, two failures cancel. If they oppose, both pairs succeed. This two-lap configuration accounts for 7,895 of 18,397 alternating quartets on the first later plateau and 43–45% on the other four. Other alternating quartets involve three or four laps. [Physical lap theorem and quartet identity](../TurmiteLean/Parity/PairedVisitOrder.lean)

Let $m$ be opening footprint area, $B$ the raw number of failed pairs, $A$ the number of aligned alternating quartets, and $P$ the sum of the absolute signed failure surpluses, counting east against west by column and north against south by row. Lean proves

$$
P+2A\le B.
$$

The theorem is stated in individual exits, with $2P$ on physical traces. Each alternating quartet retires two failures, and the aligned blocks are disjoint. A separate identity, `failed_net_add_unmatched`, explains what order can affect. Each site's signed failed exits plus its unmatched tail equal the signed sum of all its exits, on each line. Reordering a complete quartet can change which pairs fail while preserving its signed net. For example, both S,N,S,N and S,S,N,N have zero net. The former contains two failures and the latter contains none. [Signed net identity and four-visit bound](../TurmiteLean/Parity/PairedVisitOrder.lean)

## Consecutive failures on a line

Date a failed pair by the physical clock of its second departure. On each column or row, take the failures in that order and group them into disjoint neighbors (1,2), (3,4), and so on. Let $S$ count groups whose two signs agree, summed over lines. Let $O$ count lines with an odd number of failures. Each agreeing group costs two pairs and each odd line leaves one unpaired failure. Lean proves

$$
P\le 2S+O.
$$

In `variation_le_adjacentTraffic`, the bound is the triangle inequality after grouping consecutive completions. The proof reconstructs the clock of each failed pair from the original trace before sorting. The older `failedEvents` list is grouped by site and its list order cannot be used as physical time. Theorems `lineScores_units` and `adjacentTraffic_eq_twice_charge` identify the charges on the physical LLRR walk. [Chronological bound](../TurmiteLean/Parity/PairedVisitOrder.lean)

The two tests below each start from the full set of failures. Their savings can overlap.

| Opening clock | Area $m$ | Raw $B$ | Alternating quartets $A$ | After quartets $B-2A$ | After line neighbors $2S+O$ | Full $P$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 25,158,956 | 44,880 | 105,455 | 18,397 | 68,661 | 50,541 | 12,471 |
| 40,292,396 | 59,300 | 159,540 | 28,288 | 102,964 | 76,502 | 18,562 |
| 55,420,940 | 71,500 | 181,661 | 32,729 | 116,203 | 86,467 | 18,097 |
| 88,586,476 | 94,168 | 250,133 | 46,157 | 157,819 | 117,685 | 22,995 |
| 102,948,508 | 102,620 | 206,214 | 37,469 | 131,276 | 97,716 | 21,006 |
| 332 (earlier witness) | 64 | 171 | 7 | 157 | 119 | 107 |

A diagnostic for visit order keeps each cell's left/right turn slots fixed, then permutes the observed exit signs uniformly among its left slots and independently among its right slots. This preserves both the turn schedule and the directional counts for each turn type. The expected alternating-quartet counts in the five later rows are 12,409, 18,669, 21,621, 30,132 and 25,017, rounded to the nearest integer. The observed counts are 1.48–1.53 times those expectations. These are expectations over local reorderings of fixed data, which need not form a lattice walk. [Calculation and exact window digests](../scripts/measure_paired_visit_order.py)

On the 64-cell plateau, even cancelling every possible opposite failure **at the same cell** leaves 133, above the budget of 128. In completion order there are 54 same-sign groups and 11 odd lines, giving $2\cdot54+11=119$. The interval and its counts $B=171$, $A=7$, 133, 119 and $P=107$ are kernel-checked on the actual blank walk. The five larger rows come from deterministic replay. The line-neighbor test therefore covers all 2,967 measured maximal complete-lap plateaus through 200 million moves. The other 2,961 already had $B\le 2m$, and the neighbor count can only decrease $B$. [Finite witness](../TurmiteLean/Parity/PairedDepartureExample.lean) · [Original sample](llrr_paired_departures.md)

## Why the start of a line matters

The 64-cell plateau sits inside a longer gap between discoveries. The departures at 311 and 1,111 discover cells, and all 799 departures in $[312,1111)$ stay on the 64 opening cells. On this entire gap $P=111$, but fixed neighbor pairing leaves **131**, above the budget of 128. Lean verifies the discovery clocks, confinement and both counts. Thus $2S+O\le 2m$ already fails for maximal physical gaps on the blank walk. [Kernel-checked discovery gap](../TurmiteLean/Parity/PairedDepartureExample.lean)

For any one line, either start pairing at the first completion or leave the first single and pair from the second. Both sums bound that line's absolute net by the triangle inequality. Lean proves that taking the smaller sum **independently on each line** still bounds $P$. The resulting count on the same gap is **121**. It can only improve the fixed-alignment count on the five later plateaus as well. [Flexible alignment lemma](../TurmiteLean/Parity/PairedVisitOrder.lean)

The flexible test covers all 39,029 completed discovery gaps through 20 million moves. Only 47 lasted more than four times their opening area, the minimum duration that could exceed the target. Of those, only the 64-cell gap had more than $2m$ raw failures. The replay excludes the 47,589 trailing old-cell departures after the final observed discovery. [Gap scan](../scripts/measure_paired_visit_order.py)

## What remains to prove

A sufficient target for complete-lap blank plateaus is $2S+O\le 2m$. For example, it would suffice to assign two distinct units of opening-footprint capacity to each same-sign group and one to each odd line, using each cell at most twice in total. The assignment must be able to use geometry outside the generating line. On the 64-cell example column $x=1$ has only eight opening cells but already has 17 net west-going failures. The two-double-visit lemma removes neutral contributions exactly and leaves the order of single visits and their returns across laps as a concrete place to look for such an assignment. For general discovery gaps, the per-line minimum gives a separate candidate. Establishing that it costs at most two pairs per opening cell on average would imply $P\le 2m$ and the $8m^2$ duration bound. Either sufficient test could fail on a longer orbit while the original conjecture still holds. [Column obstruction and conditional quadratic duration bound](../TurmiteLean/Parity/PairedDepartureExample.lean) · [Reduction from chronological charges](../TurmiteLean/Parity/PairedVisitOrder.lean)

## Reproduce

```sh
lake build
python3 -B scripts/measure_paired_visit_order.py --small
python3 -B scripts/measure_paired_visit_order.py
python3 -B scripts/measure_paired_visit_order.py --gap-steps 20000000
```

The default replay starts from blank, checks the opening footprint and north-facing origin pose, checks that each interval contains no discovery, and verifies one SHA-256 digest of the exit directions per interval. It ends at clock 103,847,544, the last closing clock among the six preselected windows. The earlier plateau scan supplies the selection through 200 million. [Replay code](../scripts/measure_paired_visit_order.py)
