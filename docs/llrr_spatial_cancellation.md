# How neighbouring LLRR sites cancel

**Reinforcing pairs at two sites fed by a common predecessor cancel exactly when their opening rotors agree.** This gives a local mechanism. The measured saving also depends on *when* each group reaches its maximum and minimum. Both effects matter in the hardest example below.

For the blank orbit, all 2,838 recorded long gaps above opening area 94 admit either of these tests.

- Put a boundary every 32 eligible slots, with the central interval covering slots $-16$ through $15$.
- Use intervals of **at most 15** slots and allow their lengths to vary along a line. This limit is sharp for consecutive intervals on this sample.

No fixed offset of the 16-slot grid works on the whole sample. One gap even defeats choosing the best offset on each line separately. These are results of replay and finite arithmetic. **It remains open whether $C\le 2(m-s)$ for all sufficiently large gaps.** The local rule by itself permits unbounded bias.

## What is being bounded?

A gap starts just after a discovery departure and ends just before the next one. Let $m$ be its opening footprint area and $s$ the number of distinct sites from which the ant departs in the gap. On each site start pairs at phase 0 or 2 of LLRR. An initial unmatched read at phase 1 or 3 is skipped. Score a pair of identical exits at the second departure, with east and north positive, west and south negative. Opposite exits score zero. The [lap parity theorem](llrr_single_pass_bias.md) characterises these cases by the parity of the two lap indices.

For any group $G$ on a line let $F_G(t)$ count its signed completions up to physical prefix $t$, including the empty prefix. Write $W(G)=\max F_G-\min F_G$. Summing $W$ for whole lines gives $C$. The previous [range proof](../TurmiteLean/Parity/SinglePassPairs.lean) gives

$$C\le 2(m-s)\quad\Longrightarrow\quad s+\lfloor R/2\rfloor\le 2m,\qquad P\le 2m\ \text{on every slice}.$$

Only one checkerboard colour departs horizontally on a column. The other departs vertically on a row. Consecutive eligible sites are two lattice spacings apart. The slot is $\lfloor y/2\rfloor$ on columns and $\lfloor x/2\rfloor$ on rows. An empty position still consumes a slot. A width $w$ and offset $d$ give the label $\lfloor(\mathrm{slot}+d)/w\rfloor$. Write $B_w(d)$ for the sum of the separate group widths.

## What the dynamics enforces

Suppose two aligned pairs at distinct sites reinforce and their opening arrivals came from the same cell. The [predecessor theorem](../TurmiteLean/Parity/SinglePassPairs.lean) puts each pair's closing arrival at that same source. The [spatial lemmas](../TurmiteLean/Parity/SpatialCancellation.lean) then give the following facts for the physical walk.

1. The receivers are consecutive eligible slots on the same line. Their incoming headings are opposite. Equal opening rotors give opposite exits, different rotors give identical exits. This concerns two signed contributions. The time between their completions can still affect a prefix range.
2. Two successive aligned pairs at one receiver reinforcing in the same direction must take two arrivals from each neighbour, with the source reflected through the receiver after the first pair.
3. If the ant leaves a source, then makes three equal turns, it returns to that source. When both source departures are in the same canonical lap, the second must feed the other receiver. Reusing the first exit would repeat an itinerary half-edge. This excludes a fourth equal turn there. The lemma requires both departures to be inside the lap.

These claims use the one-ant walker and the existing block-aligned lap theorem. Positive receiver times ensure that a supplying departure exists. The blank start is block aligned.

The [independent tape check](llrr_lap_range_evidence/spatial_tapes.csv) compares each completion with the preceding completion supplied by the same cell. In the 194,005-lap example, the receiver changed 4,505,037 times. Of these comparisons, 2,156,445 had opposite signs (47.9%). Comparisons can overlap, so this measures frequency. The same tape contained 6,567,888 instances of the three-turn transfer within laps, counting all source departures. These use the entire surrounding discovery gap, including its partial laps.

### Why switching alone cannot choose a width

Consider a local model on two columns. At every round all sites read the same phase, advancing together through 0, 1, 2, 3. A supplier at $(0,2j+1)$ receives from the west and turns north on L, south on R. A receiver at $(0,2j)$ therefore gets arrivals north, north, south, south and always turns west. The other two corners on column $-1$ complete a square. The choice of square shifts after two rounds.

[Lean checks the turns, supply switches and projected score](../TurmiteLean/Parity/SpatialObstruction.lean). Projecting $4n$ such rounds onto any $w$ consecutive receivers starting at slot zero gives width at least $2nw$. This construction uses simultaneous separate square circuits. It is **not a blank trajectory or a sequence of single-ant laps**. It shows why local switching, even with the neighbouring suppliers made consistent, cannot enforce an absolute width cap. The single-lap restriction above identifies information lost in this construction.

## How much does merging save?

Splitting a line allows each group to choose independent high and low prefixes. Lean proves $C\le B_w(d)$, allows line-dependent offsets, and also allows arbitrary partitions of the eligible sites. Thus a successful partition pays for the original signed-pair budget on every subinterval. [Partition bound and transfer](../TurmiteLean/Parity/SpatialCancellation.lean)

Take adjacent groups $A,B$. Choose a high and a low prefix for their union. Let $a,b$ be the changes in the two scores from that low to that high, even if the high comes first. Then $a+b=W(A\cup B)$. The saving has two nonnegative parts.

$$\begin{aligned}
W(A)+W(B)-W(A\cup B)
&=\underbrace{|a|+|b|-|a+b|}_{\text{opposite changes}}\\
&\quad+\underbrace{W(A)-|a|+W(B)-|b|}_{\text{loss from common times}}.
\end{aligned}$$

The second part counts the range the children give up when both must use the parent's two times. The split can depend on ties. The replay uses the **first** high and first low, and the identity holds for any joint extremizers. The first term measures opposition across an entire interval, including contributions from different predecessors.

### The gap at area 430,988

Opening clock 1,192,190,972 has $s=313{,}811$ and $2(m-s)=234{,}354$. Joining pairs of unshifted 16-slot groups gives the centred 32-slot grid.

| Grouping | Sum of widths |
| --- | ---: |
| Individual sites | 574,377 |
| By actual supplying cell | 540,859 |
| Unshifted 16 | 279,384 |
| Best single offset for 16 | 259,449 |
| Best 16 offset separately per line | 240,690 |
| Merge just the two central 16-slot groups on each line | 241,274 |
| Unshifted 32 | 237,384 |
| **Centred 32** | **212,917** |
| Whole lines, $C$ | 115,112 |

The merger saves **66,467**. Opposite changes contribute 30,920 and the loss from common times contributes 35,547. Neither alone covers the deficit of 45,030. Merging only across the origin also falls short. [All offsets](llrr_lap_range_evidence/spatial.csv) · [Merger decomposition](llrr_lap_range_evidence/partitions.csv)

## Where should the cuts go?

Number the eligible slots on a line starting at zero. Let $D(j)$ be the minimum cost of covering the first $j$ slots with groups of at most $w$ slots. If the last group starts at $i$, its cost $W_{i,j}$ is the prefix range for slots $i$ through $j-1$. For $j$ positive, choose the cheapest final cut.

```math
D(0) = 0, \qquad
D(j) = \min_{\max(0,j-w) \le i < j} \bigl(D(i) + W_{i,j}\bigr).
```

[Lean proves optimality of this recurrence](../TurmiteLean/Parity/SpatialPartition.lean) over consecutive partitions. It constructs groups of that cost and bounds $C$ by the sum of the final values over lines. The program may omit leading and trailing slots with no completion. Such slots can always be covered separately at zero cost. It retains interior gaps.

Among the 2,838 cases above area 94, grouping by actual predecessor overspends 69 times. Unshifted 16 overspends nine times, unshifted 32 four times. Every fixed offset from 5 through 28 at width 32 passes the sample. For the nine unshifted 16 failures, the second replay computed exact interval minima separately on every line.

| Opening area | Allowance | Unshifted 16 | Best up to 16 | Smallest passing limit tested |
| ---: | ---: | ---: | ---: | ---: |
| 400 | 134 | 176 | 128 | 7 |
| 1,682 | 760 | 796 | 556 | 4 |
| 31,808 | 15,156 | 16,519 | 12,648 | 9 |
| 44,880 | 26,202 | 27,422 | 21,550 | 8 |
| 59,300 | 34,158 | 39,574 | 31,512 | 12 |
| 368,482 | 228,272 | 240,870 | 196,689 | 10 |
| 430,988 | 234,354 | 279,384 | 225,413 | 15 |
| 455,276 | 264,352 | 272,307 | 221,980 | 9 |
| 525,260 | 340,476 | 347,455 | 283,066 | 9 |

At area 430,988, limit 14 costs 234,841 and limit 15 costs 229,939. The first misses by just 487. Across the full sample above 94, the limit of **15** is sufficient and sometimes necessary for consecutive intervals.

- In 2,749 gaps the individual-site range sum already fits.
- In 80 further gaps the [centred 15-slot grid](llrr_lap_range_evidence/remaining15.csv) with shift 7 fits. The closest of these is the 194,005-lap example, costing 1,769,250 against 1,923,380.
- In the nine rows above, variable intervals of length at most 15 fit. At area 368,482 the centred 15 grid would cost 228,914 against 228,272, while adaptive cuts lower this to 200,301.

This minimum concerns a common *upper limit* on interval lengths. It does not require every group to have 15 sites. The lower bound uses optimality of the interval computation at area 430,988. Allowing interleaved groups would change the optimisation problem.

## Evidence and remaining proof obligation

The [original census](llrr_lap_prefix_ranges.md) covered 50 billion physical moves. It recorded 2,842 complete gaps of duration $n>2m+1$. Both the full-line and centred 32 tests overspend at areas 16, 34, 64 and 94. The many shorter gaps already satisfy the raw range test by duration. They were not tested here for the stronger completion inequality. The unfinished final gap is excluded.

[Lean checks the finite arithmetic](../TurmiteLean/Parity/SpatialWitness.lean), including the centred 32 and combined limit-15 exception lists, the match between the nine failures and the adaptive table, and the merger totals. The replay supplies the trajectory, range values and computed minima. The Lean recurrence theorem does not verify the C++ implementation or replay 50 billion moves in the kernel.

The new statements extend the earlier physical half-edge and lap model. They add no manuscript hypotheses. The missing step is to bound the **sum** of spatial costs by twice the untouched area, or to bound $C$ directly. A next step is to trace the two supplied receivers after a three-turn return and bound how long their signed contributions can remain unbalanced. Any estimate from those visits must control both the signs and the separation of the completion times. A universal upper bound on the cost of each individual block would require substantially more than switching.

The [return geometry analysis](llrr_origin_geometry.md) separates a rectangle around the return edge from the exterior. It proves a count bound on the row below the origin and tests how much shorter the exterior groups can be.

## Reproduce

From the repository root, build Lean and run the two replays in order. The first reads the existing gap clocks and pair census, checking the opening and closing discoveries, footprint, touched count, reinforcing count and whole-line range. The second walks to the selected intervals and measures the nine adaptive cases. With the remaining-15 flag it measures the other 80 gaps that need group cancellation. It infers pair alignment by equality of successive turns at each site and checks the costs against the first output. The finite guard border aborts an out-of-window walk. The final optional command uses the [independent direction tapes](llrr_flexible_alignment.md#reproduce).

```sh
lake build
mkdir -p out/spatial
evidence=docs/llrr_lap_range_evidence
c++ -O3 -std=c++17 scripts/spatial_cancellation.cpp -o out/spatial/measure
out/spatial/measure "$evidence/measured.csv" "$evidence/bias.csv" > out/spatial/spatial.csv
cmp out/spatial/spatial.csv "$evidence/spatial.csv"
c++ -O3 -std=c++17 scripts/spatial_partition.cpp -o out/spatial/partition
out/spatial/partition "$evidence/measured.csv" out/spatial/spatial.csv > out/spatial/partitions.csv
cmp out/spatial/partitions.csv "$evidence/partitions.csv"
out/spatial/partition "$evidence/measured.csv" out/spatial/spatial.csv --remaining-15 > out/spatial/remaining15.csv
cmp out/spatial/remaining15.csv "$evidence/remaining15.csv"
c++ -O3 -std=c++17 scripts/check_spatial_tapes.cpp -o out/spatial/check
out/spatial/check out/flex/tapes > out/spatial/spatial_tapes.csv
cmp out/spatial/spatial_tapes.csv "$evidence/spatial_tapes.csv"
```
