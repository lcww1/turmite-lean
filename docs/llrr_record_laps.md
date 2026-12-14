# Record-setting laps and outward first exits

**A line sets a new record only when its outward first-exit matches cover both the opposing matches in that piece and the deficit it carried in.** If it succeeds, the next piece begins with zero deficit. To set another record immediately, the line needs a different set of outward contributors.

In the blank LLRR gap at opening area 2,538,664, **846 complete laps and the closing partial lap** contributed. These [847 pieces](llrr_lap_range_evidence/record_pieces.csv) set [2,091 individual line records](llrr_lap_range_evidence/record_lines.csv) on 188 lines. The most productive piece gained 55 units across 11 lines. Those 55 units came from 127 outward matches, less 49 opposing matches and 23 units of deficit.

## The record test

Use the [boundary scores and first-exit rule](llrr_return_bias.md#what-can-change-at-a-return). A gap consists of the steps between consecutive discovery departures, excluding both discoveries. Split it at north-facing returns to the origin. Use a column for horizontal departures and a row for vertical departures, excluding vertical departures on the gate row $y=-1$. The [outward directions](llrr_outward_excursions.md#what-one-overflow-forces) are fixed for each line.

At the start of a piece, let $F$ be the line’s cumulative outward score since the gap opened. Each reinforcing aligned LLRR pair contributes one signed unit when it completes. Let $b$ be the number of distinct sites touched on this line in the **whole gap** divided by eight, rounded down. The threshold $h$ is the larger of $b$ and all previous boundary scores, including the current one. The incoming deficit is $d=h-F$.

A site can complete a reinforcing pair only on its first exit in the piece, and that exit must agree with its pending half-pair. Write $p$ and $q$ for the numbers of outward and inward matches respectively. The new score is $F+p-q$. The positive part of its increase above $h$ is the record gain $g$.

```math
g=(p-q-d)_+,\qquad d_{\rm next}=(d+q-p)_+ .
```

Start with $d=b$. The two recurrences use only the incoming deficit and the first-exit counts. They account for the tolerance just once. Equality $p=q+d$ clears the deficit with no record. A strict excess both sets a record and clears the deficit.

[RecordGain.lean](../TurmiteLean/Parity/RecordGain.lean) proves the test (`advance`), the telescoping sum (`contribution`) and the aggregate identity (`physical_balance`). Let $L$ denote the sum over lines of their maximum boundary excess above tolerance. Summing only over **positive records** gives

```math
L=\sum g=\sum p-\sum q-\sum d.
```

In the late gap, 1,524,072 combinations of line and piece had an outward match. Just 6,179 had $p>d$. Of these, 2,091 still had $p>d+q$. Their total contribution was

```math
13{,}260-6{,}241-1{,}827=5{,}192.
```

For instance, on piece 5,595 column zero entered at 98 with a threshold of 104. It had 14 outward and four inward matches, so it ended at 108. The net increase was ten, of which just four set a record.

## Can the same site keep paying?

[RecordSites.lean](../TurmiteLean/Parity/RecordSites.lean) proves `repeat_requires_exit`. An outward match uses the pending sign at the site. If there is another departure from that site within this piece, it has to be in the opposite direction. Before another outward match can occur, an outward departure from the same site must therefore occur in a strictly intervening piece.

In particular, the outward contributors to consecutive pieces are disjoint. For consecutive records on one line with $s_\ell$ sites, the second deficit is zero, so

```math
g_i+g_{i+1}+d_i+q_i+q_{i+1}\le s_\ell .
```

The theorem `adjacent_total` bounds the combined gain of **any two consecutive pieces** by the number of distinct touched sites across the gap, for a duplicate-free line list. Sites can return later, so this does not give an area bound for arbitrarily many pieces.

The late gap had 11,494 distinct outward sources among its 13,260 outward matches on record lines. If each record selects $g$ of its own sources, at least 302 selected occurrences must come from sites that had already supplied an outward match on an earlier record of that line. This counts previous eligibility even when the earlier record could have selected another witness. Among the 847 pieces, 517 had no first touch anywhere in the gap during that piece. Those pieces contributed 1,993 units.

## Where the records occur

![Heatmaps of record gain on columns and rows by lap piece](llrr_lap_range_evidence/record_map.svg)

Horizontal departures supplied 3,628 of the 5,192 units (69.9%) and vertical departures supplied 1,564. Pieces 90,000 through 94,999 formed the largest of the displayed time bins with 564 units. Time here counts returns, so equal-width bins can span very different numbers of physical steps.

## Why reflected rows can set records together

In the late gap **80 pairs of row records** occurred in the same piece on $y$ and $-1-y$, with $y>0$. They supplied 392 units combined. Shifting the lower partner by one row in either direction gave zero such pairs in this gap. The [comparison](llrr_lap_range_evidence/record_summary.txt) excludes the gate row. It is a measurement on one interval.

There is a structural reason to compare those two rows. [RecordMirror.lean](../TurmiteLean/Parity/RecordMirror.lean) proves that **their raw outward drifts are equal on every complete lap** from a block-aligned reflection-invariant start, including blank LLRR. By the [mirror clock](../TurmiteLean/Parity/OriginMirror.lean), a vertical departure on the upper row corresponds to a vertical arrival on the lower row with the same north or south sign. In a closed lap, signed vertical arrivals and departures on any row sum to zero. The north-minus-south counts on the two rows are therefore opposite. Orienting both outwards makes them equal. The statement does not require the two opening deficits to agree.

Let $G$ be that common raw drift. For each row let $\Delta T$ be the change across the piece in the [inward-signed unmatched correction](llrr_outward_peaks.md#traffic-on-the-two-neighbouring-cuts), with pairing carried from the gap opening. Write $w=2d-\Delta T$ for that row. The theorem `joint_record` gives

```math
2g_{\rm upper}=(G-w_{\rm upper})_+,\qquad
2g_{\rm lower}=(G-w_{\rm lower})_+ .
```

Both rows set records exactly when $G$ exceeds the larger of the two thresholds. On piece 43,754, rows 232 and $-233$ shared $G=6$. Their deficits were 4 and 2 and the corrections changed by 6 and 4. The resulting gains were 2 and 3.

The [five-example audit](llrr_lap_range_evidence/record_mirrors.csv) checks the drift symmetry on complete interior laps. Among the 318 simultaneous record pairs it found, 261 had positive shared drift, 25 had zero drift and 32 had negative drift. In the last two cases it was the change in the unmatched corrections that allowed both scores to rise. The theorem concerns complete laps. A partial piece can have an endpoint correction.

## Two ways to break a record

Write $A$ for the total gain starting exactly at the threshold ($d=0$), and $B$ for the gain starting below it ($d>0$). These letters are local to this note. In the first case any positive net drift counts in full. In the second case at least two more outward than inward matches are needed to make even a one-unit record. In the late gap the first class contributed 3,378 units on 1,313 line records and the second contributed 1,814 on 778.

Let $s_{32}$ count distinct sites with one to 32 departures in the gap. [RecordSquare.lean](../TurmiteLean/Parity/RecordSquare.lean) proves

```math
3A^2\le40s_{32},\quad 3B^2\le10s_{32}
\quad\Longrightarrow\quad
L^2=(A+B)^2\le30s_{32}.
```

Indeed $3(A^2+2B^2)-2(A+B)^2=(A-2B)^2$. This is useful because the two classes require different controls. A line already at its threshold can add units without having to recover any loss. A line below threshold must spend some outward matches on recovery first.

For the full outward overflow $O$, let $H$ be the peak excess over all physical prefixes, $J_1$ its [one-round cancellation bound](llrr_outward_peaks.md#using-the-order-of-completions) and $V$ the cost of reversals. Define $E=J_1+V-L$. Equivalently $E=(J_1-H)+(O-L)$. The first expression uses the previous formula for $V$ in terms of inward clipping. The earlier [return analysis](llrr_return_bias.md#towards-the-square-bound) used a different remainder based on a finite reserve.

The theorem `square_of_records` proves a sufficient joint estimate.

```math
A^2+2B^2+6E^2\le24s_{32}
\quad\Longrightarrow\quad O^2\le40s_{32}.
```

This follows from $O\le A+B+E$ and weighted Cauchy–Schwarz with reciprocal weights summing to $1+1/2+1/6=5/3$. The theorem `eventual_of_records` then gives $64O\le s$ for sufficiently large opening areas or durations under the joint estimate.

### What the census checks

The [phase replay](../scripts/record_laps.cpp) uses every completed gap with a return through step 60 billion on the blank LLRR walk. The 4,197,939 other completed gaps have zero outward overflow by the previous no-return theorem. The unfinished gap at the cutoff is excluded. [RecordWitness.lean](../TurmiteLean/Parity/RecordWitness.lean) checks the [56,598 rows](llrr_lap_range_evidence/records.csv) against the earlier boundary and overflow tables. The final column below gives the left side of the joint estimate divided by $s_{32}$, with a target of 24.

| Opening area | Pieces with records | Line records | $A$ | $B$ | $L$ | $E$ | Joint ratio |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 368,482 | 441 | 867 | 1,166 | 527 | 1,693 | 178 | 9.89 |
| 1,434,966 | 351 | 1,170 | 1,674 | 814 | 2,488 | 334 | 22.63 |
| 1,802,580 | 592 | 1,779 | 2,949 | 1,387 | 4,336 | 632 | 18.59 |
| 2,538,664 | 847 | 2,091 | 3,378 | 1,814 | 5,192 | 771 | 18.28 |

Both separate tests passed every recorded row. The joint test failed only at areas **64, 94 and 452**. These are failures of a sufficient condition. The original [square test](llrr_outward_excursions.md#what-was-checked) passed there. The coefficients were chosen after examining the data. This is a finite test of the proposed estimates, with no proof that the dynamics enforce them eventually.

## Why the preceding returns matter

A gain of at least $g>0$ means that the new score exceeds tolerance and **every** earlier boundary score by at least $g$. In particular every suffix of lap increments ending here must have sum at least $g$. Dropping earlier comparisons can only increase the computed gain.

For a window of $w$ prior scores, one can keep the most recent $w$ boundaries or first remove runs of equal scores on the line and then keep $w$. [RecordWindows.lean](../TurmiteLean/Parity/RecordWindows.lean) proves that removing duplicates in this way always gives at least as sharp an upper bound. Both procedures still use the full cumulative score, the true pairing phase and the full tolerance. The window is a diagnostic for how long earlier high points matter. The exact recurrence needs only the current deficit.

| Comparison window | Late gap upper bound from boundaries | Upper bound after compressing equal scores |
| ---: | ---: | ---: |
| 1 | 39,603 | 39,603 |
| 64 | 19,270 | 7,471 |
| 1,024 | 12,152 | 5,543 |
| 4,096 | 8,695 | 5,357 |
| 65,536 | 5,394 | 5,192 |

These [window comparisons](llrr_lap_range_evidence/record_windows.csv) cover five examples only. The remaining dynamical problem is to control how often outward matches occur when the incoming deficit is already zero. The adjacent-piece restriction forces different contributors on the very next lap. It still allows a site to make a new outward departure and supply a later record.

The [follow-up on zero-deficit records](llrr_zero_deficit.md) separates exact contacts from continuing records, proves a bound on reuse across flat stretches and gives a sharp test for false gains with a capped deficit.

## Evidence and reproduction

The [independent audit](../scripts/check_record_laps.cpp) infers reinforcement from consecutive equal turns and exits at each site on the [four archived tapes](llrr_flexible_alignment.md#reproduce). It also walks from blank to area 1,434,966 on a separate board. [RecordExample.lean](../TurmiteLean/Parity/RecordExample.lean) reads all 847 late pieces and 2,091 line records. The reader checks the threshold against the preceding record on that line and the kernel checks the gains, piece totals and split. The trajectory, completeness of the event list, site attribution and reflection counts are external computations.

In the late files, `piece` counts north-facing returns since the gap opened. Piece 0 is the initial fragment and piece 194,006 the closing one. The interval of physical departure clocks includes `opening` and excludes `closing`. A line row reports the score on entry, the threshold, outward and inward matches, the closing score and gain. `new_sources` counts outward matching sites absent from all earlier records on that line in this gap. `next_lap` counts pairs whose first read occurred in the immediately preceding piece.

In the [selected cases](llrr_lap_range_evidence/record_cases.csv), `candidates` counts combinations with at least one outward match, `above_debt` requires more outward matches than deficit, and `ties` counts equality with deficit plus opposition when there is an outward match. `reused_gain` sums the positive part of gain minus new sources on each record. `hot_gain` uses the same calculation with the number of matching sites used at most 32 times in the gap. Blank `next_lap` and `partial_pieces` fields mean that the separate five-example audit did not cover this row.

From the repository root, with a fresh output directory and the four tapes in `out/flex/tapes`, run

```sh
lake build
ev=docs/llrr_lap_range_evidence
out=out/records
mkdir -p "$out/audit"
c++ -std=c++17 -O3 scripts/record_laps.cpp -o "$out/scan"
c++ -std=c++17 -O3 scripts/check_record_laps.cpp -o "$out/check"
"$out/scan" 60000000000 > "$out/records.csv" 2> "$out/summary.txt"
"$out/check" out/flex/tapes "$out/audit" > "$out/audit/examples.csv"
python3 -B scripts/summarize_records.py "$out/records.csv" "$out/audit" "$ev" "$out/report"
python3 -B scripts/record_map.py "$out/report/record_lines.csv" "$out/report/record_map.svg"
for f in "$out/report"/record*
do
  cmp "$f" "$ev/$(basename "$f")"
done
```
