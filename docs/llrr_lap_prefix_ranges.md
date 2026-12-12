# How lap returns control the LLRR prefix ranges

In the 55,339,459-move discovery gap around the 194,005-lap plateau, the sum of the physical prefix ranges is **1,249,996**. Sampling the same line counts only at the two gap endpoints and at north-facing returns gives **1,234,941**. The excursions between these samples add 15,055. A double pass through a site in one lap uses opposite exits, so it contributes zero to the signed drift of that lap. Single passes determine what can accumulate across returns. [Physical lap and range proofs](../TurmiteLean/Parity/LapPrefixRanges.lean)

Lean proves the range budget $s+\lfloor R/2\rfloor\le 2m$ for gaps lying in at most two canonical laps, at any footprint area. For arbitrarily many laps it gives a sufficient condition involving only the drift sampled at returns. The condition holds beyond a finite set of small examples in the new replay. Proving it, or the original range bound, for all sufficiently large blank gaps remains open. [Range census](llrr_lap_range_evidence/measured.csv)

A follow-up proves which single passes reinforce each other using the parity of the two lap indices. It bounds the ordinary prefix range in terms of those repeated exits. [Pair law and measurements](llrr_single_pass_bias.md)

## What can happen between returns?

Here $m$ is the opening footprint area, and $s$ is the number of its cells from which the ant departs during the gap. Split the gap at every north-facing return to the origin. Include its opening and closing positions even if they lie inside laps. A segment then consists of a complete lap or a piece of one. All departures use the half-open clock convention.

On a column count east as $+1$ and west as $-1$. On a row count north as $+1$ and south as $-1$. For each line take the maximum of its running signed count minus its minimum, including its value at the gap opening. Summing across lines gives $R$. Using just the segment endpoints gives $B$. Each line has its own extremizing times.

Suppose a segment has $p$ positive and $q$ negative departures on one line. Its drift is $p-q$. An intermediate prefix can exceed the larger of the two endpoint values by at most $\min(p,q)$, since it can use at most $p$ positive departures and must still reach the closing value. The same bound holds below the smaller endpoint value. On each line take the **largest** such minority count over all segments, then sum these maxima over lines to get $H$. This gives

$$B\le R\le B+2H.$$

LLRR dynamics bounds $H$. Within a canonical lap a directed departure from a site occurs at most once. Repeating one would repeat the successor half-edge in the frozen lap itinerary. Checkerboard parity also fixes the exit axis at each site, so each touched cell belongs to just one of the line budgets. Thus **$H\le s$** for the whole gap, regardless of the number of laps. The same argument bounds the prefix range within any one lap piece by one unit per eligible site. Subadditivity gives $R\le 2s$ across two pieces. [Lap capacity, minority bound and two-lap theorem](../TurmiteLean/Parity/LapPrefixRanges.lean)

For any number of laps this proves the implication

$$ B\le 4(m-s)+1\quad\Longrightarrow\quad s+\lfloor R/2\rfloor\le 2m.$$

The $+1$ comes from the floor. The right-hand budget for drift at returns depends on how much of the opening footprint the ant leaves untouched. Lean constructs the partition from the actual return clocks, proves it reconstructs the trace and applies the implication to the distinct departure sites. Its hypotheses are block alignment and containment of the departures in the footprint. The blank field is block aligned. [Physical interval theorem](../TurmiteLean/Parity/LapPrefixRanges.lean)

## How much does the order of the laps matter?

For a second sufficient test, compute each segment's net $d$ on each line. On that line sum the positive drifts, sum the magnitudes of the negative drifts, and take the larger sum. Let $Q$ be the total of those maxima across lines. A difference of two sampled prefixes is a sum over intervening segment drifts, so $B\le Q$ for any ordering of those segments. Lean proves

$$s+\lfloor R/2\rfloor\le s+\lfloor Q/2\rfloor+H.$$

Both $Q$ and $H$ use only the per-line counts from each segment. The inequality survives reordering the segments or the departures within them. The reordered list need not itself be a turmite walk. For genuine lap pieces Lean also proves that deleting both exits at every double-pass site preserves every segment drift. This makes $Q$ computable from the directions of the single passes alone. [Drift and order-independent budget theorems](../TurmiteLean/Parity/LapPrefixRanges.lean)

The large example is the entire physical gap $[24{,}802{,}372{,}946,24{,}857{,}712{,}405)$, comprising 194,007 segments when the two partial laps are included. An independent reconstruction found 28,430,749 single passes and 13,454,355 double passes. Each double pass accounts for two departures. Reconstructing the signed drifts from the single passes reproduced the chronological line counts at every boundary. [Independent tape check](../scripts/check_lap_range_tape.py)

| Whole-gap measurement | Value |
| --- | ---: |
| Opening area $m$ | 2,538,664 |
| Touched sites $s$ | 1,576,974 |
| Sampled range $B$ | 1,234,941 |
| Full range $R$ | 1,249,996 |
| Sum of maximum segment minorities $H$ | 241,643 |
| Order-independent drift budget $Q$ | 3,705,115 |
| Actual $s+\lfloor R/2\rfloor$ | 2,201,972 |
| Upper bound $s+\lfloor Q/2\rfloor+H$ | **3,671,174** |
| Target $2m$ | **5,077,328** |

## Testing the range criterion itself

A blank replay took 50,000,000,000 physical steps. It closed 3,826,309 discovery gaps. In 3,823,467 of them the duration $n$ was at most $2m+1$, which suffices directly because Lean proves $R\le n$ and $s\le m$. The replay measured the remaining 2,842 gaps. It excludes the unfinished final gap, which had accumulated 9,796,194 old-cell departures at the cutoff. The earlier scan used the short test $n\le4m$ for a different quantity, the signed pair surplus $P$. [Replay code](../scripts/scan_lap_ranges.cpp) · [Scan summary](llrr_lap_range_evidence/summary.txt) · [Earlier signed-pair result](llrr_signed_cut_surplus.md)

| Test applied to the 2,842 measured gaps | Opening areas where it exceeded $2m$ |
| --- | --- |
| Actual $s+\lfloor R/2\rfloor$ | 64 |
| Upper bound $s+\lfloor Q/2\rfloor+H$ | 16, 34, 64, 94 |
| Upper bound $2s+\lfloor B/2\rfloor$ | 16, 34, 64, 94, 400 |

The 64-cell exception is kernel-checked on the actual blank walk. In $[312,1111)$ it has $s=64$ and $R=276$, so its range charge is **202** against a budget of 128. Its signed-pair surplus on the whole gap is 111. The earlier exhaustive replay found a maximum of 112 over subintervals. At area 400 the coarser return-drift test gives 808 against 800; retaining the measured minority counts gives an upper bound of 619. [Blank-walk witness](../TurmiteLean/Parity/PairedDepartureExample.lean) · [Earlier subinterval audit](llrr_signed_cut_surplus.md)

All 684 previously published gaps longer than $4m$ reproduced their closing clock, area, touched-site count and $R$. Beyond the earlier cutoff at clock 24,857,712,405, the new scan measured another 670 gaps longer than $2m+1$. All passed even the order-independent test. Its largest charge divided by opening area in this new portion was $3{,}950{,}880/2{,}889{,}326$, about 1.3674. Across all 2,838 measured gaps at areas above 94, the maximum ratio was $2{,}739/1{,}682$, about 1.6284. Lean checks the exception lists and inequalities on the exported rows. Replay supplies their correspondence with the late physical walk. [All measured gaps](llrr_lap_range_evidence/measured.csv) · [Kernel check of the table](../TurmiteLean/Parity/LapRangeWitness.lean)

## The remaining dynamical question

The unknown is how much directional drift the singly visited sites can sustain across laps on an unchanged footprint. One route would bound $B$ in terms of $m-s$ for all sufficiently large gaps. Another would use the distribution of single-pass directions to bound $Q$ while retaining the smaller observed $H$. The observed cutoffs of 64, 94 and 400 are finite-sample results.

The LLRR rotor does impose a cross-lap restriction. If two successive laps both use a cell, its count advances by one or two in each lap. Its rotor must therefore change at least once among the three boundary states. That restriction still permits considerable local drift. At an even site starting in phase zero, consider two single north arrivals followed by a north/south double pass. The exits are west, west, east, west. The double pass cancels and all four reads restore the opening phase, leaving two net westward exits. Repeating these local reads gives arbitrarily large drift in the single-site calculation. The construction makes no assertion about which concatenations the blank walk realizes. An area argument needs to connect the single-pass directions at different sites or restrict which such schedules recur on the actual walk. [Rotor restriction and local calculation](../TurmiteLean/Parity/LapRotorDrift.lean)

## Reproduce

Run from the repository root with the pinned Lean toolchain and a fresh output directory.

```sh
lake build
mkdir -p out/lap-ranges
c++ -O3 -std=c++17 scripts/scan_lap_ranges.cpp -o out/lap-ranges/scan
out/lap-ranges/scan 50000000000 > out/lap-ranges/measured.csv 2> out/lap-ranges/summary.txt
cmp out/lap-ranges/measured.csv docs/llrr_lap_range_evidence/measured.csv
cmp out/lap-ranges/summary.txt docs/llrr_lap_range_evidence/summary.txt
```

The independent census verifier starts at blank again. It alternates horizontal and vertical coordinates, detects first departures, and measures each line's range by the largest signed subinterval sum in either direction. It checks the opening and closing clocks, areas, touched-site counts and physical ranges of the measured rows.

```sh
c++ -O3 -std=c++17 scripts/verify_lap_gap_census.cpp -o out/lap-ranges/verify
out/lap-ranges/verify 50000000000 out/lap-ranges/measured.csv
```

For the independent single-pass reconstruction, use a direction tape from the preceding cut-surplus replay. The initial pose below is at the opening of the full late discovery gap. [Direction-tape generation and digest](llrr_signed_cut_surplus.md#reproduce)

```sh
python3 -B scripts/check_lap_range_tape.py out/cuts/tapes/24802392524.bin 553 -393 0
```
