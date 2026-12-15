# How heavy suppliers reach light sites

**An older pair can open, miss a line contact and close without the ant touching a single light site in between.** This happens on the blank LLRR walk. In the gap at opening area 1,166,318, six records force seven heavy selections. All eight candidates have wholly heavy excursions, even after including both endpoint pieces.

Lean proves a different spatial constraint. A wholly heavy excursion belongs to the heavy component of the origin. The ant must visit light sites around that component elsewhere in the gap. When an excursion does reach light territory, we can charge it to a boundary crossing and count explicitly how often the same crossing is used.

## Which visits count?

Use the same [older openings and frequency test](llrr_older_openings.md) throughout. The two discovery departures are excluded. Write $N(c)$ for the number of departures at $c$ in this gap, $s_{32}$ for the number of sites with $1\le N(c)\le32$, and *heavy* for $N(c)>32$. Sites with zero departures are excluded from both classes. The grid graph here uses the four side neighbours. Let $K$ be the heavy component of the origin, empty when the origin is light or absent. Its boundary consists of the light neighbours of $K$. Write $B$ for their number.

On a line and piece entered at zero deficit, let $h$ count older outward matches at heavy sites and $q$ count all opposing inward matches. The heavy part of the older gain is $H=\sum(h-q)_+$. Keep all $h$ candidates on each active record $h>q$, including those which could be cancelled. The resulting spatial tests give the candidates every available site before deciding which ones to keep.

For each candidate, $u$ is its opening departure and $v$ is the next departure at the same site. Call $[u,v)$ its excursion. It is **dark** if every departure site is heavy in the gap, and **lit** otherwise. This differs from asking whether the closing lap alone sees light. For example, at area 298,634 all seven forced units close on pieces with no light sites, but three of the nine candidate excursions do see light.

On a record with $d$ dark candidates, the least and greatest possible numbers of dark selections are $(d-q)_+$ and $\min(d,h-q)$. The minimum spends opposition on dark candidates first. Write $D$ for the sum of the minima and $Q$ for the opposition left over on active records after doing that. If $I$ counts all lit candidates on these records, then

```math
H+Q=D+I.
```

Here $Q$ is local to this calculation. It is unrelated to earlier reflection costs.

## Why the origin matters

[HeavyAccess.lean](../TurmiteLean/Parity/HeavyAccess.lean) and [HeavySuppliers.lean](../TurmiteLean/Parity/HeavySuppliers.lean) recover the actual clocks from the previous `suppliers` test. The opening precedes the last contact on the line and has the opposite lap parity to the closing. The difference of lap indices is at least three. So the excursion includes at least two whole laps between north-facing returns to the origin. The endpoint poses agree because the adjacent reads use the same rotor and make the same exit. All of this allows partial first and last pieces.

If the excursion is dark, following the walk forward and backward from the origin shows that **every** site on it lies in $K$. A corner of the excursion with its north and east neighbours absent exists by the [closed-pose extremal visit lemma](../TurmiteLean/Parity/NonRepetition.lean). It is used at most twice during the excursion. That same site must therefore have **at least 31 other departures** before or after the excursion in this gap.

A stronger local inequality from [HeavyNeighbours.lean](../TurmiteLean/Parity/HeavyNeighbours.lean) applies to *any* physical interval, even with unequal endpoint poses. For two adjacent sides and their neighbours $x,y$ at $c$,

```math
N(c)\le 2\bigl(N(x)+N(y)\bigr)+6.
```

The checkerboard assigns one side to arrival and one to departure. Avoiding both forces a particular rotor. In the cyclic LLRR word, at most two extra reads can use that rotor. Lean telescopes a credit taking values from zero to two. Interior visits using the other rotor charge the preceding clock at the arrival neighbour or the following clock at the departure neighbour. Removing the two endpoint clocks of the interval accounts for the remaining slack.

At a heavy site the two neighbours therefore have at least 14 departures between them. For the corner above, all 14 are outside the excursion. More generally, choose any quadrant and step to the busier of its two neighbours, breaking ties consistently. Repeat while heavy. A signed diagonal coordinate increases by one at each step and the gap is finite. [HeavyRoutes.lean](../TurmiteLean/Parity/HeavyRoutes.lean) proves that the route ends at a site $z$ with **seven to 32** departures. For a path of $j$ edges it also proves

```math
N(c)+2\le 4^j\bigl(N(z)+2\bigr).
```

These are paths in the footprint. The ant need not follow their edges in this order. From inside $K$ they end on its boundary. Opposite quadrants give distinct endpoints. Different starting sites can share them. At area 1,166,318 the eight candidates start at four sites, yet all their greedy routes end at just $(22,24)$, $(22,-25)$, $(-18,-25)$ and $(-18,24)$.

## What can be charged to the boundary?

Assume the origin is heavy. Every lit candidate meets the boundary. For a supplier outside $K$, the ant must meet the boundary on the way to the origin and again on the way back. These are distinct clocks, possibly at the same site. Even without the heavy-origin hypothesis, two separate light clocks are required for an exterior supplier.

Let $F$ count the lit candidates supplied outside $K$. Let $P$ count distinct boundary departure clocks strictly inside at least one lit interval, and $w$ the largest number of lit intervals simultaneously open at such a clock. Both are zero for an empty list. [HeavyBoundary.lean](../TurmiteLean/Parity/HeavyBoundary.lean) and [HeavyBudget.lean](../TurmiteLean/Parity/HeavyBudget.lean) give

```math
I+F\le wP,\qquad P\le32B,\qquad
H+Q+F\le D+wP\le D+32wB,\qquad B\le s_{32}.
```

The proof counts incidences of intervals with boundary clocks in both orders. [HeavyPacking.lean](../TurmiteLean/Parity/HeavyPacking.lean) also gives a width-free bound for one exterior supplier. Its consecutive-read intervals with distinct opening clocks cannot overlap in their interiors. It can therefore supply at most 16 times the number of distinct light sites on those excursions.

The canonical partition gives physical witnesses for every eligible site. The aggregate inequality holds for any labelling by qualifying spans with the stated boundary and overlap conditions. The existence proof need not choose a unique span when the same site appears repeatedly. The replay uses each record’s own opening and closing clocks. The Lean arithmetic checks below do not certify extraction of those clocks.

| Opening area | $H$ | $D$ | Lit candidates $I$ | Exterior $F$ | $B$ | $P$ | $w$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 368,482 | 188 | 30 | 236 | 5 | 5,202 | 129,959 | 31 |
| 1,166,318 | 7 | 7 | 0 | 0 | 337 | 0 | 0 |
| 1,434,966 | 287 | 12 | 442 | 15 | 5,202 | 144,013 | 48 |
| 1,802,580 | 694 | 9 | 1,233 | 32 | 18,944 | 487,782 | 104 |
| 2,538,664 | 767 | 30 | 1,374 | 31 | 32,717 | 829,803 | 91 |
| 3,830,724 | 14 | 8 | 6 | 0 | 113 | 100 | 2 |

At 2,538,664 the exact incidence count is 32,282,803. A single trip can cross the boundary many times, and a single crossing can serve many trips. The proven linear bound is very loose here.

## How much area is available?

The [older census](llrr_lap_range_evidence/older.csv) has 81,625 completed gaps with a return by 120 billion physical steps. The two new scans run from blank through the last positive heavy row at step 119,995,425,761. They select all 26,118 gaps with $H>0$. The other completed gaps have $H=0$ by the earlier census. The unfinished gap is excluded. The older scan's split at 60 billion steps is retained in the summary. The spatial tests were developed while inspecting these runs, so neither range is a fresh validation set.

Count each light site once per gap. Write $A$ for the union of light sites on the exact candidate excursions, and $U$ for the light area of those excursions extended to the beginning of their opening pieces and the end of their closing pieces. This includes the intervening line contacts. Separate excursions can still leave holes in time.

| Light area available for $H^2$ | Gaps with no such sites | Gaps with less than $H^2$ |
| --- | ---: | ---: |
| Closing pieces | 1,862 | 2,413 |
| Opening and closing pieces | 746 | 908 |
| Exact excursions $A$ | 753 | 883 |
| Whole pieces $U$ | 614 | 719 |
| All light sites $s_{32}$ | 0 | 0 |

**Every gap with $H\ge24$ has $H^2\le A$ in this sample.** The largest $H$ missed by the exact excursions is 23, at area 3,890,988. Its excursions supply 257 sites against a requirement of 529. The boundary alone has 5,706.

Out of 403,823 forced heavy units, 111,261 close on wholly heavy pieces. Even after spending opposition to minimise dark selections, at least 68,009 units require wholly heavy excursions. A closing piece and an excursion are different time intervals. A trip can reach light territory in an intervening lap even when the closing piece is wholly heavy.

**One ring can be too small even when combined with the intervening walk.** The test $H^2\le\max(A,B)$ fails at areas 2,398,142 and 3,830,724. For the first, independently counting the union gives 507 distinct light sites for a requirement of $22^2=484$. For the second, the requirement is $14^2=196$. The 103 sites on the exact excursions and 113 on the boundary overlap in 54 sites, giving only 162 distinct sites. Even adding the rest of the opening and closing pieces gives only 171. The gap has 360,878 light sites in all. Its closing step is 50,137,015,626.

For a second ring count the additional light sites adjacent to the first ring, excluding the first ring itself. Let $B_2$ denote the total size of these two disjoint rings. Both $U$ and $B_2$ count subsets of the light pool. Every positive row passes the following stronger local test.

```math
H^2\le\max(U,B_2).
```

Using a maximum avoids double counting shared sites. The whole pieces alone suffice except in 719 gaps. In the example at 3,830,724 the second ring adds 96 sites, bringing $B_2$ to 209. All measured first-ring sites had at least seven departures, and the smallest measured origin count was 111. The general quadrant lemma guarantees a medium endpoint on each route. Whether every boundary site has this property is open.

**What remains open.** The two-ring test is a finite observation. Neither the crossing bound nor the measured exception disproves or proves an eventual square law. Even proving $H^2\le s_{32}$ would leave the light contribution $L=V-H$ to control jointly with $H$ in the earlier sufficient test $35(3L^2+4H^2)\le132s_{32}$.

The next question is how often the ant can turn back into the heavy component immediately after reaching its boundary. Separate these short returns from visits that reach a second ring site. Count distinct outward exits there and the number of older record intervals that share each exit. That would test whether the LLRR turn cycle can limit both repeated use of the boundary and the simultaneous claims on a crossing.

The [follow-up on immediate returns](llrr_ring_turns.md) proves which local turns force a crossing. It also checks that the exceptional gap can be covered by assigning second-ring sites to distinct trips when both ends are available.

## Verification and reproduction

[HeavyWitness.lean](../TurmiteLean/Parity/HeavyWitness.lean) checks the finite arithmetic on [all positive heavy rows](llrr_lap_range_evidence/heavy.csv), including the exceptional areas for the one-ring tests and the joint count at 3,830,724 from the [independent cases](llrr_lap_range_evidence/heavy_cases.csv). The [summary](llrr_lap_range_evidence/heavy_summary.txt) separates the original and extension ranges and records the input hashes. The counts of sites, turns, contacts, components and intervals come from external replays. No step of the kernel check simulates 120 billion moves.

The [phase replay](../scripts/heavy_access.cpp) selects positive rows from the full [older openings scan](llrr_older_openings.md#verification-and-reproduction), finds the opening by area and checks the closing clock against the board, and scores matches from the symbol phase. The [boundary scan](../scripts/heavy_frontier.cpp) uses the previous compact census independently of the matching counters. The [direction audit](../scripts/check_heavy_access.cpp) reconstructs alignment from adjacent turns and lap parity on the [four archived tapes](llrr_flexible_alignment.md#reproduce) and seven windows found by a second board implementation. Areas 64 and 204 are zero controls. The [comparison script](../scripts/summarize_heavy.py) checks their shared fields, group sizes and clocks and the [3,465 candidate rows](llrr_lap_range_evidence/heavy_offers.csv).

In `heavy.csv`, `dark` refers to the closing piece only. `empty_min` and `empty_max` count dark selections using the exact excursion. `close` and `both` count distinct light sites on closing pieces and on the union of opening and closing pieces. `excursion` and `union` are the exact and whole-piece counts. `origin` is the departure count there, `component` is the size of $K$, `frontier` is $B$, `medium` counts the boundary sites with at least seven departures and `outer` is the additional light ring. The detailed cases use `with_rim` and `hull_rim` for actual unions with the medium boundary. On the nine positive cases this is the full boundary. The candidate rows give gap-relative piece numbers, absolute departure clocks `from` and `to`, and the four route lengths, endpoints and final counts. Ties go to the first of the ordered directions NE, ES, SW and WN for the columns labelled `ne`, `se`, `sw` and `nw` respectively.

From the repository root, with a fresh output directory, use the existing full older scan and archived direction tapes.

```sh
out=out/heavy
ev=docs/llrr_lap_range_evidence
mkdir -p "$out/scan" "$out/boundary" "$out/audit"
c++ -O3 -std=c++17 scripts/heavy_access.cpp -o "$out/scan/run"
c++ -O3 -std=c++17 scripts/heavy_frontier.cpp -o "$out/boundary/run"
c++ -O3 -std=c++17 scripts/check_heavy_access.cpp -o "$out/audit/check"
"$out/scan/run" out/older/scan/older.csv "$out/scan/pieces.csv" > "$out/scan/access.csv"
"$out/boundary/run" "$ev/older.csv" > "$out/boundary/frontier.csv"
"$out/audit/check" out/flex/tapes "$out/audit/offers.csv" > "$out/audit/examples.csv"
python3 -B scripts/summarize_heavy.py "$out/scan" "$out/boundary" "$out/audit" "$ev" "$out/report"
for f in "$out/report"/heavy*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
