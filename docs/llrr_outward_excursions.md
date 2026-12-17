# Outward excursions and the cost of revisiting a cut

**An outward overflow forces a separate excursion on that cut. The excursion can stay entirely in heavily used territory.** In one blank LLRR gap the ant stepped west from the origin, turned south, then stepped east across the same cut. Those two far-side cells had 5,601 and 5,602 departures during the gap. Both had already been used before this excursion.

There is still a promising global bound. Write $O$ for the total outward overflow and $s_{32}$ for the number of cells with between one and 32 departures in the gap. Across 60 billion blank steps, even the early exceptions to $64O\le s$ satisfied

```math
O^2\le 40s_{32}.
```

**Update through 250 billion steps.** The pointwise light-site square inequality above [fails twice](llrr_three_credit.md#the-two-failures). Both gaps satisfy the linear target. The [radial expansion proof](llrr_radial_expansion.md) gives a direct lower bound on touched sites and localises the remaining shortage to dense bands. The eventual question remains open.

Lean proves that any fixed constant in place of 40 would suffice for $64O\le s$ eventually. The proof works even with all $s$ touched cells in place of $s_{32}$. The reason is that any positive outward count forces a trip from the opening discovery back to the gate. Only finitely many discoveries can start close to the gate.

## What one overflow forces

Use the [directional overflow definitions](llrr_overflow_growth.md#what-happens-at-a-single-overflow). A gap begins just after a discovery departure and ends just before the next one. The opening area $m$ counts all sites discovered by then, including the opening discovery. The $s$ touched sites count distinct **departure** cells during the gap. A site can be old in the whole walk and new in this gap.

Horizontal departures on column $x$ point outward to the west for $x\le 0$ and east otherwise. Vertical departures on row $y$ point outward to the north for $y\ge 0$ and south for $y<-1$. We omit vertical departures on the gate row $y=-1$. The origin is $(0,0)$ and the gate is $(0,-1)$. The radius of a site is its Manhattan distance $\rho=|x|+|y+1|$ from the gate.

An aligned pair scores when its second exit agrees with its first. On a line with $s_\ell$ touched departure sites, keep the signed balance in the band of radius $b_\ell=\lfloor s_\ell/8\rfloor$ and count each discarded outward unit in $o_\ell$. Then $O=\sum_\ell o_\ell$. On each line with $o_\ell>0$, Lean proves

```math
\#\{\text{outward departures on }\ell\}
\ \ge\ 2(b_\ell+o_\ell).
```

The [pair proof](../TurmiteLean/Parity/OutwardPairs.lean) bounds the two directional counters simultaneously. Even after inward overflow, the outward pairs must cover the initial tolerance as well as the discarded units. Each aligned pair uses two distinct departure times. The theorem `launch_capacity` holds for every physical interval with a duplicate-free list covering its departure sites.

An excursion begins with a step across the outward cut. It ends on first arriving back on the departure line, possibly at another cell. There must be at least two far-side departures before that return because the ant turns at every step. The [excursion proof](../TurmiteLean/Parity/OutwardExcursions.lean) shows the following.

- `charged_excursion` finds a **previous completed excursion** from exactly the same directed edge in this interval. The charged step increases the radius by one. Its own excursion may still be open at the next discovery.
- `separates` and `Excursion.disjoint` show that successive launches on a fixed cut have disjoint far-side times. Across different cuts, excursions can overlap.
- `no_return` in the pair proof gives $O=0$ whenever there is no north-facing return through the gate. This uses the directed-edge uniqueness of a piece of one lap for block-aligned LLRR.

## How often are the same sites reused?

At opening area 94,168 the [example above](llrr_lap_range_evidence/outward_examples.csv) starts at physical clock 88,851,240. The two far-side departures were at $(-1,0)$ and $(-1,-1)$. In the gap at area 2,538,664 there were 5,687 outward overflows from 5,050 distinct sites, including 118 from the origin alone. Of the 5,686 that came back before the next discovery, 5,383 touched no additional departure site and only 125 added at least 64.

The [full counts](llrr_lap_range_evidence/outward_summary.txt) below use **all completed gaps with opening area above 59,300**, including short gaps. The visit limit is always local to a gap. We count from the first departure after the launch through the step crossing back, inclusive. Open excursions are excluded from the last three counts.

| Observation | Occurrences |
| --- | ---: |
| Outward overflow | 3,473,645 |
| Closed before the next discovery | 3,396,423 |
| No first touch in the gap during the excursion | 2,826,793 |
| Just two far-side departures, both already used | 1,264,969 |
| At least 64 first touches in the gap during the excursion | 165,786 |

So 83.2% of the completed excursions added no site to the gap. Counting 64 new sites during each excursion cannot prove the desired inequality.

## Distinct sites across a whole gap

Consider a weaker spatial requirement. Each outward overflow at landing radius $R$ requests 64 different touched sites with at most 32 departures each and radius at least $R-d$. Each site can be used only once across the **entire gap**. The assigned sites need not be in the same excursion, on the same side, or visited later.

For every nonnegative integer $j$, count $N_j$ charged landings with radius at least $j$, with repetitions, and $L_j(d)$ eligible sites with $\rho+d\ge j$. The exact test is

```math
64N_j\le L_j(d) \qquad\text{for every }j.
```

[OutwardPacking.lean](../TurmiteLean/Parity/OutwardPacking.lean) proves `packing_iff` for arbitrary quotas, allowances and duplicate-free pools. Sort the requests by decreasing landing radius and the sites by decreasing reach. If a request fails, there are fewer eligible sites at its threshold than requests that need them. Conversely, any assignment gives all the count inequalities. `events_count` identifies the number of requests before replication with the original outward counter. `outward_bound` yields $64O\le s$ and `budget_of_shells` passes the result to the [earlier sufficient conditions for the total budget](llrr_overflow_growth.md#a-sufficient-bound-on-all-lines-together).

The count test is a characterization of the assignment problem. At $j=0$ it already requires enough sites overall. It does not explain why the dynamics should supply them.

- With $d=0$, 94 gaps above area 59,300 failed even without a visit limit. At area 96,224, one charged landing had radius 201 and only two sites were at least that far out.
- With a limit of 32 visits, $d=12$ worked throughout this range. At area 4,043,992 the minimum was 12. At area 2,538,664 no retreat was necessary and the minimum shell ratio allowed 207 sites per charge.
- With a limit of 16 visits, no amount of retreat worked at areas 94,168 and 1,434,966. The first had 49,443 eligible sites for 50,432 requests. The second had 163,262 for 176,128.

These parameters were examined on the same data. Their optimality outside this census is unknown.

## An eventual theorem with a different hypothesis

[OutwardLimit.lean](../TurmiteLean/Parity/OutwardLimit.lean) separates the effect of the opening area from the missing estimate on overflow. At clock $a$ the ant departs from a fresh cell. The interval starts at $a+1$. It can end at the next discovery or earlier. The area is the size of the deduplicated departure history through $a$.

1. Only finitely many fresh departures lie in any fixed ball. Each cell can have at most one such departure, whether or not the walk visits every cell. Thus the opening radius eventually exceeds every fixed value (`escape`).
2. If $O>0$, the interval contains a return. On the way to the gate the ant must visit each intervening radius. Even charging one step separately for the opening discovery gives $\rho_{\rm discovery}\le s+1$ (`gate_distance`). Consequently for any fixed $R$, all sufficiently late openings with positive overflow have $s\ge R$ (`positive_spread`).
3. For **every** fixed quota $q$ and cap $C$, Lean therefore proves $qO\le s$ eventually whenever $O\le C$ (`eventual_bounded`). Any sequence of exceptions at unbounded opening areas must have unbounded overflow.
4. More generally take $R=q^2 K$. If $s\ge R$ and $s<qO$, then $qK<O$ and $Ks<O^2$ (`large_failure`). Thus a uniform estimate $O^2\le Ks$ implies $qO\le s$ eventually (`eventual_of_square`). This argument works for any fixed finite $K$.

For blank LLRR, `eventual_64` specializes this result to the original list of lines, with an arbitrary visit limit. Its conclusion follows from the pointwise square estimate on the low-use pool whenever either the opening area or the duration is sufficiently large. The area threshold is existential. The duration threshold is explicit but very loose. With $R=64^2 K$, any interval touching at most $R$ sites lies inside the square of radius $R$ around its starting cell. The earlier [box duration bound](../TurmiteLean/Parity/InteriorDuration.lean) gives $n\le R\,\mathrm{layerCap}(4,1+2R)$ in this case.

For $K=40$ the elementary implication already works at **163,840 touched sites**. This is a threshold on $s$, distinct from the empirical cutoffs on $m$. For smaller $s$ the direct test can still pass.

## What was checked

The blank run completed 4,254,537 gaps. The last interval was still open after 943,381 steps and is excluded. Both replays counted 4,197,939 gaps without a return. The other **56,598** are in [the per-gap table](llrr_lap_range_evidence/outward.csv). They include all 7,089 gaps with $n>m$ from the previous census.

| Opening area $m$ | Touched $s$ | $O$ | $64O$ | $s_{32}$ | Minimum $d$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 64 | 47 | 3,008 | 58 | impossible |
| 55,776 | 14,108 | 265 | 16,960 | 13,420 | impossible |
| 85,144 | 45,143 | 567 | 36,288 | 43,262 | 0 |
| 94,168 | 65,285 | 788 | 50,432 | 59,957 | 0 |
| 1,434,966 | 257,670 | 2,752 | 176,128 | 211,935 | 0 |
| 2,538,664 | 1,576,974 | 5,687 | 363,968 | 1,179,592 | 0 |
| 4,043,992 | 541,891 | 40 | 2,560 | 540,306 | 12 |

[OutwardWitness.lean](../TurmiteLean/Parity/OutwardWitness.lean) checks the imported rows by kernel reduction. It verifies $O^2\le 40s_{32}$ throughout. The direct test $64O\le s$ failed 137 times, last at area 55,776. Above the previous study's cutoff of 59,300, all 55,285 return gaps had $64O\le s_{32}$ and a recorded retreat between 0 and 12. At area 64 the ratio $O^2/s_{32}=2209/58$ exceeds 38. Above 59,300 its largest observed value was about 35.74 at area 1,434,966.

**The trajectory, completeness of the census, event counts and optimum retreats are externally computed.** The kernel checks arithmetic on recorded data. It does not replay 60 billion steps or verify the site allocation of each measured gap. The analytic proofs use the existing physical LLRR definitions and introduce no manuscript assumptions.

The open problem is to control $O$ by the square root of the touched area, or more generally to show that $O/s$ becomes small. A useful next test is to separate the maximum outward prefix score above tolerance on each line from the extra charges caused by reversals. In the gap at area 2,538,664, the first component accounts for 5,460 of 5,687 units. A proof for the first component alone would still need to bound the remaining 227. Neither the square estimate nor the other conditions in the [total budget](llrr_overflow_growth.md#a-sufficient-bound-on-all-lines-together) have been established for all late gaps.

The [prefix peak analysis](llrr_outward_peaks.md) gives an exact formula for the second component and bounds the first using adjacent cancellations within each lap. It tests the two costs together on the same census.

## Reproduction

The [phase replay](../scripts/outward_excursions.cpp) uses the opening phases, clips balances and records returns across each cut. The [second implementation](../scripts/match_outward.cpp) starts from blank on its own board, infers alignment from equal consecutive turns at a site, and updates both overflow counters from cumulative signed scores. It allocates the deepest eligible sites first. Both abort on reaching a guard border. [The comparison](../scripts/summarize_outward.py) checks the clocks, areas, site counts, returns, outward counts and three shell ratios for every return gap, then cross-checks the overlap with the previous direction scan.

The [detailed rows](llrr_lap_range_evidence/outward_cases.csv) include all failures of the direct test, all cases requiring retreat with a limit of 32, all cases with insufficient supply at limit 16 and selected examples. `opening` and `closing` are physical clocks, with the closing departure excluded. `qK` is the largest uniform quota with $d=0$ and at most $K$ departures per site. `qall` removes the visit limit. Quotas are recorded as zero for zero demand. `retreatK` is the least nonnegative allowance for quota 64, or $-1$ if insufficient sites exist anywhere. `half_deficit32` records the maximum positive shortfall $R-2\rho$ in the deepest-first assignment, with the same failure sentinel. `initial_peak` sums the positive part of the maximum outward cumulative score minus tolerance over lines. The early examples record the two-step excursion maximizing the smaller far-side visit count among those without first touches. Their last three columns describe the most distant charged landing in the **whole gap**, independently of the short trip.

From a clean output directory under the repository root, run

```sh
lake build
ev=docs/llrr_lap_range_evidence
out=out/outward
mkdir -p "$out"/census "$out"/matching
c++ -std=c++17 -O3 scripts/outward_excursions.cpp -o "$out/phase"
c++ -std=c++17 -O3 scripts/match_outward.cpp -o "$out/match"
"$out/phase" 60000000000 > "$out/census/excursions.csv" 2> "$out/census/summary.txt"
"$out/match" 60000000000 > "$out/matching/matches.csv" 2> "$out/matching/summary.txt"
"$out/phase" 100000000 "$out/short.csv" > "$out/early.csv"
head -n "$(wc -l < "$out/early.csv")" "$out/census/excursions.csv" | cmp - "$out/early.csv"
python3 scripts/summarize_outward.py "$out/census/excursions.csv" "$out/matching/matches.csv" \
  "$out/short.csv" "$ev/overflow_scan.csv" "$out/report"
for f in outward.csv outward_cases.csv outward_examples.csv outward_summary.txt
do
  cmp "$out/report/$f" "$ev/$f"
done
```
