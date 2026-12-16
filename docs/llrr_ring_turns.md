# Immediate returns and the two ends of a trip

**The return leg is essential in the only measured gap where the first ring falls short.** At opening area 3,830,724, the ant needs 83 second-ring sites to complete the square test. The checkerboard allows at most 75 across the boundary in either direction alone. Using both ends, we can assign **89 distinct second-ring sites to 89 distinct completed trips**. Each chosen site is within three steps of a core visit on its assigned trip.

This settles the assignment on the measured records. The uniform claim for sufficiently large gaps is still open.

![First-ring sites and the 89 assigned destinations, coloured by the allowed directions of crossing](llrr_lap_range_evidence/ring_map.svg)

## What is being counted?

Keep the [heavy-supplier definitions](llrr_heavy_access.md). A discovery gap excludes both discovery departures. A site with 1 to 32 departures in that gap is light, and one with more than 32 is heavy. The heavy component $K$ of the origin uses side adjacency. Ring one consists of the light neighbours of $K$. Ring two consists of light neighbours of ring one outside ring one. Write $B$ for the size of the first ring, $S$ for the size of the second and $B_2=B+S$.

At each active older record with $h$ heavy candidates and $q$ opposing matches, $h>q$. The forced heavy demand is $H=\sum(h-q)$. The area $U$ counts distinct light sites on the union of the candidate excursions extended to their full opening and closing pieces. This note asks what can cover $H^2$ when $U$ is too small.

A **trip** starts with a departure from $K$ and ends at the first return to $K$. Both clocks must lie in the gap. A trip can use its first and last light sites many steps apart. This interval is different from the older pair's excursion between two reads of the same supplier. The trip count uses the entire gap. No assignment below requires a trip to lie inside a particular older pair.

### Two earlier observations

The [M2 MacBook proof of 13 December](https://github.com/lcww1/turmite-lean/blob/82be5201570733773858f73b07c31b7fd02f968b/docs/m2_last_visit_support_arcs_report.md) recovers side-history parity at a top-right cell from its last visiting lap. That proof requires odd return indices and `BlankReturnDataEq`. Its exclusion of two supporting entry sides also requires the specified three-lap separation after the first single pass. Those hypotheses are unavailable here. The useful idea is to retain the order of reads at each site, even when their physical clocks are far apart.

The [Ryzen trillion-move study of 14 December](https://lcww1.github.io/turmite-field-atlas/studies/paired-growth/trillion-r10/) recorded visits home facing north for `RLLLLRRRRR`. In its completed waits, 38 starting on sides congruent to 2 modulo 4 had exactly one such visit, and 37 starting on multiples of four had at least two. That observation suggests cutting a long interval at actual returns and examining both ends. Here the return set is the whole heavy component, with no heading constraint. The Ryzen rule and its side-length observations do not enter the LLRR proof.

## What limits immediate returns?

An immediate return follows $K\to c\to K$ at a light boundary site $c$. The ant always turns through a right angle, so the two core neighbours used are different and adjacent. This leaves two possibilities.

* An **elbow** has exactly those two core neighbours. The checkerboard assigns one to the entry axis and one to the exit axis.
* A **bay** has three or four core neighbours. If all four are in the core, every interior read returns immediately.

For one elbow, let $R$ be immediate returns, $Z$ visits with neither neighbour in the core, and $T$ visits with exactly one neighbour in the core. Include only visits whose preceding and following departure clocks lie in the gap. The same rotor sends both possible entries back to their own side of the boundary. The other rotor sends both through it. In the LLRR cycle these classes alternate in blocks of two.

[RingTurns.lean](../TurmiteLean/Parity/RingTurns.lean) proves the exact identity

```math
R+Z+p_{\rm end}=T+p_{\rm start},\qquad
0\le p_{\rm start},p_{\rm end}\le2.
```

When the return rotor is left, the credits at phases 0, 1, 2 and 3 are $2,1,0,1$. For right they are $0,1,2,1$. Only departures at this site advance the credit. Consequences proved in [RingCapacity.lean](../TurmiteLean/Parity/RingCapacity.lean) include

```math
\bigl|R+Z-T\bigr|\le2,\qquad R+Z\le16,\qquad T\le16.
```

At 32 interior visits the start and end credits coincide. More locally, **two reads after an immediate return at an elbow, a through visit is compulsory**. The extra neighbour may be another first-ring site, a second-ring site or a heavy site in a different component. The rotor alone does not specify which one.

In the exceptional gap the [site ledger](llrr_lap_range_evidence/ring_sites.csv) has 42 elbows, one three-neighbour bay and one four-neighbour bay. The elbows contributed 386 immediate returns, 253 exterior-to-exterior visits and 647 through visits. Site $(-10,-14)$ contributed 18 immediate returns among 31 visits. The site $(7,3)$ returned immediately on all 32 visits. The two-read restriction therefore cannot be applied indiscriminately around the boundary.

## How often does a trip go farther?

In the [previous census](llrr_lap_range_evidence/heavy.csv) through 120 billion steps, 26,118 completed gaps had positive heavy demand. Of those, 719 had $U<H^2$. The following counts refer only to those 719 gaps.

| Outcome after leaving the core | Occurrences |
| --- | ---: |
| Immediate return through an elbow | 560,348 |
| Immediate return through a bay | 423,669 |
| Returned after multiple first-ring visits and stayed in that ring | 571,662 |
| Reached ring two before returning | 767,622 |
| Reached detached heavy territory and returned without touching ring two | 9,410 |
| Gap ended before the return | 719 |
| **Total departures from the core** | **2,333,430** |

There were 984,017 immediate returns. In 352 of the 719 gaps, some site had a run of 32 immediate returns in its own read order. Large trip counts alone can therefore be misleading. At the exceptional gap, 1,320 departures produced 1,319 completed trips, including 551 that reached the second ring. Distinct destinations are much scarcer.

## Why direction and one extra step matter

A site's checkerboard colour fixes the axis on which it can be entered. If it is even, it can be entered from the north or south and left to the east or west. At an odd site these axes exchange. [RingPorts.lean](../TurmiteLean/Parity/RingPorts.lean) proves that every crossing from ring one must use an entry side of the destination. A crossing back to ring one must use an exit side. This argument also covers trips that spend a long time outside.

Among the 89 assigned sites, 21 have only entry sides facing ring one, 21 have only exit sides facing it and 47 have both. There are 96 second-ring sites in the whole gap. Even granting all seven remaining sites to either proposed direction, **at most $96-21=75$** can be covered in that direction. The actual directed counts are 72 outward and 71 inward. All 96 have a crossing in at least one direction.

For a stricter test use only **completed** trips. From either end walk towards the interior of a trip through first-ring sites, stopping at the first site outside that ring. Accept it only if it belongs to ring two. Ignore that end if a detached heavy site intervenes.

| Allowed number of first-ring reads from the chosen end | Outward sites | Return sites | Distinct union | Sites on at least two trips |
| --- | ---: | ---: | ---: | ---: |
| Exactly one | 41 | 41 | 41 | 41 |
| One or two | 67 | 67 | 89 | 88 |
| Up to three | 68 | 68 | 89 | 88 |

The sets in the first row coincide. The second row gains 48 destinations by allowing one extra first-ring step. A two-read leg follows $K\to B\to B\to S$ or the reverse. The two intervening turns must be opposite. Equal turns trace three sides of a unit square, leaving the outer site adjacent to the core. That would put it in ring one.

[RingLegs.lean](../TurmiteLean/Parity/RingLegs.lean) proves a further constraint on recurrence. If the same ordered pair of boundary cells serves another successful three-step leg, both rotors must have changed or neither may have changed between the corresponding reads. In particular, two increments at one cell and zero modulo four at the other rule out that retry. Synchronous changes alone do not guarantee that the resulting walk reaches ring two.

## Can the trips be assigned without reuse?

Yes for these data. The qualifying ends come from 543 different completed trips. A trip offers at most two sites, since each end has a unique first site beyond ring one. We must choose at most one of them.

[RingChoice.lean](../TurmiteLean/Parity/RingChoice.lean) proves a general assignment lemma. Give each target site two options. If each trip identifier occupies at most two slots over the entire list, all the sites can be assigned distinct trips. The proof contracts the first pair into a single identifier in the remaining rows. At most two occurrences of that merged identifier remain. Induction assigns the shorter list, leaving at least one identifier free for the first row. A site can use the same identifier in both slots when that trip is reserved exclusively for it.

For the exceptional gap, $(9,1)$ has only one qualifying trip. In the [trip table](llrr_lap_range_evidence/ring_trips.csv) it is row 636, counting from zero. The ant leaves the core at step 50,136,857,367, reaches $(9,2)$ two steps later and then $(9,1)$, and returns to the core at step 50,136,857,373. Reserving this trip for $(9,1)$ still leaves two different options for each of the other 88 sites. The [choice certificate](llrr_lap_range_evidence/ring_choices.csv) includes a concrete assignment as well.

[RingTrips.lean](../TurmiteLean/Parity/RingTrips.lean) proves that different trip starts have disjoint interiors, both end sites are physically in ring two when present, and distinct assigned sites count against its area. It also proves $B_2\le s_{32}$. These are statements about the actual LLRR walk, with the same departure clocks as the earlier work.

Here is how much of the previous area argument needs the new assignment.

| Part of the positive-heavy census | Gaps | Sufficient area in those rows |
| --- | ---: | --- |
| Whole pieces suffice | 25,399 | $U$ |
| Whole pieces fall short but ring one suffices | 718 | $B$ |
| Also need ring two | 1 | $B+89=202$ for $H^2=196$ |

The maximum in the proposed bound avoids adding overlapping light areas. [RingWitness.lean](../TurmiteLean/Parity/RingWitness.lean) checks all 26,118 rows with **zero** second-ring allowance everywhere except this single case. [RingCertificate.lean](../TurmiteLean/Parity/RingCertificate.lean) verifies the ordered clocks, both options, the explicit injection and the one-direction obstruction from the supplied tables. It also proves that the slot capacities alone give an assignment.

## What remains to prove

A sufficient dynamical statement, given the [heavy demand and whole-piece area](llrr_heavy_access.md#how-much-area-is-available), is the following. Whenever $U<H^2$, find at least $H^2-B$ distinct sites offering two different trip starts each. Interpret the required number as zero if $B\ge H^2$. Use only ends reached through ring one, or reserve a sole trip where the capacity check permits it. The general assignment argument then pays the deficit.

The turn and checkerboard theorems constrain the shape and timing of a successful leg. They give no lower bound yet on how many **different** sites have such legs. No eventual inequality for the blank orbit follows from this finite census. In particular, the measurements motivating the two-ring test are being reused here.

The next test is to follow one lateral edge between first-ring sites through successive visits. Count the times both phases permit a three-step crossing, then distinguish failure to reach that edge from failure to leave it towards a new second-ring site. The paired retry theorem gives a local way to rule out attempts with only one rotor changed. The harder step is to relate successful attempts on different edges to the growth of $H$.

The [follow-up on rotor synchronisation](llrr_rotor_sync.md) proves that every southward crossing of the mirror folds, gives a visit-order test that forces two different destinations and checks a plan for the required 83 sites.

## Evidence and reproduction

The [phase scan](../scripts/ring_turns.cpp) starts from blank and selects the 719 residual gaps by the earlier `heavy.csv`, plus six comparison cases. It reaches the last selected closing clock at step 119,967,399,827. The [independent audit](../scripts/check_ring_turns.cpp) reads the [archived direction tapes](llrr_flexible_alignment.md#reproduce) and uses another board implementation for six windows. Area 64 is a tape length and turn-order control. The [nine positive comparisons](llrr_lap_range_evidence/ring_cases.csv) agree on the component, ring sizes, clocks and trip counts. The [summary](llrr_lap_range_evidence/ring_summary.txt) records the input hashes and aggregates.

The walk, gap extraction, core flood fill and first and last clocks beyond ring one are external inputs to the finite Lean checks. The kernel checks consequences of those inputs. It does not replay the full simulation.

* In [ring_turns.csv](llrr_lap_range_evidence/ring_turns.csv), `B` and `outer` are separate ring sizes. `instant`, `lateral`, `deep`, `foreign` and `unfinished` partition departures. `direct_sites` counts distinct two-step outward destinations, `first_sites` the first destinations reached through ring one before detached heavy territory, and `complete_sites` the first second-ring sites on completed trips even after visiting a detached heavy component. The first two allow an unfinished last trip. `out_sites`, `in_sites` and `either_sites` count incident second-ring sites across the whole interval, including fragments.
* In [ring_sites.csv](llrr_lap_range_evidence/ring_sites.csv), `mask` gives core neighbours in north, east, south and west order with weights 1, 2, 4 and 8. `back`, `leave`, `enter` and `other` report both neighbours inside, only the predecessor inside, only the successor inside and neither inside. `streak` counts consecutive returns in the read order of this site. `last` is the last immediate-return clock, or zero if absent.
* In [ring_trips.csv](llrr_lap_range_evidence/ring_trips.csv), `start` and `stop` are core clocks. A zero in `first` or `last` marks an unavailable end. The choice certificate uses only nonzero observations at distance two or three. `one`, `two` and `chosen` are zero-based indices into these 1,319 completed trips.

From the repository root with the four direction tapes and a fresh output directory, run the following commands.

```sh
out=out/ring
ev=docs/llrr_lap_range_evidence
mkdir -p "$out/scan" "$out/audit"
c++ -std=c++17 -O3 scripts/ring_turns.cpp -o "$out/scan/run"
c++ -std=c++17 -O3 scripts/check_ring_turns.cpp -o "$out/audit/check"
"$out/scan/run" "$ev/heavy.csv" "$out/scan/sites.csv" > "$out/scan/turns.csv"
"$out/audit/check" out/flex/tapes "$out/audit/trips.csv" > "$out/audit/cases.csv"
python3 -B scripts/summarize_ring.py "$out/scan" "$out/audit" "$ev" "$out/report"
python3 -B scripts/ring_map.py "$out/report"
for f in "$out/report"/ring*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
