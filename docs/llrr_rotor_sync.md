# When two boundary rotors change together

**Repeated crossings can leave the ant on the same side every time.** At a southward crossing of the reflection axis, Lean proves that the two turns must agree, however many times the ant tries. Away from the axis, one measured edge alternated `LL` and `RR` on nine consecutive uses. Both rotors changed on every retry and the edge contributed no crossing between the core and ring two.

What matters is **which site's read count advances relative to the other**. At a different edge, three samples suffice to prove visits to two distinct sites without knowing the starting colours. This supplies exactly the two sites missing from a colour-independent test in the hardest measured gap. Reflection gives a separate way to cover that shortfall. The bound $H^2 \le \max(U,B_2)$ for all sufficiently large gaps remains open.

![A fold, an inward leg and an outward leg on the same eastward edge](llrr_lap_range_evidence/sync_anchor.svg)

## Which sites count?

Use the [heavy demand](llrr_heavy_access.md) and [trip conventions](llrr_ring_turns.md). On a discovery gap excluding the discovery departures, write $N(z)$ for the number of departures at $z$. The core $K$ is the side-connected component of the origin among sites with $N>32$. The first ring consists of its light neighbours, with $1\le N\le32$. The second consists of light neighbours of the first ring outside it. Their respective sizes are $B$ and $S$, so $B_2=B+S$.

At a zero-deficit record, $h$ counts older heavy candidates and $q$ counts opposing matches. Sum the positive parts of $h-q$ to obtain $H$. The area $U$ counts distinct light sites in the union of the whole lap pieces spanned by the relevant candidates. The maximum avoids adding overlapping areas. Only gaps with $U<H^2$ need any argument from the rings.

A complete trip runs from a core departure at $s$ to the next core clock $v$, with both in the gap and at least one intervening clock. A **direct** leg reaches ring two through one first-ring site from either end. Here we ask what the next step along ring one can force.

## The local test

Fix an ordered edge $X\to Y$ in ring one. On each use, look at the four successive positions $P,X,Y,Q$ at clocks $t$ through $t+3$. Relative to the direction from $X$ to $Y$, the turn at $X$ gives the side of $P$ and the turn at $Y$ gives the side of $Q$. Equal turns fold the path around three sides of a square. On a straight section with both core neighbours south and both second-ring neighbours north, the eastward possibilities are

| Turns | First position | Last position | Role |
| --- | --- | --- | --- |
| LL | north of $X$ | north of $Y$ | fold outside |
| RR | south of $X$ | south of $Y$ | fold inside |
| LR | north of $X$ | south of $Y$ | return to the core |
| RL | south of $X$ | north of $Y$ | departure from the core |

The two unequal words use **different** outer sites. The general equivalence between opposite turns and a successful leg requires this straight geometry. A bay can have core sites on both sides.

### An interior fold fixes both turns

At $m=3{,}830{,}724$ take $X=(-10,16)$ and $Y=(-9,16)$. The sites to their south belong to $K$. Count earlier reads separately at $X$ and $Y$ from the beginning of the gap, including reads that did not use this edge.

| Clock at $X$ | Earlier reads | Change from first row mod 4 | Forced path |
| ---: | ---: | ---: | --- |
| 50,136,824,620 | $(4,4)$ | $(0,0)$ | LL, strictly inside one trip |
| 50,136,828,412 | $(8,6)$ | $(0,2)$ | LR, from $(-10,17)$ |
| 50,136,851,892 | $(14,12)$ | $(2,0)$ | RL, to $(-9,17)$ |

The four clocks of the first sample lie strictly between core clocks 50,136,824,572 and 50,136,824,653. Neither outside position can be in the core. Both turns must therefore be left. An increment of two reads flips the LLRR turn, and a multiple of four preserves it. Relative to the first row, the next selected sample flips only $Y$ and the last flips only $X$. These are selected occurrences among 17 crossings.

[SyncEdge.lean](../TurmiteLean/Parity/SyncEdge.lean) proves the phase and position formulas, `interior_turn` and `staggered_visits`. The last result needs the two core neighbours, the actual crossings, an interior trip window and those rank differences. It proves visits to the two different outer coordinates **without any visit-count premise at either one**. To count either as a second-ring site we still check that it lies outside ring one and has at most 32 departures.

### When no fold is specified

Let $(i,j)$ be the earlier read counts at a crossing, reduced modulo four. For initial phases $(p,q)$ the turns are read at $(p+i,q+j)$ modulo four. Phases 0 and 1 give L, phases 2 and 3 give R. Each desired turn pair corresponds to a cyclic $2\times2$ square in this $4\times4$ grid.

[SyncSchedule.lean](../TurmiteLean/Parity/SyncSchedule.lean) proves an exact criterion. A set of samples forces all four words for every phase pair if and only if it meets all 16 translated squares. Even forcing **one prescribed word** for every phase pair requires the same test. Shifting either phase by two exchanges the desired turn at that site. Four points such as $(0,0),(0,2),(2,0),(2,2)$ already suffice. Repeating diagonal points need never suffice.

This is a statement about the rank samples held fixed. Changing the initial field could change the walk. We apply the test only to samples from the actual walk. The edge in the picture misses the full test, so the information from the trip interior is useful.

## Why synchronisation persists

For a block-aligned, reflection-invariant initial field, including blank LLRR, the lap reflection sends $(x,y)$ to $(x,-1-y)$ and reverses departure order. [SyncMirror.lean](../TurmiteLean/Parity/SyncMirror.lean) shows that a step from $(x,0)$ to $(x,-1)$ arrives at the midpoint of its lap. The outside positions $P$ and $Q$ are mirror images. Relative to a southward step they are on the same side. The theorems `locked`, `never_across` and `no_cover` rule out unequal turns, productive legs and full grid coverage on that edge at every scale.

In the exceptional gap, the edge $(7,0)\to(7,-1)$ gave `LL LL RR RR LL RR RR RR LL RR LL RR`. The theorem applies to every occurrence. It makes no prediction about how often this particular edge will be used.

There is a second obstruction away from the mirror. At area 657,754 the edge $(10,38)\to(9,38)$ gave `LL RR LL RR LL RR LL RR LL`. The two southern neighbours are in the core and both northern neighbours are in ring two. Even at a straight edge, changing both turns together can alternate between two folds. At area 1,398,688 the edge $(14,23)\to(14,24)$ folded 17 times, but all four lateral neighbours were core sites. The [independent records](llrr_lap_range_evidence/sync_folds.csv) distinguish these cases.

## What the 719 difficult gaps show

The [previous census](llrr_lap_range_evidence/heavy.csv) through 120 billion physical steps contained 26,118 completed gaps with $H>0$. The following totals use the 719 with $U<H^2$. An edge is counted separately in each gap. Each crossing must have all four clocks in the gap. The checkerboard selects the possible direction of each neighbouring pair.

Of 1,469,334 crossings on 106,590 used edges, 1,362,744 were retries. On 176,613 retries neither turn changed, on 646,520 both changed and on 539,611 exactly one changed. Comparing only successive **productive** crossings on an edge, 143,439 repeated the word and 240,863 exchanged LR and RL. The number of retries by itself says little about distinct destinations.

| Straight edges with both destinations available | Count |
| --- | ---: |
| Both LR and RL occurred | 44,145 |
| Only one occurred | 1,486 |
| Never used | 436 |
| Used on the mirror, always folded | 186 |
| Used off the mirror, always folded | 36 |
| **Total** | **46,289** |

Among the straight edges, 30,779 met the phase-independent grid test on complete trips. The remaining edges with both words illustrate the difference between a sufficient test and the observed path. Across all geometries, 1,402 used edges were southward mirror crossings, all folded on all 21,929 uses. Another 93 used edges stayed folded off the mirror. Of 45,667 used straight edges off the mirror, 36 stayed folded throughout their gap. The largest such count was 16 uses, first at area 2,567,604. A straight edge could also see just one of the two productive words in 19 uses. These are sample maxima from the [edge census](llrr_lap_range_evidence/sync_scan.csv) and its [reflection and grid counts](llrr_lap_range_evidence/sync_axis.csv).

## Two ways to meet the measured shortfall

Of the 719 gaps, 718 already have $H^2\le B$. At area 3,830,724 we have $H=14$, $U=122$, $B=113$ and $S=96$. We need 83 distinct second-ring sites. The [earlier assignment](llrr_ring_turns.md#can-the-trips-be-assigned-without-reuse) used the observed legs to assign 89 sites. We now ask how much the *order of visits* can certify.

**Distinct trips.** Direct legs supply 41 sites. All complete-trip grids together supply 53 sites, 13 of which overlap those 41. The [plan](llrr_lap_range_evidence/sync_plan.csv) selects 26 edges for the 40 new sites. The three crossings in the picture supply the remaining two. Hence

```math
113+41+40+2=196=14^2.
```

For each proposed site, reserve all trip starts in its selected samples on which the desired leg could occur. A core-to-outer leg must start at $s=t$ and have $t+3<v$. A returning leg needs $s<t$ and $t+3=v$. An interior sample helps the phase test without spending a trip. A fold with core sites at both ends spends none either. We choose subschedules that pass the test while keeping the reservation lists disjoint. The two directions on one edge can use the same rank data.

[SyncTrip.lean](../TurmiteLean/Parity/SyncTrip.lean) proves that a productive word has a reserved start and a physical second-ring destination. [SyncBudget.lean](../TurmiteLean/Parity/SyncBudget.lean) proves that disjoint reservations give distinct trips. [SyncPlan.lean](../TurmiteLean/Parity/SyncPlan.lean) and [SyncWitness.lean](../TurmiteLean/Parity/SyncWitness.lean) check the 83 rows, their grid or rank conditions, distinct target coordinates and disjoint reservations. The witness also checks the retry arithmetic and the first-ring shortfall on the supplied residual rows.

**Reflected sites.** Suppose a trip starts on a lap wholly inside the gap. Since the core is nonempty, the origin is in it. The next return to the origin therefore bounds the end of the trip. Every destination reached at clock $u$ on that trip has a reflected visit at $T+T'-1-u$, where $T,T'$ are the lap endpoints. The rings themselves can be asymmetric. We check that the partner is outside ring one, has at most 32 departures and has a first-ring neighbour. Its positive count follows from reflection.

| Site forced by a grid | Its only reserved trip start | Reflected site | Reflected clock |
| --- | ---: | --- | ---: |
| $(-4,13)$ | 50,136,902,356 | $(-4,-14)$ | 50,136,903,628 |
| $(9,-2)$ | 50,136,857,390 | $(9,1)$ | 50,136,857,370 |
| $(11,-5)$ | 50,136,826,809 | $(11,4)$ | 50,136,826,813 |

[SyncReflection.lean](../TurmiteLean/Parity/SyncReflection.lean) proves the trip argument and checks these three sites are new and distinct for either selection. Using just the direct and grid rows gives **84 sites**, enough for $113+84=197$. Keeping the two additional sites from the interior fold gives **86 sites**. The reflected sites count towards area only. We make no extra trip assignment for them. The [lap and geometry table](llrr_lap_range_evidence/sync_mates.csv) supplies the external checks.

## What remains open

The Lean theorem `heavy_square` uses the same heavy demand computed from the walk and an independent allowance $U$. It suffices, whenever $U<H^2$, to construct $H^2-B$ distinct target claims with valid evidence and disjoint trip reservations, taking the deficit as zero when $B$ suffices. The reflected area argument can instead supplement the site count without more reservations. Neither theorem proves such a supply for every sufficiently large blank gap.

A more specific next target is to count **distinct exposed neighbours** rather than successful crossings. Start with the union of direct sites and the destinations forced by complete grids. Keep the reflected partners of sites forced on complete laps when they pass the light and adjacency tests. Charge the remaining deficit against edges with an interior fold and staggered read ranks. The missing estimate must link the size of this union to $H$, allowing for shared neighbours, permanently folded edges and any partial laps at the gap ends. In particular, a density measured over all 719 gaps cannot substitute for a lower bound on one gap.

The [follow-up on supplier laps](llrr_supplier_laps.md) connects individual heavy units to distinct laps and boundary sites. It also gives a uniform four-site bound from 70 origin departures.

## Evidence and reproduction

The formal statements concern the LLRR departure walk. The trip, schedule and ring tests here extend the discovery-gap investigation. They add no hypotheses to the Truchet reconstruction theorem. The finite Lean checks take extracted tables as data. The physical conclusions in `Witness.exceptional` and `Witness.extra_area` require the recorded trip intervals, site geometry, direct legs, ranks and, where relevant, full laps to agree with the walk. The kernel does not replay the blank walk to the census horizon.

The [phase scan](../scripts/rotor_sync.cpp) starts from blank and reaches the last selected closing clock at step 119,967,399,827. The 725 rows include six comparison cases outside the residual set. The [independent direction audit](../scripts/check_rotor_sync.cpp) uses four [retained direction tapes](llrr_flexible_alignment.md#reproduce) and a separate scalar replay with positive $y$ pointing down in memory. The area-64 tape checks length and turn order. The [eleven positive comparisons](llrr_lap_range_evidence/sync_cases.csv) agree with the scan. For three gaps, all [5,004 crossing records](llrr_lap_range_evidence/sync_edges.csv) agree byte for byte. The two additional off-axis examples were checked separately. See the [turn sequences](llrr_lap_range_evidence/sync_words.csv) and [summary](llrr_lap_range_evidence/sync_summary.txt).

### Short reproduction

The [86,938-byte turn tape](llrr_lap_range_evidence/sync_turns.bin) and [starting pose](llrr_lap_range_evidence/sync_pose.csv) suffice to reconstruct the exceptional gap. There are 695,503 moves, one bit per move, low bit first, with 0 for left and 1 for right. The clocks run from 50,136,320,123 inclusive to 50,137,015,626 exclusive. The [certificate builder](../scripts/sync_certificate.py) reconstructs the path, computes local read ranks and finds disjoint reservations. The search for two-site legs uses the geometry and ranks, with unvisited neighbours eligible. It does not query the sampled turn words. Replay and agreement of the tape with the blank initial state are separate checks.

```sh
ev=docs/llrr_lap_range_evidence
out=out/sync
mkdir -p "$out"
python3 -B scripts/sync_certificate.py "$ev" "$out/plan.csv" "$out/mates.csv"
cmp "$out/plan.csv" "$ev/sync_plan.csv"
cmp "$out/mates.csv" "$ev/sync_mates.csv"
lake build
lake env leanchecker -v
```

### Full reproduction

From the repository root, using the same `ev` and `out` and a fresh output directory for the report, run

```sh
mkdir -p "$out/scan" "$out/audit" "$out/window"
c++ -std=c++17 -O3 scripts/rotor_sync.cpp -o "$out/scan/run"
c++ -std=c++17 -O3 scripts/check_rotor_sync.cpp -o "$out/audit/check"
c++ -std=c++17 -O3 scripts/sync_window.cpp -o "$out/window/write"
"$out/scan/run" "$ev/heavy.csv" "$out/scan/edges.csv" "$out/scan/axis.csv" > "$out/scan/sync.csv"
"$out/audit/check" out/flex/tapes "$out/audit/edges.csv" > "$out/audit/cases.csv"
"$out/audit/check" --folds "$out/audit/folds.csv" > "$out/audit/test.csv"
"$out/window/write" "$out/window/sync_turns.bin" > "$out/window/sync_pose.csv"
python3 -B scripts/summarize_sync.py "$out/scan" "$out/audit" "$out/window" "$ev" "$out/report"
python3 -B scripts/sync_figure.py "$out/report"
for f in "$out/report"/sync*
do
  cmp "$f" "$ev/$(basename "$f")"
done
```

### Reading the tables

* The directions `d` run clockwise from north, numbered 0 to 3. In the crossing records, `clock` is the read at $X$, `vx,vy` count earlier reads, `px,py` are the observed phases, and `leg` is 1 outward, −1 returning or 0 for neither. Missing core clocks are zero. In the fold examples the four side codes use 1 for core and 3 for ring two.
* In the plan, `kind` is 0 for direct, 1 for a full grid and 2 for the three samples. `bx,by,d` identify the directed edge, `word` is 0 for LR or 1 for RL, and `out` is 1 for an outward leg. Each sample gives `s:v:t:vx:vy`, with $t$ one clock before $X$. Direct rows use the trip start or the clock two steps before its end for $t$, with unused edge and rank fields zero.
* In the scan, `open` counts directed edges with at least one geometrically possible word and `two` counts those with both. `duplex` requires at least two occurrences of each. `busy` counts edges with a successful leg, `complete` counts such legs on complete trips and `peak` measures a run of a single successful word ignoring folds. `forced` and `upper` bound the successful count using only marginal turn counts. For LR the bounds are the positive part of $L_X-L_Y$ and $\min(L_X,R_Y)$, with the analogous test for RL. `balanced` counts open edges with equal LR and RL counts. `pair_sites` and `forced_sites` are unions from two-word successes and positive marginal lower bounds respectively.
* In the reflection table, `off_max` is the largest use count of an always-folded off-mirror edge and `x,y,d` identify an example when positive. `off_run` also permits stretches within edges that sometimes unfold. `max_miss` and `max_one` restrict to straight edges with zero or one productive word observed. `grid_sites` and `combined` count distinct destinations from complete grids and their union with direct sites. The scan uses the measured ring labels for these counts. The Lean plan checks the selected schedules separately.
