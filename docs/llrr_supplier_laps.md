# How repeated heavy demand reaches different boundary sites

**A second read of one site in the same lap forces the ant to visit all four neighbours.** That gives a way to connect an older heavy record to positions elsewhere on the boundary. Follow its supplier on other laps, looking for laps that visit the supplier twice. A second double read, near the edge of the core on the same lap, forces a particular boundary site.

In all **719 gaps through 120 billion steps** where the earlier whole-piece area $U$ falls short, we can make the following assignment. For $H$ units of heavy demand, select **$H$ different complete laps**. Each visits its own supplier twice. Assign each lap $H$ different sites in the two rings, with no site used on two selected laps. All the laps are outside the pieces used to compute $U$.

Lean checks the assignments and proves the local geometry and the implication for the actual walk, subject to the extracted clocks and classifications. Proving that sufficiently large gaps always have enough such access remains open.

![A map of the 196 assigned sites and a breakdown of the seven laps through the most frequently selected supplier](llrr_lap_range_evidence/spread_map.svg)

## What an assignment means

Keep the [older-record definition](llrr_older_openings.md) and [heavy-supplier convention](llrr_heavy_access.md). The two discovery departures are excluded. Write $N(x)$ for the gap departure count. Sites with 1 to 32 departures are light. The heavy component $K$ of the origin consists of sites connected to it by side steps through sites with more than 32 departures. Light neighbours of $K$ form the first ring. Light neighbours of that ring outside it form the second. Their sizes are $B$ and $S$, and $B_2=B+S$.

For each line and lap piece entered at zero deficit, count older heavy outward matches $h$ and all inward matches $q$. Keep the records with $h>q$. Each requires $h-q$ of its $h$ candidates, and $H$ is the sum of these requirements. A candidate is a site whose pair opened before the previous contact with its line. The area $U$ counts the union of light sites on the pieces from each candidate's opening through its closure, inclusive. We retain every candidate when forming this union, even those that might be cancelled.

A supplier is the site responsible for a candidate. Its opening and closing are on different laps. The additional lap used in this argument can be much earlier or later. It is a separate visit by the ant to that same site. There is no claim that the earlier record caused a particular trip, or that an assigned site was newly discovered.

## A bound from missed contacts

At a fixed site $x$, let $T_x$ be its number of appearances among the retained candidates before opposition, $A_x$ the number of lap pieces touching it and $C_x$ the number of pieces touching its departure line. These counts include both partial pieces. The line list has no duplicates.

Two facts give a bound on every side neighbour $z$ of $x$.

1. **Missed contacts.** Each older offer uses a previous contact in which $x$ was absent. Distinct re-entries consume different missed contacts. Thus $T_x+A_x\le C_x$.
2. **Double visits.** A lap uses each incoming half-edge and each outgoing half-edge at most once. The checkerboard gives two possible entry sides and two possible exit sides. Two reads of $x$ therefore use all four sides. There are exactly $N(x)-A_x$ pieces with two reads. A fixed neighbour is always an entry neighbour or always an exit neighbour. Its associated clock can be lost only at the beginning or only at the end of the gap. Consequently $N(x)\le A_x+N(z)+1$.

Adding the inequalities gives the unconditional bound

```math
T_x+N(x)\le C_x+N(z)+1.
```

If $T_x+N(x)>C_x+1$, every neighbour is touched. If $x$ is in the core and $T_x+N(x)>C_x+33$, **all four neighbours are in the core**. A supplier cannot exceed that threshold while staying on the edge of the heavy component.

For each distinct supplier choose any one neighbour $z_x$, for example the one with fewest departures. Let $Q$ be the sum of the inward counts on the retained records. Combining this bound with the earlier two-read and three-contact estimates gives

```math
H+Q \le \sum_x \min\left(
\left\lfloor N(x)/2\right\rfloor,
\left\lfloor C_x/3\right\rfloor,
C_x+N(z_x)+1-N(x)\right).
```

The sum runs over distinct retained suppliers. The right side can be loose when many laps touch the line far away from the supplier. It bounds local reuse, without assuming any growth rate for the area.

[SupplierPorts.lean](../TurmiteLean/Parity/SupplierPorts.lean) proves the four-side statement. [SupplierTraffic.lean](../TurmiteLean/Parity/SupplierTraffic.lean) telescopes the shifted neighbour count across lap cuts. [SupplierDemand.lean](../TurmiteLean/Parity/SupplierDemand.lean) charges missed contacts and keeps the original heavy cost. [SupplierCapacity.lean](../TurmiteLean/Parity/SupplierCapacity.lean) gives the sum and core growth theorem. These results use block alignment, which includes blank LLRR. Reflection symmetry is unnecessary.

## A uniform result for small demand

**At least 70 departures from the origin guarantee four distinct first-ring sites** on any interval of a block-aligned, reflection-invariant walk, including the blank walk. This counts all departures there, even those facing away from north. It does not require 70 complete laps.

Discard the first and last lap fragments. Each loses at most two origin reads, leaving at least 66. Every exit at the origin is horizontal. Even allowing for one missing final clock, the counts at $(1,0)$ and $(-1,0)$ sum to at least 65. At least one of these neighbours is heavy. Between complete returns, the counts at $(x,0)$ and $(x,-1)$ agree by [lap reflection](llrr_reflected_traffic.md). The origin, the heavy neighbour and their reflections therefore form a two-by-two square in the heavy component.

From each corner use the [earlier escape lemma](llrr_heavy_access.md#why-the-origin-matters), always stepping in one of the two directions away from the square. The routes stay in four disjoint quadrants. Each ends at a first-ring site with seven to 32 reads. The separation is what prevents different routes from merging.

[SupplierSquare.lean](../TurmiteLean/Parity/SupplierSquare.lean) proves the result for arbitrary intervals, including the endpoint losses. It gives $H^2\le B$ immediately when $H\le2$. Among the 719 gaps with $U<H^2$, the smallest measured origin count is 227 and **544 have $H\le2$**. [SupplierRange.lean](../TurmiteLean/Parity/SupplierRange.lean) checks the split against the earlier census. Only 175 measured gaps need more than this argument. No general lower bound of 70 on the origin count is assumed for other gaps.

## How 14 laps cover the tightest gap

At opening area 3,830,724, there are 11 active records, six suppliers and 14 units of demand. The whole candidate pieces cover $U=122$ light sites. The two rings have $113+96=209$ sites. To prove a lower bound of 196 from the rings alone, we use the following rules.

* Select $h-q$ different suppliers at each active record. The same site can be selected again on a different record.
* For each unit, select a different complete lap strictly inside the gap, outside **every** candidate's opening-through-closing pieces. The lap must visit its selected supplier twice.
* On the same lap choose $H$ distinct destinations. Each must be side-adjacent to a centre visited twice on that lap. The centre can be in the core, giving a first-ring destination, or in ring one, giving a second-ring destination outside ring one. Check the upper bound $N(z)\le32$. The four-side lemma proves the positive count.
* Use a destination only once in the entire gap. This is a restriction on the assignment. Other physical visits to it are allowed.

There are 163 eligible laps through a supplier twice outside the candidate pieces. Only 61 expose any boundary sites under this test. The best such lap exposes 64 sites. The chosen 14 laps give **109 first-ring and 87 second-ring sites**. The seven assigned to $(0,2)$ account for 98 of the 196. The other five suppliers together account for the other 98.

For example, piece 121 visits $(0,2)$ at clocks 50,136,815,816 and 50,136,815,820. Eight first-ring and six second-ring sites are assigned to this lap. The [lap table](llrr_lap_range_evidence/spread_laps.csv) identifies the two supplier reads. The [site table](llrr_lap_range_evidence/spread_sites.csv) identifies the two reads at each centre. The sets of sites on different laps can overlap extensively before selection.

[SupplierPacking.lean](../TurmiteLean/Parity/SupplierPacking.lean) proves that the selected units form a valid draw from the retained offers. The number of batches is the actual heavy cost when the extracted records agree with the active offers. The $H$ batches of $H$ different destinations give

```math
H^2 \le B+S=B_2.
```

The [previous trip proof](llrr_rotor_sync.md) followed short legs through the boundary. Here both rings contribute through double visits, even when a destination is far from either end of a trip. The new proof assigns distinct laps to units and distinct sites to laps. It makes no assignment of separate trips to those sites.

## How much overlap is tolerable?

There is also a sufficient test that avoids any assignment search. For each position $z$, let $k_z$ be the number of qualifying laps exposing it. A lap counts once for that site even if it uses several suppliers or several adjacent centres. For the measurements we use complete laps outside all candidate intervals of pieces with two reads at a candidate and at a suitable centre. The general Lean result allows a subcollection of laps.

For a cap $r$, put $w_z=\min(r,k_z)$, $I_r=\sum_z w_z$ and $J_r=\sum_z w_z^2$. [SupplierOverlap.lean](../TurmiteLean/Parity/SupplierOverlap.lean) proves

```math
I_r\le rB_2,\qquad I_r^2\le B_2 J_r,\qquad
2rI_r\le r^2 B_2+J_r.
```

The last inequality sums $(r-w_z)^2\ge0$. The middle one is the second-moment bound. For $J_r>0$, it measures how many different destinations the total exposure count forces after allowing for unequal use. If $U<H^2$, either $3H^2\le I_3$ or $16H^2+J_4\le8I_4$ suffices. Each of these two tests passed separately in all 719 rows.

At area 3,830,724 the 209 sites split as follows.

| Number of qualifying laps at a site | Sites |
| --- | ---: |
| One | 11 |
| Two | 12 |
| Three | 28 |
| Four or more | 158 |

There were 1,048 incidences and the uncapped sum of squares was 6,360. The raw second-moment estimate gives only $\lceil1048^2/6360\rceil=173$ sites. Repeated traffic at a few sites makes the denominator large. Capping at three gives $I_3=593$ against $3H^2=588$. Capping at four gives $I_4=751$, short of $4H^2=784$, but $J_4=2839$ and $8I_4-J_4=3169>3136=16H^2$.

The strongest simple redundancy test that passed here was **at least $H^2$ sites each exposed on two different qualifying laps**. It gives 198 sites in the tightest gap. Asking for three such laps leaves only 186 and also fails at area 2,986,078. These thresholds were examined on the same data that motivated them.

## Census and remaining question

The earlier [positive-heavy census](llrr_lap_range_evidence/heavy.csv) through 120 billion steps contains 26,118 rows. In 25,399 of them, $U$ already suffices. The replay selected the remaining 719, finishing at the last selected closing clock, step 119,967,399,827. Across these gaps, 1,610 candidates supply 1,553 required units after opposition. Every unit has its own selected lap within its gap. The assignments contain 6,847 destinations, counted separately by gap.

| Opening area | $H$ | $U$ | Largest eligible lap | Distinct exposed sites | Assigned in ring one | Assigned in ring two |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 350,202 | 5 | 22 | 34 | 70 | 14 | 11 |
| 796,260 | 20 | 115 | 148 | 872 | 257 | 143 |
| 1,166,318 | 7 | 0 | 121 | 536 | 28 | 21 |
| 1,640,064 | 11 | 79 | 89 | 350 | 67 | 54 |
| 3,830,724 | 14 | 122 | 64 | 209 | 109 | 87 |
| 3,890,988 | 23 | 281 | 1,204 | 8,420 | 357 | 172 |

A single eligible lap fell short at areas 796,260, 1,640,064 and 3,830,724. In the other gaps the largest such lap had at least $H^2$ sites. That single-lap count alone would say nothing about whether each candidate gets its own lap.

**The eventual bound remains open.** The missed-contact estimate forces local traffic. It does not yet explain why enough double reads at suppliers coincide with double reads near the boundary. Of 146,202 complete laps with a double read at a candidate outside the pieces counted for $U$, only 28,932 expose any site by this test. The next question is what forces these two kinds of double read to occur on the same lap, and how many of the same sites those laps can share. The three-credit test gives a quantitative target. It needs no choice of which record owns a destination.

**Update through 180 billion steps.** The [three-credit follow-up](llrr_three_credit.md) gives an exact test for a double read using the single sites on the same lap. It checks another 124 gaps with $U<H^2$. The inequality passes 122 times. In the two failures even $H^2\le s_{32}$ fails. The earlier 719 assignments are unaffected.

## What Lean checks

[SupplierWitness.lean](../TurmiteLean/Parity/SupplierWitness.lean) reads the scan, records, selected laps and site tables. The kernel checks the record choices, lap and read windows, excluded pieces, neighbour relations, distinct lap identifiers and starts, quotas and distinct target coordinates. [SupplierCensus.lean](../TurmiteLean/Parity/SupplierCensus.lean) checks the arithmetic of the overlap tests against the same gap identifiers and heavy counts.

The interpretation of these inputs is a separate step. The blank walk, the extraction of active records and piece numbers, the return clocks, the positions at the two reads, the heavy component and the upper bounds on target counts come from the replays. The physical theorems state their input conditions. In particular the site checks do not need a positive visit count at the proposed target. No kernel theorem simulates the full census. These are discovery-gap results and do not change the reconstruction theorem.

## Reproduction

The [phase scan](../scripts/supplier_laps.cpp) uses the existing guarded walker. The [assignment search](../scripts/supplier_assignment.py) chooses distinct supplier laps, tries to cover less frequently offered positions first and uses augmenting paths to fill each lap's quota. It is a witness search. Failure of a search would not prove impossibility.

A [separate blank replay](../scripts/supplier_tape.cpp) uses a board with north pointing towards decreasing array indices. It emits turn bits without rotor phases. The [direction checker](../scripts/check_supplier_laps.cpp) rebuilds the path, finds pairs from consecutive equal turns and lap parity, recomputes the records and $U$, checks the ring geometry, and tests every selected supplier and destination against actual clocks. It reconstructs the exposure counts from the four neighbouring clocks of a double read. The two replays agree on all 719 selected gaps. Both use the earlier residual selection. This checks the computation on the same sample.

* The [scan](llrr_lap_range_evidence/spread_scan.csv) gives the two rings separately. `full` excludes the two end pieces. `all_B,all_S` use double reads on any retained complete lap, while `active_B,active_S` use only the complete laps inside the candidate pieces. `source_sites` uses laps through a supplier, `outside` excludes the candidate pieces and `twice` also requires two visits to the supplier. `biggest,quiet,repeat` are the corresponding maxima for one lap. `mode=0` records success under both restrictions. `ring1,ring2` are the actual assignment counts.
* In the [record table](llrr_lap_range_evidence/spread_records.csv), each record lists all $h$ candidates and its opposition $q$. Piece numbers start at zero within the gap. `from,to` are physical clocks. In the [lap table](llrr_lap_range_evidence/spread_laps.csv), `start,stop` bound a complete lap with the stop excluded. In the [site table](llrr_lap_range_evidence/spread_sites.csv), `bx,by` give the double-read centre, `x,y` give the destination and `reads` counts its departures over the gap.
* In the [overlap table](llrr_lap_range_evidence/spread_repeats.csv), `laps` counts eligible complete laps with a double read at a candidate. `reaching` counts those exposing at least one target. `total,squares` are the uncapped sums. `once,twice,three` are exact frequencies. `cap,capped_squares` use the cap of four. See the [audit totals](llrr_lap_range_evidence/spread_audit.csv) and [summary](llrr_lap_range_evidence/spread_summary.txt).

For a short check, the [Python audit](../scripts/summarize_supplier.py) reconstructs the exceptional assignment and overlap counts from the previous [compact tape](llrr_rotor_sync.md#short-reproduction). Run from the repository root.

```sh
ev=docs/llrr_lap_range_evidence
python3 -B scripts/summarize_supplier.py "$ev" "$ev"
lake build TurmiteLean.Parity.SupplierRange
```

To reproduce all rows, use a fresh output directory. The two long replays each start from blank.

```sh
ev=docs/llrr_lap_range_evidence
out=out/supplier
mkdir -p "$out/scan" "$out/tape"
c++ -std=c++17 -O3 scripts/supplier_laps.cpp -o "$out/scan/run"
c++ -std=c++17 -O3 scripts/supplier_tape.cpp -o "$out/tape/run"
c++ -std=c++17 -O3 scripts/check_supplier_laps.cpp -o "$out/check"
"$out/scan/run" "$ev/heavy.csv" "$out/scan" > "$out/scan/gaps.csv"
"$out/tape/run" "$ev/sync_scan.csv" "$out/tape/turns.bin" > "$out/tape/poses.csv"
python3 -B scripts/supplier_assignment.py "$out/scan" "$out/report"
cp "$out/scan/records.csv" "$out/report/spread_records.csv"
python3 -B scripts/supplier_figure.py "$ev" "$out/report"
"$out/check" "$out/tape" "$out/report" > "$out/report/spread_audit.csv"
python3 -B scripts/summarize_supplier.py "$ev" "$out/report" "$out/report/spread_audit.csv" > "$out/report/spread_summary.txt"
for f in "$out/report"/spread*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
