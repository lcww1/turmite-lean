# How pending outward pairs survive between returns

**A pending pair can survive a long absence and still fail on the first return.** Its opening lap determines which parity of return can complete it. Even on a favourable lap the ant must reach that particular site. This gives an exact count from the old openings and the set of sites visited on return, without knowing the new exit directions.

Take column $x=-785$ in the [gap with 847 record-setting pieces](llrr_record_laps.md). It set a record on piece 94,053 and the next one on 179,798. In the intervening 85,744 pieces the ant got only as far west as $x=-773$. All 59 pending outward signs survived. Of these, 26 required a different lap parity and 25 were eligible but untouched on the returning piece. The other **eight** completed. Four inward matches left a record gain of four. All eight openings predated piece 94,053.

## Which openings can complete together?

Use the [same gap, line orientations and aligned LLRR pairs](llrr_record_laps.md#the-record-test) as before. A piece ends at a north-facing return to the origin or at the end of the gap. The first and last pieces can be partial. Piece zero starts after the discovery departure. Only differences between lap indices enter the parity test.

Fix a cut after some prefix of the gap. An outward opening is the last departure at a site before this cut, taken in an even LLRR phase, with the outward sign. An initial orphan does not qualify. Suppose the next piece being tested has lap index $j$.

1. Remove the openings at sites touched during the intervening pause. Those pairs have already closed, whether or not their exits agreed.
2. Of the survivors, remove the openings made on laps of the **same** parity as $j$.
3. Of those still eligible, count the sites touched in piece $j$. Every one gives an outward match.

[PendingClock.lean](../TurmiteLean/Parity/PendingClock.lean) identifies the last physical opening (`pending_iff`) and proves both directions of the test (`release_iff`). It uses the [aligned pair law](llrr_single_pass_bias.md), which follows from the physical edge counters. This requires a block-aligned starting field, including blank, and a closing piece within one canonical lap. The pause can contain arbitrarily many laps.

[PendingRelease.lean](../TurmiteLean/Parity/PendingRelease.lean) sums this test over a line. In the [late event table](llrr_lap_range_evidence/survival_events.csv), each cut follows a strict record, the pause has one or more flat pieces, and the returning piece makes a positive gain at zero deficit. Flat means the two match counts are equal. It allows activity on other sites.

| Outcome at the returning piece | All 643 delayed line records | 446 records after missing the line |
| --- | ---: | ---: |
| Pending at the cut | 65,963 | 45,769 |
| Touched during the pause | 853 | 0 |
| Survived, wrong lap parity | 30,938 | 21,148 |
| Eligible but untouched on return | 30,946 | 21,900 |
| **Carried outward matches** | **3,226** | **2,721** |

These are counts of opportunities across cuts. A site may appear at multiple cuts. Of the 30,938 wrong-parity survivors, 1,238 were actually reached on the return and cancelled. In the first column another 320 outward matches came from pairs opened during the pause. Deducting 1,882 inward matches leaves 1,664 units of delayed gain.

### A bound for any number of subsequent pieces

Fix one cut and keep its original inventory of $I$ pending outward sites on a line. For each later piece $j$, let $c_j$ be the matches drawn from this inventory, $n_j$ the outward matches opened since the cut, $q_j$ the inward matches and $d_j$ the incoming deficit. For **any** consecutive list of pieces starting at the cut,

```math
\sum_j c_j\le I,\qquad
\sum_{j:\,d_j=0}(c_j+n_j-q_j)_+
\le I+\sum_{j:\,d_j=0}(n_j-q_j)_+ .
```

In `spend_once` the left sum of carried matches is exactly the number obtained by taking just the first exit of each site in the concatenated future word. Thus `window_bound` pays for the original inventory once. The remaining term asks how much freshly opened supply can overcome the opposition. These statements are valid for lists of events with the same start phase throughout. The sharper parity test uses the physical walk.

## When can the pause disturb a line?

Measure depth in the outward direction of the chosen line. For a west-facing column, for instance, depth is the greatest value of $-x$ reached, including endpoints. Let $r$ be the absolute coordinate of the line. For a pause from origin to origin of at least two steps, [PendingDepth.lean](../TurmiteLean/Parity/PendingDepth.lean) proves the following trichotomy for the lines used in the outward estimate, excluding the gate row $y=-1$.

| Maximum depth | Effect during the pause | Late records | Gain |
| --- | --- | ---: | ---: |
| Less than $r$ | No departure on the line | 446 | 1,235 |
| Exactly $r$ | Contact, with no outward departure | 3 | 5 |
| Greater than $r$ | At least one outward departure | 194 | 424 |

Here *contact* means a departure assigned to this line, so a column counts horizontal departures and a row counts vertical ones. The theorem `reach` uses unit steps and the two central departure axes. In `no_opening`, a pause that reaches at most $r$ cannot create a new outward supplier. At equality, an inward departure can still consume a pending opening. Crossing the line permits new supply without guaranteeing it.

## An even separation forces a change of sites

For a target piece $j$ let $i$ be the last earlier piece with **any contact on this line**. This can be later than the preceding record. Write $S_i,S_j$ for their sets of departure sites on the line. If $j-i$ is even, a site in both sets cannot supply a reinforcing match of **either** sign. Its last exit in $i$ either left no pending pair or left one that will cancel on its first exit in $j$.

[PendingContact.lean](../TurmiteLean/Parity/PendingContact.lean) proves this exclusion (`blocked`). The [expansion theorem](../TurmiteLean/Parity/PendingSupport.lean) makes it quantitative. With $p,q$ outward and inward matches, a zero-deficit record of gain $g=p-q>0$ needs

```math
g+2q=p+q\le |S_j\setminus S_i| .
```

The site list must cover the relevant sites without duplicates to read the count as a set cardinality. Both pieces may be fragments. This is an expansion relative to the previous contact. All the added sites may have been visited earlier in the gap.

Only 20 of the 643 delayed records had even separation from the last contact. Together they used 61 outward and 31 inward matches, requiring at least 92 added sites across those comparisons. There were 345 added sites and just two shared sites. The other 623 records had 7,967 shared sites. The two groups have very different sizes. The theorem forbids matched reuse at even separation while leaving the size of the overlap open.

## A new split of the aggregate gain

Apply the last-contact test to **all** [zero-deficit records](llrr_zero_deficit.md). At each record let $p_r$ be the outward matches opened on that line’s most recent contact, and $p_o$ those opened earlier. Allocate the gain to recent openings first.

```math
U=\sum\min(g,p_r),\qquad V=\sum(p_o-q)_+,\qquad A=U+V.
```

The terms $U,V$ are local to this note. $V$ counts the minimum number of older witnesses forced by this allocation. An even separation sends the whole gain to $V$. In the late gap $U=2{,}207$ and $V=1{,}171$. Across the 643 delayed records alone the split was 1,071 and 593.

Theorems `ages` and `separate_bounds` prove the decomposition and a sufficient pair of estimates. Write $s_{32}$ for the number of sites with one to 32 departures during this gap.

```math
3U^2\le14s_{32},\qquad 5V^2\le11s_{32}
\quad\Longrightarrow\quad 3A^2\le40s_{32}.
```

Indeed $6A^2\le10U^2+15V^2$ with slack $(2U-3V)^2$. These constants were chosen after examining the census. Both tests passed every recorded return gap. Both came closest to equality at area 1,434,966 where $U=993$, $V=681$ and $s_{32}=211{,}935$.

For the full outward overflow $O$, keep $B$ for gains from below and $E$ for the [allowance beyond boundary records](llrr_record_laps.md#two-ways-to-break-a-record). The theorem `square_by_age` proves

```math
10U^2+15V^2+12B^2+36E^2\le144s_{32}
\quad\Longrightarrow\quad O^2\le40s_{32}.
```

The sufficient joint test failed at areas 64, 94 and 452 only. The original overflow square test passed there. **The uniform bounds remain open.** A particularly useful next question is what limits $V$. Each of those witnesses comes from outside the previous contact’s support. One needs to control the cumulative gain from returning to older sites, including returns of odd separation.

The [older-opening analysis](llrr_older_openings.md) counts how often each site can supply $V$, certifies how much reuse is forced and separates the contributions of light and frequently visited sites.

## Evidence and reproduction

The [phase census](../scripts/pending_survival.cpp) replayed 60 billion physical steps from blank. It measured 56,598 completed return gaps and excluded the unfinished gap. The remaining 4,197,939 completed gaps have zero outward overflow by the previous no-return theorem. [SurvivalWitness.lean](../TurmiteLean/Parity/SurvivalWitness.lean) checks the split, both separate inequalities and the joint exceptions using the [compact table](llrr_lap_range_evidence/survival.csv) and earlier tables.

The [independent audit](../scripts/check_pending_survival.cpp) inferred pairing from equal successive turns and used the lap parity to predict reinforcement on the [four archived direction tapes](llrr_flexible_alignment.md#reproduce). It located two further examples on a separate board. All shared counts agree on [the six cases](llrr_lap_range_evidence/survival_cases.csv). A direction tape alone does not determine whether a site seen just once has an open pair. The [inventory audit](../scripts/pending_inventory.cpp) therefore starts from blank and reads the actual phase. [SurvivalExample.lean](../TurmiteLean/Parity/SurvivalExample.lean) checks the arithmetic and constraints for the 643 events. The trajectories, classifications and alignment of the tables remain external computations. These results extend the existing lap formalism without adding manuscript hypotheses.

In the event file, `record` is the previous strict record and `contact` the previous contact. `reach` is the last piece with an outward departure, and `depth` measures the intervening pause after `record`. `cancelled` is a subset of `wrong_parity`. The columns `on_record` and `older` divide `carried` by opening piece. `on_contact` counts outward matches opened at `contact`. The columns `added` and `shared` compare the current support with that contact. In the compact table, `miss`, `grazed` and `crossed` are gains, and `recent_A` and `remote_A` are $U,V$. The [summary](llrr_lap_range_evidence/survival_summary.txt) includes a hash of the full census.

From the repository root, use a fresh output directory and the archived tapes.

```sh
out=out/survival
ev=docs/llrr_lap_range_evidence
mkdir -p "$out/audit"
c++ -O3 -std=c++17 scripts/pending_survival.cpp -o "$out/scan"
c++ -O3 -std=c++17 scripts/pending_inventory.cpp -o "$out/inventory"
c++ -O3 -std=c++17 scripts/check_pending_survival.cpp -o "$out/check"
"$out/scan" 60000000000 > "$out/survival.csv" 2> "$out/summary.txt"
"$out/inventory" "$ev/zero_events.csv" > "$out/inventory.csv"
"$out/check" out/flex/tapes "$out/audit" > "$out/audit/examples.csv"
python3 -B scripts/summarize_survival.py "$out/survival.csv" "$out/inventory.csv" "$out/audit" "$ev" "$out/report"
for f in "$out/report"/survival*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
