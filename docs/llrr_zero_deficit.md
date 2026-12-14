# What lets an outward record continue?

**A line can wait through many returns without losing its chance to set a record.** The relevant clock is the last change in the line’s score. In the [847 record-setting pieces](llrr_record_laps.md), almost half of the gain earned at zero deficit came after a pause.

For example, column $x=-785$ finished piece 94,053 at a new high of 49. Its next score change came on piece 179,798. There were no reinforcing matches on the column in the intervening 85,744 pieces. Eight outward matches then beat four inward matches, taking the high to 53. All eight outward suppliers were new to this streak. Other departures can occur while the score stays flat.

## How the line got to its high

Split the gap between two discoveries at north-facing returns to the origin. For each line let $m_\ell$ count the distinct departure sites in the whole gap and set $b=\lfloor m_\ell/8\rfloor$. Use the same [line orientations and pairing phase](llrr_record_laps.md#the-record-test) throughout. At entry let $d$ be the distance from the current score to the larger of $b$ and the greatest boundary score reached so far. Initially $d=b$.

Let $p,q$ count outward and inward first exits matching pending aligned pairs. A new record gains $(p-q-d)_+$. The next deficit is $(d+q-p)_+$. Write $A$ for the sum of gains with $d=0$. A piece with $p=q$ preserves the deficit, even if both counts are positive.

[ZeroDeficit.lean](../TurmiteLean/Parity/ZeroDeficit.lean) proves the classification (`gate`, `by_source`). Ignore flat pieces when looking for the last score change. Before a positive gain at zero deficit there are only four possibilities.

| Previous change on this line | Records in the late gap | Gain |
| --- | ---: | ---: |
| None, with $b=0$ | 0 | 0 |
| Exact return from below, $p=q+d$ with $d>0$ | 307 | 702 |
| Strict record in the immediately preceding piece | 363 | 1,012 |
| Strict record followed by at least one flat piece | 643 | 1,664 |
| **Total at zero deficit** | **1,313** | **3,378** |

The previous strict record could itself have started below threshold. Of the delayed gain, 324 units followed a pause containing at least one piece with $p=q>0$. The other 1,340 followed pauses with no matches. The [1,313 events](llrr_lap_range_evidence/zero_events.csv) come from the gap at opening area 2,538,664. This is a count of line records, so a single piece can contribute several times.

## Which sites can pay again?

Call the preceding nonflat piece $i$ and the new zero-deficit record $j$. Write $R$ for the number of distinct outward contributors at $i$ that made an outward departure strictly between $i$ and $j$. It can be computed before $j$. The [previous change theorem](../TurmiteLean/Parity/LevelSources.lean) gives

```math
g_i+g_j+d_i+q_i+q_j\ \le\ m_\ell+R .
```

Indeed the left side is $p_i+p_j$, including when $i$ is an exact contact with $g_i=0$. Double counting a site requires a new outward departure there by [`repeat_requires_exit`](../TurmiteLean/Parity/RecordSites.lean). For consecutive pieces $R=0$. A flat pause may allow new outward departures, even if it has no matches. The theorem uses the actual lap structure of $i$ and allows any number of intervening flat pieces.

For a separate measure of reuse, start a streak on the first zero-deficit gain and end it when the deficit becomes positive. Count a site as old if it supplied an earlier **zero-deficit record** in the same streak. This can include a record more than one piece back. In 664 streaks there were 7,061 outward and 3,683 inward matches on the gaining pieces. Only 114 of those outward matches were old. If a piece has $r$ old contributors, it must use at least $(r-q)_+$ old sites when selecting $p-q$ witnesses. These minima sum to **23**. This measures eligibility relative to all earlier suppliers, regardless of which witnesses were previously chosen.

### Were the pairs already open?

A site can be new to a streak of records while its matching pair has been open for a long time. On column $-785$ all eight outward pairs in the example above were already pending at the end of piece 94,053.

Let $c$ count outward matches whose site had **no departure** during the pause, and $n$ the rest. The first group already had its outward half-pair at the start of the pause. A match in the second group uses a half-pair opened during the pause. For $g=c+n-q>0$, selecting any $g$ of the outward matches uses between $(c-q)_+$ and $\min(c,g)$ carried pairs. This gives two distinct controls. If the previous piece had $p_i$ outward matches, [LevelCarry.lean](../TurmiteLean/Parity/LevelCarry.lean) proves

```math
p_i+c\le m_\ell,\qquad
p_i+g\le m_\ell+(n-q)_+ .
```

The first inequality holds because a contributor at $i$ cannot still have the same outward half-pair pending immediately afterwards. Only openings **during** the pause in excess of the opposition can increase the second bound beyond line capacity. The result allows arbitrary intervening activity at other sites.

| Kind of pause | Records | Carried matches | Opened in pause | Inward matches | Gain | Carried units among selected witnesses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| No matches | 502 | 2,844 | 50 | 1,554 | 1,340 | 1,296 to 1,306 |
| Some equal positive counts | 141 | 382 | 270 | 328 | 324 | 132 to 246 |

[LevelCarryWitness.lean](../TurmiteLean/Parity/LevelCarryWitness.lean) checks these totals from the event table. Summing $(n-q)_+$ **per event** gives just 34 units in the first row and 78 in the second. The minimum and maximum count choices of witnesses for a net gain. They do not posit any extra rule pairing one site’s gain with another’s loss.

## What reflection controls

[LevelMirror.lean](../TurmiteLean/Parity/LevelMirror.lean) extends [the shared drift theorem](llrr_record_laps.md#why-reflected-rows-can-set-records-together) to a stretch of complete laps. Assume a block-aligned reflection-invariant field and rows $y>0$ and $-1-y$. Suppose the upper row starts and ends every piece at zero deficit. Write $a$ for its gain. Let $l'$ be the lower row’s total record gain, and $d',e'$ its entering and final deficits. Write $\Delta T$ and $\Delta T'$ for the changes in their inward-signed unmatched corrections across the whole stretch.

```math
2(a-l'-d'+e')=\Delta T-\Delta T',
\qquad 2a\le 2(l'+d')+(\Delta T-\Delta T')_+ .
```

In `partner` the lower row may fall below its high. Summing the balance on each row cancels their common raw outward drift. Only the endpoint corrections remain. In the late example, 36 of the 80 [simultaneous row records](llrr_lap_range_evidence/record_mirrors.csv) started at zero deficit on **both** rows. They supplied 157 units. The absolute differences of the two gains summed to 37. The theorem does not cover the opening or closing fragment unless it is a complete lap.

## Two aggregate bounds

Let $T$ combine the opening and exact-contact gains, $J$ be the immediate continuation gain and $D$ the delayed gain. Summing over the lines with their own initial deficits, `sources` and `source_bound` prove

```math
A=T+J+D,\qquad
A^2\le K=4(T^2+J^2)+2D^2 .
```

The slack is $2(T-J)^2+(T+J-D)^2$. The weights were chosen after looking at the data. The closest case in the census is area **1,434,966**, with $(T,J,D)=(443,466,765)$. Here $3K=8{,}472{,}210$ and $40s_{32}=8{,}477{,}400$, where $s_{32}$ counts sites with one to 32 departures during the gap.

The second bound uses a finite counter for each line. Start at $z=b$, choose a nonnegative integer cap $c$ for that line and update after each piece.

```math
z_{\rm next}=\min(c,(z+q-p)_+),\qquad
U=\sum_{\ell,i:\ z_{\ell,i}=0}(p_{\ell,i}-q_{\ell,i})_+ .
```

The capped deficit never exceeds the true deficit. Thus $A\le U$, and raising the caps can only decrease $U$ (`aggregate`, `antitone`). The counter uses the same match stream as the exact recurrence. It still requires the line population from the whole gap.

### Exactly when does a cap overcount?

[LevelRecovery.lean](../TurmiteLean/Parity/LevelRecovery.lean) proves `exact_threshold`. At each positive drift entered **below** the true high, start at the entry boundary and scan backwards.

1. Start the running sum at zero. At each boundary after the opening, include that sum as a candidate.
2. Going back one piece adds that piece’s $p-q$. Stop as soon as the sum becomes negative. That earlier boundary was strictly higher than the entry score.
3. The smallest safe cap for this entry is one more than the largest candidate, or zero for an empty scan. Take the maximum over the line’s eligible entries.

A smaller cap charges the **entire next positive drift** to $U$ at that entry, even if the step also earns a genuine record from below. The theorem `accounting` sums those extra charges exactly. In `false_requires_recovery`, every such error has an earlier deficit strictly greater than $c$ and a subsequent recovery of at least $c$ that still fell short at entry.

At opening area 204, column zero touched only two sites. Its deficit rose from zero to two on pieces 7 and 10. Piece 11 reduced it to one. A cap of one had already dropped it to zero, so piece 14 falsely earned a unit. [LevelExample.lean](../TurmiteLean/Parity/LevelExample.lean) checks the entire 21-piece sequence of match counts. Two is the least exact cap. In the late gap, column zero needed 416 units for 831 sites. Rounding half down gave one spurious unit on piece 175,435.

### What the census establishes

In the 60-billion-step blank replay, 56,598 completed gaps had at least one return. The other 4,197,939 completed gaps have zero outward overflow by the [no-return result](llrr_return_bias.md). The unfinished gap is excluded. Across the measured gaps there were 1,116,608 zero-deficit line records worth 1,951,732 units.

| Cap per line | Gaps with $U>A$ | Extra units | Failures of $3U^2\le40s_{32}$ |
| --- | ---: | ---: | ---: |
| $\lceil m_\ell/4\rceil$ | 6,000 | 49,746 | 1 |
| $\lceil 3m_\ell/8\rceil$ | 581 | 5,170 | 0 |
| $\lceil m_\ell/2\rceil$ | 78 | 784 | 0 |
| $m_\ell$ | 0 | 0 | 0 |

The quarter cap failed only at area 1,434,966. It gave 1,746 against the true 1,674. The three-eighths cap gave 1,674. These are comparisons among tested capacities. They do not establish a universal ratio.

**Toward the square bound.** Every recorded row passed both $3K\le40s_{32}$ and $3U^2\le40s_{32}$ with the three-eighths cap. Either implies $3A^2\le40s_{32}$. To include the remaining gain $B$ from below and the allowance $E$ for intralap peaks and reversals, use the [previous definitions](llrr_record_laps.md#two-ways-to-break-a-record). The theorems `square_of_sources` and `square_of_cap` give the following implications for a block-aligned physical walk, using its actual lap partition.

```math
X+2B^2+6E^2\le24s_{32}\quad\Longrightarrow\quad O^2\le40s_{32}
\qquad (X=K\ \text{or}\ U^2).
```

For both choices, the sufficient joint test failed at areas 64, 94 and 452 only. The original overflow square test passed there. The new definitions and tests extend the record analysis. They take no additional dynamical bound from the manuscript.

The remaining problem is to prove a growth estimate for the number and size of these gains along the blank orbit. The linewise restriction on reuse does not limit how many different sites can be ready together. The largest delayed contribution comes from pending signs that survive a pause with no matches. A next target is to bound how many such signs can survive together and then meet an outward first exit on the same return. Counting the length of the pause alone misses this restriction.

The [follow-up on pending pairs](llrr_pending_survival.md) proves the parity test for a surviving opening, a bound on spending the original inventory across many laps and a lower bound on the change of sites required by an even separation.

## Evidence and reproduction

The [phase replay](../scripts/zero_deficit.cpp) tracks the full deficit and nine capped counters. The [independent audit](../scripts/check_zero_deficit.cpp) infers matches from successive equal turns and exits on the [four archived direction tapes](llrr_flexible_alignment.md#reproduce) and locates two more gaps on a separate blank board. It reconstructs the capped totals from the minimum score since the last strictly higher boundary. The [six cases](llrr_lap_range_evidence/zero_cases.csv) agree on every shared field. The [line table](llrr_lap_range_evidence/zero_depths.csv) lists positive minimum capacities with a witnessing piece, its true entry deficit and its net rise.

[LevelWitness.lean](../TurmiteLean/Parity/LevelWitness.lean) checks arithmetic on the [56,598 recorded splits](llrr_lap_range_evidence/zero.csv), aligned with the earlier record, peak and outward tables. The walk, match extraction, cap values, completeness and table alignment are external inputs. The [summary](llrr_lap_range_evidence/zero_summary.txt) gives the raw census hash and counts.

The four cap columns in the compact table round the indicated fractions of $m_\ell$ **up**. In the six cases, `cap1` through `cap4` instead multiply the already rounded-down tolerance by one through four. In the event file, `last_change` and `last_record` use $-1$ when absent, `balanced` counts intervening pieces with equal positive match counts, `first` is the first gaining piece of the streak, `old` counts repeated outward suppliers within it and `carried` counts outward matches whose opening piece is at or before `last_change`. The `balanced` column in the cases sums the delayed gain following such a balanced pause.

Run from the repository root with a fresh directory and the archived tapes in `out/flex/tapes`.

```sh
out=out/zero
ev=docs/llrr_lap_range_evidence
mkdir -p "$out/audit"
c++ -O3 -std=c++17 scripts/zero_deficit.cpp -o "$out/scan"
c++ -O3 -std=c++17 scripts/check_zero_deficit.cpp -o "$out/check"
"$out/scan" 60000000000 > "$out/zero.csv" 2> "$out/summary.txt"
"$out/check" out/flex/tapes "$out/audit" > "$out/audit/examples.csv" 2> "$out/small.txt"
python3 -B scripts/summarize_zero.py "$out/zero.csv" "$out/audit" "$ev" "$out/report"
for f in "$out/report"/zero*
do
  cmp "$f" "$ev/$(basename "$f")"
done
lake build
lake env leanchecker -v
```
