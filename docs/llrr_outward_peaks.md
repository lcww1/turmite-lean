# Outward prefix peaks and cancellation within a lap

**A lap can raise a line’s score only at sites that were already waiting for a matching outward exit when the lap began.** Their first exits decide which of those opportunities pay out. The order of the completions then matters. An inward completion immediately followed by an outward one can be deleted without changing the peak.

Lean proves these statements and an aggregate upper bound. One round of such deletions was enough to remove the three large failures of a simpler estimate in the 60-billion-step blank LLRR replay. **A uniform bound by the number of lightly visited sites is still open.**

## A large peak and a large recovery

The gap at opening area 2,538,664 contains 194,005 full laps between two partial laps. The [direction-tape audit](llrr_lap_range_evidence/peak_words.csv) gives two very different reasons for outward overflow.

| Column | Sites | Tolerance | Peak score | Final score | Peak excess | Additional overflow | Total outward |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $-146$ | 760 | 95 | 286 | 280 | 191 | 0 | 191 |
| $0$ | 831 | 103 | 247 | 33 | 144 | 217 | 361 |

Column $-146$ had the largest peak excess of any line. Column zero supplied **217 of the 227 additional units** in the entire gap. Looking only at its closing score of 33 would miss all 361 of its outward overflows.

## What controls the peak?

Use the [outward conventions](llrr_outward_excursions.md#what-one-overflow-forces). A gap begins immediately after one discovery departure and ends before the next. A line is a column for horizontal departures or a row for vertical departures. Omit the vertical departures on the gate row $y=-1$. Pair local LLRR reads at their actual phases, skipping a leading orphan if needed. A completed pair of equal exits scores $+1$ outward or $-1$ inward. Opposite exits score zero.

Write $F_\ell(t)$ for this **unclipped** score on line $\ell$ through a prefix $t$ of the gap, including the empty prefix. For $s_\ell$ distinct departure sites on that line over the full gap, set

```math
b_\ell=\lfloor s_\ell/8\rfloor,\qquad
h_\ell=\max_t F_\ell(t),\qquad
H_\ell=(h_\ell-b_\ell)_+,\qquad H=\sum_\ell H_\ell.
```

Here $(x)_+=\max(0,x)$. Pairing, scores and tolerance carry across lap boundaries. Each line can attain its maximum at a different time.

### Traffic on the two neighbouring cuts

Let $G_\ell$ be the number of outward departures minus inward departures before pairing. Let $T_\ell$ be the inward-signed contribution of the unmatched exits, including leading orphans. Then $2F_\ell=G_\ell+T_\ell$. The earlier [cut identity](../TurmiteLean/Parity/SignedCutSurplus.lean) expresses $G_\ell$ as the oriented difference of the two neighbouring one-way crossing counts plus an endpoint correction.

The [peak theorem](../TurmiteLean/Parity/OutwardPeak.lean) gives a useful way to retain the timing. With $g_\ell=\max_t G_\ell(t)$,

```math
2h_\ell=g_\ell+\max_t\bigl(T_\ell(t)-(g_\ell-G_\ell(t))\bigr).
```

A large unmatched correction helps only after deducting the shortfall in raw traffic at that same clock. At the peak on column $-146$, the two terms $G,T$ were $573,-1$. On column zero they were $500,-6$. Across the 204 lines with positive peak excess, evaluated at each line’s first peak, the [totals](llrr_lap_range_evidence/peak_cases.csv) give

```math
2H=41{,}399+1{,}877-2\cdot16{,}178=10{,}920.
```

### What can enter from a new lap?

A piece of one canonical lap never repeats a directed departure. At a fixed site the outgoing axis is fixed, so two visits within the piece must have opposite exits. A reinforcing pair therefore cannot start and finish inside that piece.

[PeakPending.lean](../TurmiteLean/Parity/PeakPending.lean) makes this quantitative. A pending half-pair is a last read, still waiting for its mate after the leading orphan and all complete pairs have been removed. The theorem `lap_first_exits` counts one outward completion exactly at each site with a pending outward sign at entry and an outward first exit in the piece. It applies to partial laps too.

If a line starts the piece at score $f$ with $D$ pending outward sites, it can reach at most $f+D$. In particular, $D\le b_\ell-f$ prevents any excess in that piece. The theorem `cut_certificate` expresses this test in terms of the neighbouring cuts, endpoints and unmatched signs at entry. The first piece of the gap has no pending half-pairs.

## Using the order of completions

Keep the nonzero signs on one line in one lap piece. In the word `− + + − +`, the maximum prefix sum is 1. Deleting the two disjoint `− +` pairs leaves just `+`. Each deletion removes a dip followed by a return to the previous level. It changes neither the high point nor the final score.

Let $A_d(w)$ be the number of plus signs remaining after $d$ simultaneous rounds, with new neighbours considered on the next round. At depth zero this counts all outward completions. At depth one it counts the initial sign if positive, plus every occurrence of `+ +`, including overlaps. A plus immediately preceded by a minus has already been cancelled. Only the order of nonzero completions matters.

For a lap piece $B$ starting at prefix $p_B$, let $w_{\ell,B}$ be its sign word. Use the actual gap opening and the full gap tolerance throughout. Define

```math
J_d=\sum_\ell
  \left(\max_B \bigl(F_\ell(p_B)+A_d(w_{\ell,B})\bigr)-b_\ell\right)_+.
```

Include the closing score as an additional candidate. Write $L$ for the same excess computed only from scores at the boundaries, including both endpoints. [PeakCancellation.lean](../TurmiteLean/Parity/PeakCancellation.lean) proves the deletion rule and the one-round counting formula. [PeakBound.lean](../TurmiteLean/Parity/PeakBound.lean) proves the following sandwich with no growth or frequency hypotheses.

```math
L\le H\le J_{d+1}\le J_d .
```

The result holds for any partition with consistent pairing, and `lap_bound` specializes it to the actual lap clock. After enough rounds each local word has all its surviving plus signs before the minus signs. The bound then equals the exact peak excess (`envelope_exact`). The proof allows as many rounds as the longest piece has steps. A few rounds can suffice for the aggregate much earlier.

| Opening area | Boundaries $L$ | $J_0$ | $J_1$ | $J_2$ | $J_4$ | $J_8$ | Exact $H$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 368,482 | 1,693 | 2,126 | 1,844 | 1,810 | 1,804 | 1,804 | 1,804 |
| 1,434,966 | 2,488 | 3,050 | 2,702 | 2,645 | 2,632 | 2,632 | 2,632 |
| 1,802,580 | 4,336 | 5,452 | 4,714 | 4,594 | 4,566 | 4,566 | 4,566 |
| 2,538,664 | 5,192 | 6,799 | 5,736 | 5,522 | 5,461 | 5,460 | 5,460 |

## From peak excess to total outward overflow

Let $I_\ell(t)$ count discarded **inward** units through prefix $t$ when the signed balance is clipped to $[-b_\ell,b_\ell]$. Define the extra cost of recovering from inward overflow by

```math
V_\ell=\max_t\left(I_\ell(t)-
  \bigl(\max(b_\ell,h_\ell)-F_\ell(t)\bigr)\right)_+,\qquad V=\sum_\ell V_\ell .
```

Only the inward units remaining after paying the current distance back to the peak or the tolerance can cause extra outward charges. The theorem `split_total` proves the exact equality $O=H+V$. This includes lines whose raw score never exceeds tolerance. In 347 recorded return gaps, $H=0$ but $O>0$.

Let $s_{32}$ count distinct sites with one to 32 departures in this gap. For any cancellation depth, the new sufficient condition is

```math
J_d^2+9V^2\le36s_{32}
\quad\Longrightarrow\quad
O^2\le40s_{32}.
```

Indeed $O\le J_d+V$ and $10(J_d^2+9V^2)-9(J_d+V)^2=(J_d-9V)^2$. The theorem `square_of_laps` proves the implication. For a blank gap with sufficiently large opening area or duration, `eventual_of_laps` then gives $64O\le s$ under this condition, using the [earlier escape argument](llrr_outward_excursions.md#an-eventual-theorem-with-a-different-hypothesis).

### The finite test

[PeakWitness.lean](../TurmiteLean/Parity/PeakWitness.lean) checks arithmetic on [all 56,598 recorded return gaps](llrr_lap_range_evidence/peaks.csv), joined by opening area to the [outward counts](llrr_lap_range_evidence/outward.csv). The previous no-return theorem gives $O=0$ on the other 4,197,939 completed gaps. The unfinished interval at step 60 billion is excluded.

- $H^2\le33s_{32}$ and $2J_1^2\le69s_{32}$ held in every recorded row. One round was exact in 38,727 rows. The peak component accounted for 3,342,786 of 3,519,159 outward units, about 95%.
- With no deletions the combined test failed at opening areas 64, 94, 452, 1,434,966, 1,802,580 and 2,538,664. With one round it failed only at **64, 94 and 452**. At area 64, for example, $H=J_1=3$, $V=44$ and $s_{32}=58$. Further peak reductions cannot fix that failure. The original $47^2\le40\cdot58$ still holds.
- Above area 452 the closest pass was at 1,434,966. Here $H=2{,}632$, $J_1=2{,}702$, $V=120$ and $s_{32}=211{,}935$. The combined ratio was about 35.06 against 36. For the late gap at 2,538,664, the ratio was about 28.29.

The estimates are sufficient choices investigated on this census. The external replays measure the orbit, the sign words and the statistics. Kernel reduction verifies the inequalities and exceptions on the imported integers. The physical theorems use the existing LLRR walk and lap definitions without new manuscript assumptions.

**The remaining problem is dynamical.** Why should lines with long runs of outward completions start those laps with enough inward bias to absorb them? At a boundary the number of pending sites is a first upper bound. The sharper count depends on which pending sites the lap reaches first and whether their signs agree. A separate question concerns the concentration of $V$ on column zero. The 217 units in the late gap make that column a particularly informative case for studying reversals.

The [analysis of cumulative bias between returns](llrr_return_bias.md) proves how much earlier inward drift a line must retain to recover its boundary peak exactly. It separates that cost from the remaining allowance for within-lap peaks and reversals.

## Reproduction

The [phase scan](../scripts/outward_peaks.cpp) uses actual LLRR phases and keeps each line’s pairing clock running across returns. It calculates $J_1$ by counting adjacent inward–outward pairs. A [separate word audit](../scripts/check_peak_words.cpp) reconstructs reinforcement from consecutive equal turns and exits at a site. It deletes adjacent pairs explicitly on the [four archived direction tapes](llrr_flexible_alignment.md#reproduce), then independently walks from blank to the gap at area 1,434,966. The [comparison script](../scripts/summarize_peaks.py) checks every overlap against the published outward census and writes the tables. The full raw replay hash is in [the summary](llrr_lap_range_evidence/peak_summary.txt).

In the detailed rows, `peak` is $H$, `boundary` is $L$, `lap_bound` is $J_0$ and `adjacent` is $J_1$. The fields `w4` through `w64` are alternative zero-round bounds with each lap piece further divided every 4 to 64 physical departures on the line. For lines with positive excess, `bands` sums tolerances, `raw_at` and `tail_at` use the first maximizing prefix per line, and `raw_loss` sums the difference between maximum raw lead and raw lead at that prefix. `raw_excess` sums the positive parts of the maximum raw lead minus twice the tolerance over all lines. `edge` counts peak excess first attained in the opening or closing lap piece. `tail_only` counts excess from lines whose raw lead never exceeded twice the tolerance. In the word audit `passes` counts rounds until every word has stabilized, which can take longer than reaching the exact aggregate.

From the repository root with a fresh output directory and the four tapes in `out/flex/tapes`, run

```sh
lake build
ev=docs/llrr_lap_range_evidence
out=out/peaks
mkdir -p "$out"
c++ -std=c++17 -O3 scripts/outward_peaks.cpp -o "$out/scan"
c++ -std=c++17 -O3 scripts/check_peak_words.cpp -o "$out/check"
"$out/scan" 60000000000 > "$out/peaks.csv" 2> "$out/summary.txt"
"$out/check" out/flex/tapes > "$out/words.csv"
python3 -B scripts/summarize_peaks.py "$out/peaks.csv" "$out/words.csv" "$ev" "$out/report"
for f in peaks.csv peak_cases.csv peak_words.csv peak_summary.txt
do
  cmp "$out/report/$f" "$ev/$f"
done
```
