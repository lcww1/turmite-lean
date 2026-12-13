# Odd laps, reflected visits and the remaining lines

**Each south pair away from the gate corresponds to one earlier upper visit on an odd lap.** Subtract the upper visits whose lower partners finish pairs opened before the gap. This gives an exact formula for $Q$, including gaps cut out of the middle of laps.

For all other lines, Lean gives an aggregate bound by counting how much signed bias escapes a fixed interval on each line. The two results combine to give a test for $C\le 2(m-s)$. The test passed all **2,835 completed long gaps above area 400** in the 50-billion-move blank replay. A proof that it holds eventually is still open.

## What the odd laps count

Take the physical steps just after one discovery departure and before the next. Write $n$ for their number, $m$ for the opening footprint area, $s$ for the number of distinct departure sites in this gap and $u=m-s$ for the untouched area. A long gap has $n>2m+1$. Start with a block-aligned, reflection-invariant LLRR symbol field, which includes the blank field. The two discovery clocks are the only freshness hypotheses needed for the reflection argument.

Use the [aligned pairs](llrr_single_pass_bias.md) starting at phase 0 or 2, scored at their second departure. On the line of vertical exits at $y=-1$, the [gate](llrr_origin_geometry.md) is $(0,-1)$. Away from it, eligible sites are $(x,-1)$ for nonzero even $x$. Every departure there goes south.

1. The north edge there has never been used. The south counter therefore has the same parity as the current symbol. Just before departure the counter also has the parity of the lap. Thus these sites **open pairs on even laps and close them on odd laps**.
2. A discovery can only occur on an even lap. Every odd lap in the gap is therefore complete. The [mirror theorem](../TurmiteLean/Parity/OriginMirror.lean) matches each lower visit at offset $j$ with an earlier visit at $(x,0)$, at offset $L-1-j$ of that same lap of length $L$.
3. A lower site's first read in the gap can close a pair whose first read was outside it. Call this an orphan. There is at most one per touched lower site.

Let $U$ be the total visits to these upper partners on the odd laps, $O$ the number of orphans and $Q$ the number of completed negative pairs away from the gate. [ReflectedTraffic.lean](../TurmiteLean/Parity/ReflectedTraffic.lean) proves

```math
Q+O=U.
```

Here `off_gate_phase` proves the parity rule, `gap_reflection` removes the even fragments and `reflected_debt` sums the exact identity over the chosen sites. Taking all touched lower sites includes every corresponding upper visit, since reflection supplies a lower mate in the same complete lap.

## When do returns cover the row?

Suppose the opening discovery is away from the gate. If $k$ odd laps occur, there are $r=2k$ returns. Let $d$ count individual south departures at the gate. The earlier bound on the gate gain becomes $B=k-\lfloor d/2\rfloor$. The whole row width is at most $\max(B,Q)$.

For each odd lap let $v_i$ count upper contacts. Write $Z$ for the number with zero contacts and $X$ for the sum of visits after the first on each nonempty lap. The identity $U=k-Z+X$ gives the exact test proved in `debt_iff_discount`.

```math
Q\le B
\quad\Longleftrightarrow\quad
X+\left\lfloor\frac d2\right\rfloor\le Z+O.
```

In the long-gap replay a single odd lap made as many as **11** contacts. In 450 of the 2,842 gaps, even the average exceeded half a contact per odd lap. Nevertheless $X+d\le Z$ and $3U\le 2B$ held throughout this sample. Both are stronger than needed.

In the gap enclosing 194,005 complete laps, there are 97,003 odd laps. Of these, 61,663 miss the upper sites entirely. The other 35,340 make 12,624 extra contacts. This gives $U=47{,}964$. Deducting 67 orphans gives **$Q=47{,}897$** against $B=80{,}692$. An odd lap can make many contacts, and the empty laps more than cover the excess.

## Bounding the other lines

For every line $\ell$ except the return row, take the cumulative score $F_\ell$ of aligned pairs. Each reinforcing pair adds $+1$ for north or east, $-1$ for south or west. Other steps add zero. The prefix range $W_\ell$ is the highest score minus the lowest, including the initial zero. The target $C$ is the sum of widths over all lines including the return row.

Let $s_\ell$ count distinct departure sites on a line. Set $b_\ell=\lfloor s_\ell/8\rfloor$. This choice came from testing divisors 4, 8, 16, 32 and 64 on the same census. The proof for a single line works for any nonnegative integer tolerance $b$.

Start a running balance at zero. Add each sign in order. If that would take the balance above $b$, keep it at $b$ and count one positive overflow. At the lower end do the same for negative overflow. Let the final counts be $p_\ell$ and $q_\ell$. For example, at $b=2$ the signs $+,+,+,-,-,-,-,-$ give one overflow each way. The score moves from 0 up to 3 and down to $-2$, so its width is 5.

The true score at every prefix is the retained balance plus positive overflows minus negative overflows. A rise can use at most the total positive overflow, and a fall at most the total negative overflow. The balance can change by at most $2b$. [LineOverflow.lean](../TurmiteLean/Parity/LineOverflow.lean) proves

```math
W_\ell\le 2b_\ell+\max(p_\ell,q_\ell).
```

The greedy rule minimises **both** overflow counts (`scan_minimal`). To see why, let $p,q$ be the counts before the next score $F$. Keeping $F-p'+q'$ in the band with nondecreasing counters forces $p'\ge F+q-b$ and $q'\ge p-F-b$. Increasing a count earlier can only increase these lower bounds. The greedy rule takes the smallest possible values at each step.

Sum the tolerances to obtain $J$, and the larger overflow count per line to obtain $E$. Every touched site contributes to just one line. If $s_{-1}$ sites belong to the return row, `aggregate`, `space_bound` and `reflected_bound` give

```math
\begin{aligned}
\sum_{\ell\ne -1}W_\ell &\le E+2J, \qquad 8J+s_{-1}\le s,\\
C &\le \max(B,U-O)+E+2J .
\end{aligned}
```

The subscript $-1$ here denotes only the line of vertical departures at $y=-1$. The column $x=-1$ stays in the sum. This argument keeps whole lines intact, so it also counts cancellation across the boundary of the earlier central rectangle.

## What the aggregate bound buys

In the [recorded long gaps](llrr_lap_range_evidence/traffic.csv) the upper visits alone fit $B$, so it is safe to charge $B$ for the whole return row. The measured column below sums only the other line widths. The last two columns include the return row.

| Opening area | Measured other lines | $E$ | $2J$ | $B$ | Bound on $C$ | $2u$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 400 | 119 | 99 | 44 | 16 | 159 | 134 |
| 452 | 160 | 166 | 32 | 29 | 227 | 250 |
| 1,682 | 516 | 388 | 246 | 90 | 724 | 760 |
| 59,300 | 20,539 | 14,794 | 10,092 | 3,052 | 27,938 | 34,158 |
| 430,988 | 109,293 | 70,457 | 77,212 | 14,415 | 162,084 | 234,354 |
| 2,538,664 | 586,298 | 405,187 | 391,216 | 80,692 | 877,095 | 1,923,380 |

The bound exceeds the allowance only at opening areas 16, 34, 64, 94 and 400. At 400 the actual $C$ is 128, so the estimate loses too much. At 1,682 the estimate uses the largest fraction of the allowance among the passes above 400, leaving 36. At 430,988 the new margin is **72,270**, compared with 2,542 for the earlier [radius-40 test with the gate charge](llrr_origin_geometry.md#a-sufficient-condition-for-the-area-bound).

### The remaining mathematical target

For long gaps with an opening discovery away from the gate, `area_of_two_budgets` proves a simpler sufficient condition. It separates the amount of cancellation needed from how much of the footprint the ant uses.

```math
X+\left\lfloor d/2\right\rfloor\le Z,\qquad
s\le 4u,\qquad B+E\le u.
```

The first inequality lets the return row use $B$ even without subtracting the orphans. The second gives $2J\le u$. The third pays for the remaining cost. Together they give $C\le 2u$ and hence $s+\lfloor R/2\rfloor\le 2m$. All three held in the 2,634 recorded long gaps above area 59,300. At 59,300 itself, $B+E=17{,}846$ exceeds $u=17{,}079$, but the sharper test using the actual $J$ passes.

The crucial open question is how many overflows can accumulate without another discovery. A line at its positive limit can keep charging positive signs. After a reversal it takes a net change of $2b$ in the retained balance before negative overflow begins. This suggests bounding long persistent runs in one direction separately from repeated traversals of the band. Greedy minimality rules out reducing the counts just by recentering the band earlier.

### Why the length restriction matters

`signed_pairs_of_duration_or_traffic` starts with a distinct footprint containing every departure of the gap. If $n\le 2m+1$, the raw range satisfies $R\le n$, so the duration alone suffices. For longer gaps it is enough to verify $\max(B,U)+E+2J\le 2u$. This version does not require $Q\le B$ or a count of orphans. It proves the range inequality and **$P\le 2m$ for every slice**, including those that cut across laps or local pair boundaries.

For example, the short gap from clock 2,494,206,687 up to but excluding 2,494,304,132 opened at area 661,374. Ten returns and no south gate departures give $B=5$. Eight upper contacts and one orphan give $Q=7$. This disproves an unrestricted $Q\le B$ on the blank orbit. Its length of 97,445 already satisfies the duration test. It gives no counterexample to the area bound.

Across [3,826,309 completed gaps](llrr_lap_range_evidence/traffic_summary.txt), [701 had more upper contacts than the gate budget](llrr_lap_range_evidence/upper_exceptions.csv). The orphan correction resolved 693. Exactly [eight had $Q>B$](llrr_lap_range_evidence/debt_exceptions.csv). All eight were short, and the largest opening footprint was 3,511,762. The two independent counts agreed on the eight clocks, areas, return counts, gate south counts, $Q$ and $B$. The unfinished gap at the 50-billion-move cutoff is excluded.

The [directional overflow analysis](llrr_overflow_growth.md) separates inward from outward charges. It gives a sufficient condition for a first touch, proves $B+E\le n-s$ and checks the untouched-area test through 60 billion physical moves.

## Evidence and reproduction

The new dynamical theorems use the existing lap, reflection and physical walker definitions. They introduce no additional manuscript hypotheses. [TrafficWitness.lean](../TurmiteLean/Parity/TrafficWitness.lean) checks arithmetic on the imported long-gap table against the [return-row table](llrr_lap_range_evidence/origin.csv), including the contact identities, the sharper exception list and the three sufficient inequalities above 59,300. It also verifies that the two lists of exceptions agree after correcting for orphans and that all 701 candidates meet the duration bound. The correspondence of the numbers with the physical orbit, the C++ algorithms and the short-gap examples are external replay evidence.

The [long-gap replay](../scripts/reflected_traffic.cpp) checks each opening and closing discovery, visits, phases, reflected totals and previous widths. In `traffic.csv`, `space_j` sums tolerances for divisor $j$, `plus_j` and `minus_j` sum the directional overflow counts, and `spill_j` sums the larger count **on each line**. The diagnostic `reset_j` uses a different rule, resetting the balance to zero at overflow and charging the whole displacement of $b+1$. It is unused by the Lean criterion.

The [all-gap scan](../scripts/check_reflected.cpp) counts a pair when an odd lower read has an earlier even read inside the gap. It also checks the archived long-gap counts. The [phase check](../scripts/check_traffic_phases.cpp) implements a separate blank walker using the four phases and no lap parity or reflection. The [tape check](../scripts/check_traffic_tapes.cpp) reconstructs aligned pairs from successive equal turns and computes overflow using the cumulative score and moving interval centre. It checks all four [direction tapes](llrr_flexible_alignment.md#reproduce), including the 194,005-lap example.

From the repository root, use a fresh output directory. The final check requires the four direction tapes.

```sh
lake build
mkdir -p out/traffic
ev=docs/llrr_lap_range_evidence
out=out/traffic
c++ -O3 -std=c++17 scripts/reflected_traffic.cpp -o "$out/measure"
"$out/measure" "$ev/measured.csv" "$ev/origin.csv" > "$out/traffic.csv"
cmp "$out/traffic.csv" "$ev/traffic.csv"
c++ -O3 -std=c++17 scripts/check_reflected.cpp -o "$out/all"
"$out/all" 50000000000 "$ev/origin.csv" "$out/upper_exceptions.csv" > "$out/traffic_summary.txt"
cmp "$out/upper_exceptions.csv" "$ev/upper_exceptions.csv"
cmp "$out/traffic_summary.txt" "$ev/traffic_summary.txt"
c++ -O3 -std=c++17 scripts/check_traffic_phases.cpp -o "$out/phases"
"$out/phases" 50000000000 > "$out/debt_exceptions.csv"
cmp "$out/debt_exceptions.csv" "$ev/debt_exceptions.csv"
c++ -O3 -std=c++17 scripts/check_traffic_tapes.cpp -o "$out/tapes"
"$out/tapes" out/flex/tapes "$out/traffic.csv"
```
