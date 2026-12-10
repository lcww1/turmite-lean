# A quadratic criterion for LLRR discovery gaps

The blank LLRR ant can return to the same pose many times before discovering a cell. Count a discovery at the first departure from the cell. Write $m$ for the number of cells already discovered at the opening clock, and $n$ for the number of consecutive departures that stay within them. The question is whether $n$ admits a polynomial bound in $m$ valid at every clock.

Lean proves a conditional quadratic bound using a count $P$ obtained from the ordered visits. On a closed interval, $P\le 2m$ implies $n\le 6m^2$. With arbitrary endpoints it implies $n\le 8m^2$. The criterion held on all 2,967 fully bracketed plateaus of complete blank laps through 200 million moves. A 64-cell blank plateau gives a kernel-checked counterexample to $P\le m$. Whether $P\le 2m$ holds at every scale is open. [General proof](../TurmiteLean/Parity/PairedDepartureBudget.lean) · [64-cell example](../TurmiteLean/Parity/PairedDepartureExample.lean)

## Which visits count?

At each cell, start counting visits afresh when the interval opens. In consecutive blocks of four local reads, pair the first with the third and the second with the fourth. A final block of three still has its first pair. At most two reads per cell remain unpaired.

The paired symbols differ by two modulo four and therefore specify opposite turns. Checkerboard parity fixes the incoming axis at each cell. The same incoming heading on the two reads produces opposite exits. A reversed incoming heading produces two identical exits, which we call a *failed pair*. [Physical pair lemma](../TurmiteLean/Parity/PairedDepartureBudget.lean)

Count an east-going failed pair as $+1$ in its column and a west-going pair as $-1$ in its column. Count north and south in the same way in each row. Take the absolute value of each line's total, then sum over the lines to get $P$. Each pair corresponds to two physical exits, so the Lean expression `variation (failedEvents L t)` equals $2P$. Reads on different lines do not cancel.

## Why this bounds the clock

Let $U$ count unpaired reads and $s$ be the larger of the numbers of occupied columns and occupied rows. For a closed-position interval, Lean proves

$$
n\le s(U+2P)\le m(2m+2P).
$$

One way to see the bound is to place a mark on every occupied row and column and sum the head's distances to these lines. Two opposite departures from the same cell increase this potential by at least two in total. They contribute nothing to the remaining directional imbalance. The contribution of each surviving signed exit is bounded by the number of marks on its axis. On a closed interval the potential returns to its opening value. On an open interval its endpoint increase is at most $2m^2$ because a unit-step coordinate path departs from every intervening coordinate, even when it ends at a new cell. The theorems allow any initial LLRR colour field, and the opening footprint may be replaced by any finite list of distinct cells containing the departures. [Interval and area bounds](../TurmiteLean/Parity/PairedDepartureBudget.lean)

This is an estimate in terms of the interval's traffic. Computing $P$ requires information from the walk after the opening. The earlier geometric deadline can be evaluated at the opening clock. The November face-traffic construction already showed that large directed flows can satisfy shared-edge balance and the local totals of left and right turns. A proof of the new linear premise must use additional constraints of the reachable blank walk. [Opening-footprint deadline](../TurmiteLean/Parity/InteriorDuration.lean)

## The 106 corner-free laps

From clock 23,160 to 25,608, the ant took 2,448 steps on a 730-cell opening footprint with $s=32$. Pairing left 424 unpaired reads and 518 failed pairs. Cancellation within individual lines reduced the latter count to $P=190$. The paired estimate on the recorded traffic is $32(424+2\cdot190)=25{,}728$. Counting all signed exits directly gives line variation 464 and the tighter estimate $32\cdot464=14{,}848$. Both use measured traffic. The earlier colour-and-geometry bound of 14,102,953,304,500 uses only opening data and the condition that the laps avoid the corners. [Replay](../scripts/measure_paired_departures.py)

## Testing the linear premise

A plateau in the table is a maximal nonempty sequence of complete north-facing origin laps on the same footprint. A discovery in the next lap closes the sequence. An unfinished sequence at the end of a replay is excluded. Each observation restarts the local pair slots at its own opening clock.

| Blank-walk sample | Completed intervals | Largest $P/m$ | Intervals above $2m$ in signed pairs |
| --- | ---: | ---: | ---: |
| Complete-lap plateaus through move 20,000,000 | 919 | 107/64 = 1.671875 | 0 |
| Plateau across the 20,000,000 split | 1 | 2,777/39,030 | 0 |
| Plateaus opening at or after move 20,000,000 and bracketed by move 200,000,000 | 2,047 | 9,281/29,650 ≈ 0.3130 | 0 |
| Physical gaps between consecutive discoveries through move 20,000,000 | 39,029 | 111/64 = 1.734375 | 0 |

The coefficient two was chosen after the first 20 million moves and held fixed for the later plateau sample. These are successive observations of one deterministic orbit. The largest later ratio occurred over 683,684 moves on 59,300 opening cells, with 159,540 failed pairs and 18,562 signed pairs after cancellation. The longest later plateau lasted 1,217,972 moves on 144,854 cells and had $P=25{,}510$. The physical-gap sample includes 19,742 zero-length gaps and excludes 47,589 trailing old-cell departures after the last discovery. Its longest complete gap lasted 285,263 moves. [Plateau measurement](../scripts/measure_paired_departures.py) · [Physical-gap measurement](../scripts/measure_paired_discovery_gaps.py)

A short interval passes automatically because each failed pair consumes two moves. Of the 2,047 later plateaus, 59 lasted more than $4m$ moves, and five actually had more than $2m$ failed pairs before cancellation. All five passed after cancellation. The corresponding counts in the initial sample were 39 and one. All 2,967 opening and closing clocks, lap indices and footprint areas also matched the earlier plateau ledger.

For the 64-cell counterexample, Lean computes the literal blank walk, proves that both endpoints (332 and 1,072) are north-facing returns, checks that the 740 departures stay on the opening footprint, and obtains $P=107$. This rules out allocating one surviving pair to each opening cell. Column $x=1$ alone has eight opening cells and a surplus of 17 west-going pairs. Lean checks these values too. A proof that budgets two pairs independently per cell in each line would already fail in this column. [Kernel-checked witness](../TurmiteLean/Parity/PairedDepartureExample.lean)

The remaining target is a uniform upper bound on the signed surplus left on the lines by the blank dynamics. Even $P=O(m^q)$ for some fixed $q\ge1$ would give a polynomial interval bound. A quadratic bound on each discovery gap would give a cubic bound by summing over all area ranks up to $m$. The stronger quadratic bound on cumulative growth time is a separate question. [Existing growth-clock reductions](https://github.com/lcww1/turmite-lean/blob/b6363a65edbba1b33ecfabc65a33be55ebb675a9/docs/m2_plateau_reduction_report.md)

A follow-up identifies the four-visit cancellation within each of the five later exceptions and proves a chronological line bound that also covers the 64-cell witness. [Visit order, counts and Lean lemmas](llrr_paired_visit_order.md)

## Reproduce

Use the repository's pinned Lean 4.34.1 toolchain and Python 3. The plateau script first checks the 26,908-move prefix against the retained pose digest. The default Lake target also builds the finite witness.

```sh
lake build TurmiteLean.Parity.PairedDepartureExample
python3 -B scripts/measure_paired_departures.py --steps 20000000
python3 -B scripts/measure_paired_departures.py --steps 200000000 --holdout-from 20000000
python3 -B scripts/measure_paired_discovery_gaps.py --steps 20000000
```
