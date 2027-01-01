# A contradiction at three individual visits

**LRRRL · Clockwise squares · Lean 4.34.1**

The three tested contacts require three internal arrivals. The squares supply exactly two. The discrepancy uses two first visits and a fifth visit. No comparison of entire words or four-step timing is needed.

## Exact local counts

Each square starts fresh. Corners are numbered clockwise from 0 and edge i goes from i to i+1 modulo four. An internal arrival comes along the preceding edge. An external departure permits a subsequent exterior entry at any corner. A complete history starts and ends outside. All corners must share the same history within a square.

| Square | Visits | Clockwise crossings | Tested internal arrivals | Total |
|---|---|---|---|---:|
| A | 16,11,11,11 | 8,7,8,7 | corner 2 on visit 5 | 0 |
| B | 11,6,6,6 | 3,4,3,4 | corner 0 on visit 5 and corners 1,3 on visit 1 | 1 |
| D | 6,6,6,6 | 3,2,3,2 | corners 1,3 on visit 1 | 1 |

Each total holds for **every** complete local history. Lean proves the equalities in [Trio.scores](Trio.lean) by checking the transitions on 3,968, 1,156 and 1,275 states. The proof checks that all corner indices advance correctly and reads the actual position in each arrival list. Lean uses zero-based positions, so visit five has index four.

## The contradiction

Match A2 with B0 on the fifth visit. Since A contributes zero, B0 must contribute one. That exhausts B's total. Its corners 1 and 3 both have external first arrivals. Match those two visits with D3 and D1 respectively. Both would have to be internal, but D has exactly one. [Trio.impossible](Trio.lean) uses only these three equalities. Every other contact is free.

## Replay

Run `sh verify.sh` in this directory with Python 3.13 and Lean 4.34.1. The generator supplies coverage tables. The Lean kernel checks all four steps available at each listed state, including the effects on the visit counters. The proof uses the local quota model described in the [companion visit-six note](../Lean/). The visit count now has five bits per corner to accommodate sixteen visits. The three single-square certificates use propext and Quot.sound. The final equalities and contradiction also depend on Classical.choice. The independent exterior-entry enumerator agrees on the three sets of attainable scores.
