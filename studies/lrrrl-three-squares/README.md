# Three clockwise squares cannot share these LRRRL histories

**Liam Welsh · 1 January 2027 · Lean 4.34.1**

Three shared sites require **24 units** of internal arrival weight. The three squares that meet there can supply at most **23**. This gives a local obstruction for the LRRRL ant. It uses visits between multiples of five, including visits 2, 3 and 4.

## The three profiles

Number the corners of each square clockwise from 0 to 3. Edge i runs from i to i+1 modulo four. The four entries in each column below are in corner order.

| Square | Visits | Directed edge traversals | Maximum credit |
|---|---|---|---:|
| A | 11, 11, 11, 11 | 6, 7, 6, 7 | 12 |
| B | 11, 11, 6, 11 | 5, 4, 5, 4 | 7 |
| C | 11, 6, 11, 6 | 5, 4, 5, 4 | 4 |

Start each corner fresh and read LRRRL repeatedly. An internal arrival is one along the preceding edge of this square. L toggles internal or external status and R preserves it. An internal departure forces an immediate internal arrival at the next corner. After an external departure allow the next external entry anywhere. Complete histories begin and end outside and have the stated counts. Each square has to use a single history for all four corners.

**Theorem.** No three such histories have complementary internal arrival bits, in visit order, at all three pairs A1/B3, A3/B1 and A2/C0. See [Three.impossible](Three.lean).

## Proof

At each paired site there are eleven visits. Assign the following weights to those visits on both incident squares.

| Pair | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A1/B3 | 0 | 1 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 1 | 0 | 6 |
| A3/B1 | 0 | 1 | 1 | 1 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| A2/C0 | 2 | 1 | 1 | 1 | 4 | 0 | 0 | 0 | 0 | 2 | 2 | 13 |

A square earns a weight exactly when it receives that arrival internally. Complementary bits would earn the weight exactly once between the two squares. The [shared-corner inequality](../lrrrl-capacity/) therefore requires

    6 + 5 + 13 ≤ 12 + 7 + 4.

This would give 24 ≤ 23. Only the 16 positive-weight visit positions are needed for the counting argument.

### Checking the three upper bounds

For a corner with n visits, I incoming edge uses and O outgoing edge uses, let l count the L turns. Here n ends in 1 modulo 5 and l = 2⌊n/5⌋ + 1. Exterior L visits start an internal traversal, interior L visits end one. Write a and b for their counts. Then a + b = l and a − b = O − I. The counts of exterior L, interior L, exterior R and interior R are consequently

    a = (l + O − I)/2,    b = l − a,    n − l − r,    r = O − a.

[Core.lean](Core.lean) tracks these four remaining counts and visits used at each corner, one four-bit field apiece. The low field of the state key gives the forced next corner, with 4 for a free exterior choice. Each step consumes the appropriate count. The final key requires all visits completed and an exterior exit.

Each table entry gives a state key, a price and four successor indices. Price zero means no completion. A positive price bounds the remaining credit plus one. The Lean kernel checks the final-state condition and every permitted step. If the successor price is positive, that price plus the current credit must be at most the source price. Induction on a completing history proves the upper bound. The tables have 6,000, 8,637 and 1,125 entries respectively. In Three.lean the Match relation pairs the two chronological traces at each site, starting with index zero for visit one.

An independent [Python calculation](direct.py) follows whole excursions and maximises over exterior choices. It also replays these attaining lists of exterior entry corners, read from left to right.

    A   332220003331110121
    B   333211000033311000121
    C   3222222000000210

These examples attain the three maxima separately. The Lean proof uses only the upper bounds.

## Application and scope

In a proposed (2,2)-translating tail take complete lifetime histories sufficiently far along the translation to start fresh. A and B can represent two residue classes of one block and C the opposite residue of the next block. One side contact uses a translate of B. Translation shifts the time by a period and preserves the entire visit sequence, so the same B history supplies both contacts. At each shared vertex the two possible arrival directions are complementary for the two clockwise squares. Exchanging the two residue labels preserves the obstruction.

The theorem checks the local history model. The application assumes this geometric identification, freshness and complete histories. No closure at the other end of the strip is needed. The result leaves highway existence and logarithmic confinement open.

## Reproduction

Run from this directory with Lean 4.34.1 and Python 3.10 or later. No extra Lean library or Python package is required.

~~~sh
shasum -a 256 -c SHA256SUMS
sh verify.sh
~~~

The script works in a temporary directory, runs the independent calculation, regenerates and compares the tables, and checks all five Lean modules. The axiom list for Three.impossible contains propext, Classical.choice and Quot.sound. [check.log](check.log) records a clean run. Antigravity assisted with review of the translation assumptions.
