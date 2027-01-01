# Six skips on a clockwise LRRRL square

Liam Welsh · 1 January 2027 · [Hand proof](#proof) · [Lean verification](#verification-and-scope)

**At least six skips are necessary, and the bound is sharp.** Take a clockwise unit square of the LRRRL ant. Suppose each corner starts fresh and receives a number of visits congruent to 1 modulo 5. Once the four corners have at least 19 visits in total, at least six visits must use neither of the two square edges incident to the visited corner.

In particular, at 16 visits per corner the total number of square-edge traversals is at most **44**. The pattern with edge totals 12, 11, 10, 13 would require 46. A construction below attains 44 with different edge totals.

The argument is local. It needs neither a highway assumption nor a specified displacement. The bound applies to the ant. Attainment here means that the order works when excursions off the square are unrestricted.

## Setting

Use [Josh Miller’s right-hand face convention](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md#faces). All visits counted are complete, including arrival and departure. Start before the first visit and finish after the last exit. An ant turning a quarter turn at every step alternates departure axes. On a square lattice, the fixed parity of all visits to a site therefore fixes its departure axis. The four square edges are directed cyclically. Label the corners 0, 1, 2, 3 in traversal order.

On a clockwise square, a left turn uses exactly one internal edge. Call it a **switch** (S). It either starts an internal run or stops one. A right turn **preserves** whether the ant is on an internal edge (P). It is a pass if both edges are internal or a **skip** if neither is. On a counterclockwise square interchange left and right. A run is a maximal sequence of consecutive internal steps, including its start and stop visits.

| Arrival | Turn type | Departure | Visit |
|---|---|---|---|
| Outside | S | Inside | Start |
| Inside | S | Outside | Stop |
| Inside | P | Inside | Pass |
| Outside | P | Outside | Skip |

A skip is a real visit. It advances the corner's turn sequence.

## The paired-switch theorem

At corner *i* suppose the complete word consists of one initial S followed by *kᵢ* groups, each a possibly empty string of P's followed by SS. The lengths of the strings may vary, even at one corner. Write *K* for the sum of the four *kᵢ*. For **K ≥ 3**, the number of passes is at most **3K − 6**.

For clockwise LRRRL with *nᵢ* = 5 kᵢ + 1, the word consists of one initial S followed by *kᵢ* copies of PPPSS. There are 3K preserving visits and 4 + 2K switches. The switches make *r* = K + 2 runs. With *E* the total number of internal steps,

**skips ≥ 6 and E = runs + passes ≤ 4K − 4.**

### Proof

Between runs, call a corner odd if it has an odd number of switches left. The number of odd corners is even. The next visit at an odd corner must be a switch, either the initial one or the second of a pair. At a corner with a positive even number left, using its next switch exposes another switch immediately.

Consequently **a run has at most three passes**. A run starting at an odd corner encounters another odd corner before it can return. A run starting at an even corner must stop by its first return. A three-pass run is a full circuit and leaves every corner's parity unchanged. No pass in any run can be at an endpoint of that run.

Count how far each run falls short of three passes. The first two runs and the last three are distinct since *r* ≥ 5.

| Run | Maximum passes | Shortfall at least | Reason |
|---|---:|---:|---|
| First | 0 | 3 | Every first visit is S. |
| Second | 2 | 1 | Two corners are still odd. |
| Third from last | 2 | 1 | Only four switches remain afterwards. |
| Penultimate | 0 | 3 | The last run has distinct endpoints. |
| Last | 0 | 3 | No later switch remains. |

For the last three lines, every pass needs at least two later switches at its corner. Those switches must occur in later runs. So the last run has no passes and uses two distinct corners. The penultimate run cannot leave two switches to be consumed at one corner in the last run. The third from last can pass at most two corners.

The five shortfalls sum to at least 11. Suppose the total were exactly 11. Then the second run must pass the two corners used in the first run, since the two untouched corners are odd. Its endpoints spend their initial switches. **All corners are now even.** Every intervening run must be a full circuit, preserving this parity.

But the third from last must have two passes. All four remaining switches are needed at those two passed corners. Each endpoint therefore uses its last switch in this run and must have been odd just before it started. This is a contradiction, including when there are no intervening runs.

The total shortfall is at least 12. Thus there are at most 3r − 12 = **3K − 6** passes. ∎

## Sharpness

Digits denote corners. A group of several digits is one uninterrupted run. A single digit is a skip. The last digit of a run is its stop, so a run of five digits is four internal steps.

For *K* = 3 use the following schedule. Its visit counts are (6, 6, 6, 1).

    01  0  0  0  012  0123  1  2  2  12  12

For every *K* ≥ 4 use this construction.

1. Begin with **01 3012**. Skip at 0 twice, at 1 once and at 2 once. The visit counts modulo five are now (4, 3, 2, 1), with free re-entry.
2. Make *K* − 4 full circuits, starting successively at 0, 1, 2, 3, 0, … . The first is **01230**. The start and return use its two consecutive switches. The other three corners pass. The phase tuple rotates by one corner on every circuit.
3. Rotate all labels in **1 3 1230 1230 23 23** forward by *K* − 4 places modulo four. These two skips and four runs leave phases (1, 1, 1, 1) and no pending arrival.

This uses exactly six skips. Every four additional circuits add five visits to each corner. In particular the bound is attained for **every equal total 5k + 1 at each corner, k ≥ 1**, as well as for some distribution at each K ≥ 3. It does not assert attainment for every unequal distribution.

At *K* = 2 the schedule **23 1230 2 2 3 3 23 23** has only four skips. The threshold matters.

For example, with **16 visits per corner**, use these runs and skips.

```
01 3012 0 0 1 2
01230 12301 23012 30123
01230 12301 23012 30123
1 3 1230 1230 23 23
```

There are 14 runs, 30 passes and six skips. The four edge counts in clockwise order from corner 0 are (10, 11, 12, 11).

## Verification and scope

The model permits re-entry at any corner after an external departure. Every complete history on a fresh clockwise square gives a schedule in this model. Thus the upper bound applies to a physical walk. The example establishes sharpness for the local model. It makes no claim that the blank ant follows this schedule.

* [Model.lean](Model.lean) defines a visit. The state records four phases, the next corner if an arrival is forced, and the skip count. For the threshold test the visit count stops increasing at 19. The actual length in the theorem is unrestricted.
* [Six.lean](Six.lean) proves `SixSkips.six_skips` for every finished schedule with at least 19 visits. The [certificate](Certificate.lean) has 2,686 entries. Lean checks that the initial entry is present, that every successor below six skips remains in the tree, and that none of the entries at the threshold is finished. The kernel evaluates these checks. A successful lookup compares the full entry, so the [generator](generate.py) and its sorting need no trust.
* [Edges.lean](Edges.lean) proves `edge_bound` for $K \ge 3$, `sixteen` for the 64-visit case and `sharp` by replaying the displayed schedule. Each departure along the square adds one edge. At the finish the accounting identity is $E + \text{skips} = 4K + 2$. The 64-visit upper bound even permits unequal visit counts congruent to one modulo five.
* [check.py](check.py) independently verifies closure using the 570 states in the union of layers 19 through 23. It also replays the constructions from K = 2 through 100, including the visit totals at each corner. The geometric reduction, the broader paired-switch theorem and the general sharpness construction are hand arguments.

To regenerate the certificate for comparison, check the example schedules, build all four modules in a fresh directory, print the theorem axioms and replay the modules with Lean’s kernel, use Python 3 and the repository’s Lean 4.34.1 toolchain. From the repository root run

```sh
sh studies/lrrrl-six-skips/verify.sh
```

This study complements the [four-corner test](../lrrrl-four-corners/README.md) and the [six-site proof](../lrrrl-six-sites/README.md). It uses no Truchet reconstruction hypotheses. The existence of a highway and a logarithmic upper bound for LRRRL both remain open.

Codex, Claude Code and Antigravity (agy) assisted with the investigation and review.
