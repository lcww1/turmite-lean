# Finite checks for even dilation

[Paper](THEOREM.md) · [Replay instructions](README.md#replay)

Each walk starts at $(0,0)$ facing north. A move reads the old index, turns, increments that index cyclically and advances. A return requires both the origin and the initial heading. Time zero is included only in the Lean trace lists. Footprints include the starting cell and the last landing. Occupation records use pre-move positions.

## Repeated laps

The [literal C++ walkers](checks/laps.cpp) each update their own state using their own expanded word. Frozen contours predict positions and counts. The code never moves a walker by assigning it the predicted next position.

| Check | Cases | Base laps | Base moves |
|---|---:|---:|---:|
| Certified starts | 8,760 | 681,600 | 7,709,136 |
| Longer trajectories | 208 | 11,718,176 | 124,820,160 |

Laps and moves count actual executions, summed over multipliers. Each certified start runs for four multipliers. The 208 long runs use 104 base word and background pairs, each executed twice.

[Recorded totals](data/laps.txt) · [Short examples](data/examples.txt) · [Lean return lists](data/returns.txt)

**Certified starts.** For every word $v$ of lengths 1–5 and $k=1,2,3,4$, the base rule is $D_2(v)$ and the expanded rule is $D_{2k}(v)$. The base board is scaled by $k$ for the second walker.

- On the plane each constant index runs for 150 laps. Six seeded starts per pair $(v,k)$ run for 40 laps. Four start at index zero and draw even indices in a nine-by-nine window. An edit can leave an index unchanged, necessarily so for a one-letter $v$. Two of those four also toggle twelve closed contours. The last two start at index one, skip the even edits and toggle twelve contours. Seeds and the order of draws from `std::mt19937` are fixed in the source.
- On each square torus of side 4, 6 or 8, five seeded starts and two constant starts run for 60 laps each. The seeded boards draw one even index per cell before any contour toggles.
- The checks cover the two certificate conditions at base returns, evenness of twice-entered cells, every pose, the index read before each expanded move, whole-board comparisons on the affected region at round boundaries, the corrected crossing invariant and symmetry for uniform starts. The checker tracks first visits **per cell**. A cell first reached at $T_i+q$ with $0<q\le L_i$ must first occur at $kT_i+q$ and satisfy both arrival-time inequalities. These timestamps determine the growing sets.
- On the plane the checker includes all edited and entered cells and their neighbours. Farther away the boards and original certificate are unchanged and crossing counts vanish. Every grid access is bounded. Reaching the boundary of the allocated window or failing to close within the number of directed sides terminates the run with an error.

**Longer trajectories.** Every mixed $v$ of lengths 2–5 is tested with base indices zero and one and multipliers two and three. Each base walk completes the lap containing move 600,000, stopping there if that move is itself a return. The checker compares the expanded positions with the actual base trace, checks each terminal pose and compares all final indices.

**Six controls.** One odd cell must violate C2 for the zero label. At move 8 the shifted `RRLLLLRR` case must fail the uncorrected comparison and pass with the corner correction. At move 16 `LLLLRRRR` must fail modulo eight and pass modulo four on the specified pair. A final control finds a modulo-four discrepancy for `RRRRLL` while checking the corresponding modulo-two equalities. Each control requires its own expected witness or outcome. Unexpected failures stop the replay.

## Odd runs

[All 494 rows](data/sweep.csv) · [Sparse simulation](checks/fullscan.cpp) · [Independent classification and output checks](replay.py)

Enumerate mixed words $u$ of lengths 2 through 8, counting rotations as distinct spellings when the strings differ. Step $u$ for 400,000 moves and $D_2(u)$ for 800,000. The sparse grid has no stopping radius. One implementation checks either possible pairing phase. The replay independently checks distances between cyclic letter changes, including the gap across index zero.

For each positive base return $i$ at $T_i$, ask two questions.

1. Does positive return $2i$ of the expanded word occur at exactly $2T_i$?
2. Is the expanded walker at home at $2T_i$, regardless of the return number?

All 44 even-run controls pass both tests. Among 450 words with at least one odd run, all fail the numbered comparison. The last first failures are `RRLLLLL` and `LLRRRRR`. Base return 357 occurs at 3,496, while expanded return 714 occurs at 7,040 instead of 6,992. Each first mismatch has an observed expanded return.

The weaker question has twelve positive cases, namely `LLLLR`, `LLLLLR`, `LLLLLLR`, `LLLLLLLR`, `LLLRRR`, `LLLRRLRL` and their L/R complements. Each had only five to eight base returns within the horizon.

**Reading the table.** `even` and `weak` encode yes as 1. `n1` and `n2` count positive returns. `first_bad_i`, `base_t` and `double_t` give the first numbered discrepancy and its two actual times. `first_missed_time` is the first base return whose doubled time is absent. Zero in a witness column means no discrepancy. The simulator rejects a missing expanded witness for an odd-run word. The two edge columns record when the earlier 3,000-square-wide grid guard would have ended the corresponding walk, or zero if never. It would have stopped 66 base walks, including all twelve weaker positives. Neither walk is truncated here.

## An even torus

On a square lattice with two even periods, checkerboard colour and the alternating corner label are well defined. Every contour is finite. The certificate proof therefore gives the same lap, position and board relations for every certified start without a finite-change assumption.

The [1995 paper](https://arxiv.org/pdf/math/9501233) observes that its Lemma 1 fails on a torus. Its local condition requires even degree at each vertex in the graph of diagonals drawn between the two uncut corners of each hot tile. Here hot means odd index, since this note numbers the states from zero. A certificate implies the condition. Around a vertex, a label changes between the two adjacent sides of a tile precisely when those sides belong to different arcs and the index is odd. This happens at the ends of the hot diagonals. The total number of changes around the vertex is even.

For the converse, consider `LLRR` on the following four-by-four torus. Rows are listed in increasing $y$ from zero, with $x$ increasing from zero across each row.

```text
1 2 0 0
1 1 1 0
2 2 2 1
1 0 0 2
```

Every degree is even. The frozen home contour of length 20 enters $(3,2)$ twice. The initial index there is 1, contradicting Lemma 2(a) if a certificate existed. At move 18 the live walker lands at $(3,1)$ heading south while the frozen contour leads to $(3,3)$ heading north. The [small Python check](checks/examples.py) verifies these facts and the short plane examples. The torus result and this example are separate from the plane theorems in Lean.

## Occupation around a corner

The [independent counter](checks/home.cpp) records a step when its starting pose is one of the four poses in Section 7. It records the heading and the four neighbouring indices before writing. The counter keeps a separate latest-return time, for which only the northward home pose qualifies. The coordinate guard fails the run on contact with the edge. The [table](data/home.csv) includes matched and unmatched horizons. No sampler output is inferred from these deterministic traces.

The [measurement convention](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/mirror.c#L94-L155) comes from *slow-ants*. Its vertical display coordinate is negated here to keep north positive.
