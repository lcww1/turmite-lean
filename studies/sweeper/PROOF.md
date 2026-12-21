# Proof of memory transfer and the cycle formulas

## 1. Conventions and prior work

We use Tim McNamara's [five-stage sweeper construction](https://github.com/timClicks/turmite-autoresearch/tree/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-10-rlrlll-macro-transition/lean), [subsequent joins](https://github.com/timClicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/scripts/RecordJoins.lean) and [memory argument](https://github.com/timClicks/turmite-autoresearch/blob/7ee107391a15b6ab7bdd7b28ebbfd3288c4457c0/experiments/active/2026-12-record-speed/PROOF.md). The prepared model has x east, y down, head initially at (0,6) heading west. The physical blank walk has x east, y north, head initially at (0,0) heading north. Headings run clockwise from north, numbered 0 to 3. Read, turn, increment modulo six and move once. Clocks count completed moves.

At prepared time t compare the physical walk at D+t, D = 12,676,236,633. Transform a prepared event (x,y,h,c) to (1549−x, 956−y, −h mod 4, c). Equivalently, after mirroring the physical walk into the Lean model, its position is the prepared position minus (1549,956) and headings agree. Mirroring exchanges the two turn words.

Write S₀ = 0. The length of cycle n, with phase q = n mod 3, is 24n plus 958, 1,082 or 922 according to q. Sₙ is the sum of all previous lengths. In the current cycle take coordinates X = x+3n and z = y−29+n. The bulk has 2n+2 rows starting at z = 0.

## 2. Why the correspondence is permanent

**Two finite inputs.** In [Transfer](lean/Transfer.lean), Entry is a statement about the actual blank walk at E = 12,676,478,447. The head must be at (1870,1057) heading east. The appropriate translated half-plane, physical x ≥ 1823, has to agree completely with the generated window, with zeros on its required exterior. The literal replay checks all 11,667 nonzero entries, all remaining cells by exclusion from the support and the total departure count. There is no constraint on the discarded wake. In [Early](lean/Early.lean), Prefix asks only for equality of the transformed **events** at prepared times 0 ≤ t < I = 241,814. The [physical trace](data/whole.csv.gz) verifies those events independently. D+I = E.

**Infinite suffix.** S₁₀₇ = I. The prepared window at that instant has origin (−321,−121), phase 2 and index 107. The blank window in the mirrored frame has origin (−1870,−1077). At each later cycle i relative to 107, the prepared read columns lie between −321−3i−2 and −321−3i+47. Thus the full future uses only x ≤ −274. Each common step preserves equality there, even if the two wakes disagree elsewhere. This is [Coupling](lean/Coupling.lean) and [Transfer.future](lean/Transfer.lean). The prefix then gives a matching event at every nonnegative prepared clock.

**Which cells count.** Index a live cell at cut t by its first subsequent read time t+d, d ≥ 0. The read is nonzero and there must be a previous visit before t. No two such offsets represent the same cell. Conversely a live cell has exactly one such offset. The age b is positive and t−b is the last prior visit. Its gap is b+d. [Live](lean/Live.lean), [Boundary](lean/Boundary.lean) and [Measures](lean/Measures.lean) prove these facts and compare distances, counts and maxima. The age of a departure made at t is first counted at cut t+1.

For a nonzero prepared read with no earlier visit, the initial seed supplied the colour. The corresponding blank cell necessarily has an earlier physical departure. At all other nonzero reads the most recent visit in the common events determines the writer in both walks. Therefore the only discrepancy comes from the *first* nonzero reads of planted cells. Each is an extra blank live record up to and including its read.

**Last exception.** [Tape](lean/Tape.lean) is a bounded replay of the prepared walk. Its binary tree stores zero for unseen cells and colour plus one after a visit, including a visit that erased the colour. [TapeProof](lean/TapeProof.lean) proves key injectivity on the checked rectangle, update semantics and the last-exception invariant. The [kernel computation](lean/Compute.lean) to S₁₇ = 20,114 returns a successful range check and last index plus one equal to 1,864. From cycle 17 on, x ≤ −51+47 = −4, beyond the leftmost planted column −3. This proves [seedEnd](lean/Seed.lean) without an assumption about the blank walk. The final mismatch is at t = 1,863. The theorem sharp gives the equivalence between permanent live-set agreement and t ≥ 1,864 under Entry and Prefix. The real extra record increases the count by one there. Direct comparison to that cut gives the earlier radius onset. The full equalities afterwards follow from sameMeasures.

For an independent, later route requiring only Entry, [Ages](lean/Ages.lean) proves that initial ages can no longer affect any read 63,610 moves after E. The [578 crossing links](data/entrance-links.csv) show equal ages already at E. The finite Boundary hypothesis and allLinks give the intermediate implication. The earlier theorem uses Prefix and does not assume this age comparison.

## 3. From elementary reads to an unbounded walk

[Words](lean/Words.lean), [Stage](lean/Stage.lean) and [CycleWord](lean/CycleWord.lean) strengthen the original transitions by preserving the ordered list of departures. [Letters](lean/Letters.lean) compares each of the 15 finite words, including colours, to the original interpreter by kernel reduction. [Schedule](lean/Schedule.lean) and [Indexing](lean/Indexing.lean) identify each entry with a read on the prepared infinite plane. With a = 387 in phase zero and 383 otherwise, the list has these blocks.

| Block | Start of block or tile | Vertical offset |
|---|---:|---:|
| Opening | 0 | 0 |
| Downward tile j, increasing from 0 to n−1 | a + 20j | 2j |
| Lower turn | a + 20n | 2n |
| Upward tile j, decreasing from n−1 to 0 | a + 20n + 216 + 4(n−1−j) | 2j |
| Closing | a + 24n + 216 | 0 |

A preliminary independent bound in [Rows](lean/Rows.lean), [Bounds](lean/Bounds.lean) and [Order](lean/Order.lean) proves square-root growth for each measure. Every interior row has a live site at every cut from cycle 2. Before the unique upward read of column 2, its previous write is still needed. Afterwards column −1 has a write needed by the next sweep. This proof uses no extremum tables.

## 4. Longest gap at every cut

Write a and b for successive departures from the same site with a nonzero read at b. The active cuts are a+1 through b. In [Ends](lean/Ends.lean) the horizontal coordinate X is between −2 and 18. Repeated visits are therefore at most six cycles apart. For any gap strictly longer than 48n+1,836 crossing a cut of cycle n, the later departure is in an opening or closing block. All earlier departures at the same site are then also in those blocks. The proof uses the narrow horizontal range of the travelling tiles and the depth constraints.

[Trace](lean/Trace.lean) extracts precisely these blocks over cycles n−6 through n+6. [TimeMap](lean/TimeMap.lean), [Scan](lean/Scan.lean) and [Ledger](lean/Ledger.lean) maintain the last visit at each site. Each retained interval describes a genuine consecutive pair. Every longer gap crossing the cut is included. The two clocks are affine in n at fixed phase. Kernel computation reduces the three candidate lists to **15, 25 and 18** intervals. [Exact](lean/Exact.lean) proves a maximum is reached and all active candidates are bounded in each of the eight cases. Equality at the cutoff is covered by a retained witness. [The formulas](README.md) give the eight intervals.

## 5. Live count and radius

At a cut after planted colours have cleared, a cell is live exactly when its next departure exists and reads nonzero. Moving the cut backwards across one event therefore replaces membership at just that cell by the predicate that its read is nonzero. [SetWalk](lean/SetWalk.lean) proves this identity and gives the bijection to the offset-based definition. [Chain](lean/Chain.lean) composes blocks of such updates, retaining all attained pairs of count and radius.

Keep the first and last nine tile indices with the respective ends. The repeated central part has rows with live columns 1,2 before the downward pass, −2,−1,1,2 between the passes and −2,−1 afterwards. A downward tile uses three local rows, including the overlap with its neighbour. An upward tile uses two. At the downward front the shared row starts with columns −1,0,1,2. [Edges](lean/Edges.lean), [Stripes](lean/Stripes.lean), [Strips](lean/Strips.lean) and [Seams](lean/Seams.lean) prove the partition, its sizes, disjointness, and equality at each join, including the translated end of the cycle.

For a head at local depth 2k+z, Manhattan distance is a maximum of four signed coordinate differences. [Halo](lean/Halo.lean) uses attained signed maxima in the fixed exterior to bound the variable local cells. At the two ends, the opposite end alone supplies a maximum. This leaves a count of the form 4n+4k+ℓ and radius max(2k+a, 2(n−k)+b). At the top k=0, at the bottom k=n and on a middle tile k is its index. [Replay](lean/Replay.lean) checks every local state backwards from the proposed end of its block. For each phase it verifies the opening, downward tile, lower turn, upward tile and closing, including all intermediate cuts. The five lists per phase are generated from examples by Python. Their correctness and generality are proved by Lean.

[Traversals](lean/Traversals.lean) joins these blocks for arbitrary n. Why is the proposed live set the true one? Fix a physical column. As later cycles shift west by three, the column eventually lies beyond every future visit and beyond the proposed finite set. Both descriptions are empty there. The backward update now propagates agreement to the desired cut. [Infinity](lean/Infinity.lean) carries this out for each column. [SharpCycle](lean/SharpCycle.lean) proves the table describes exactly the attainable count and radius pairs. The arithmetic checker establishes all four bounds and exhibits cuts attaining them, including both parities for the smallest radius.

The earlier [interval program](code/envelope.py) and [slot program](code/shape.py) are retained for independent replay. Their original conditional lemmas in Piecewise and Results remain available. The final theorems use separately derived certificates and take neither CapReduction nor SlotReduction as a hypothesis.

## 6. What the entrance alone implies

[LastCarry](lean/LastCarry.lean) proves the exact count 578 and radius 256 at the entrance by checking the phase-2 opening set at n=107. The entrance suffices for all downstream live-site and distance comparisons, even if the past departure times differ.

One interval from the phase-2 gap scan has endpoints −97 and 10,435 relative to S₁₀₇, with the upper endpoint excluded. Its writer is 98 moves before the entrance. Its read is 10,434 moves after the entrance. At the next cut, cycle 109 offset 3,395, the longest active gap is exactly 7,228. Any surviving earlier writer would force a gap greater than 10,435. Consequently offset 10,434 is the last read of a live entrance record on both walks. The physical clock of that read is **12,676,488,881**. From clock **12,676,488,882**, matching future events suffice for exact gap comparisons. This improves the sufficient 63,610-move bound. The earlier onset of full agreement under the additional prefix check is unchanged.

## 7. Asymptotic interpretation

The cycle clock is 12n² + O(n), uniformly over cuts in cycle n. The exact extrema give lower and upper limits of L/√t equal to 2/√3 and 4/√3. For R/√t they are 1/√12 and 2/√12. Both slopes 48 and 72 of the gap recur at arbitrarily late cycles, giving 8√3 and 12√3. This last limiting argument is ordinary mathematics outside the Lean proof.
