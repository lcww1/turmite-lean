# Blank RRRLL through a trillion moves

Liam Welsh · 1 January 2027 · Research note

For the word RRRLL with every site at phase zero, any initial site and any heading, the **right-hand room stays within 274** of its initial label in each coordinate throughout the first trillion moves. The ant’s site stays within **275** of its starting site in each coordinate. The argument actually covers all times strictly below **1,035,481,611,433**. These are upper bounds. No claim of sharpness is made.

[Final.lean](Final.lean) gives `RoomBound.room274`, `RoomBound.head275` and the longer prefix theorem `RoomBound.longer`. Displacements are measured in the Chebyshev metric. The room label is its northwest corner, as in the [Homing Ants model](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Model.lean). The room theorem bounds the supremum over the entire prefix, including time zero and the specified final time.

## What changed since 449

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-room model, the local odd-corner invariant, the pricing argument, and the method of certifying local configurations. This work uses his Lean development and adapts his Board, SepRows and SepFollow proofs under the MIT licence. See [LICENSE](LICENSE) and [NOTICE](NOTICE). The signed line count develops Liam Welsh’s [face-parity argument](https://github.com/lcww1/turmite-lean/tree/d0911a69a5e3dad2768f0755febd9e313f041b9c/studies/face-parity/equality).

The [449 proof](https://github.com/lcww1/turmite-lean/tree/554c7b5c5cd3c1e492f89d76c4a31ff161e89496/studies/rrrll-449) paid the same price for every left turn touching a cut. This proof recovers 25 units on **each entry** across the cut, in units where a read costs 13. In addition, the proof starts at height zero, uses the exact difference between two consecutive switch counts, and exploits the state of a newly reached room. Codex developed the search and formal proof. agy suggested separating boundary and interior prices.

## A signed cut

Measure height from the initial room in any of the four signed coordinate directions. Stop at the first time T a target height d is reached. An R stays in the current room. An L crosses a corner to the diagonally opposite room of the same colour, changing height by exactly one.

For j ≥ 0 take Sⱼ to be the rooms of the active colour with height strictly greater than j. Use three counts before T.

- Cⱼ counts L steps with at least one endpoint in Sⱼ.
- Eⱼ counts entries into Sⱼ from outside.
- Uⱼ counts reads with both incident active rooms in Sⱼ, including the opposite room test on R.

For j < d the walk starts outside and ends inside. Entries exceed exits by one. Every internal L touches the next cut, and conversely. Thus [Balance.lean](Balance.lean) gives

    Cⱼ + 1 = Cⱼ₊₁ + 2 Eⱼ.

After v reads of a site, the number of L turns is 2⌊v/5⌋ plus one if v is 4 modulo 5. At a site with an odd number of L turns there are four reads left over after complete periods, with just one more L. Therefore twice the read count exceeds five times the L count by at least three at every such site. Each intervening coordinate line has an odd number of crossings. Counting one distinct odd site per line gives [ClockCut.lean](ClockCut.lean)

    5 Cⱼ₊₁ + 3(d − j − 1) ≤ 2 Uⱼ,
    5 C₀ + 3d ≤ 2T.

## Why the entry saving holds

At every prefix form D = 13Uⱼ + 25Eⱼ − 31Cⱼ. Outside Sⱼ maintain D ≤ 0. Inside, maintain D + c ≤ 91 for the current integer budget c.

- An entry changes D by −6. [EntryCut.lean](EntryCut.lean) uses the straight boundary to certify which neighbouring rooms lie outside. The four entry rows allow c ≤ 97, one for each orientation and type of L.
- An internal L changes D by −18. The successor budget may rise by at most 18.
- An exit changes D by −31. Every possible exit has c + 18 ≥ 78, so the outside inequality follows.
- An R increases D by 13 only when both incident rooms are inside. The new checker deducts 13 from c unless it can certify that the opposite room lies outside. The [transport lemma](Lift.lean) allows the old, more conservative rows to be used unchanged.

The [new checker](Discount.lean) works with the original [row format](SharpRows.lean). [Motion.lean](Motion.lean) proves the local transition rules for actual walks. The original 33,628 rows and 105,206 additional rows give 138,834 rows in all. [Extra.lean](Extra.lean) indexes the new data from Roster0.lean through Roster10.lean. [Combine.lean](Combine.lean) assembles eight sets of kernel proofs. [Assembly.lean](Assembly.lean) proves that the combined lookup has the needed properties. Successor indices in the extension start at 1,000,000.

At first arrival, no earlier L can have crossed any corner of the new room. Only the entry corner is marked. If j ≤ d−2 then every diagonal neighbour of the final room is in Sⱼ. The kernel tests every row with c < 90 for a fact incompatible with this situation. [Fresh.lean](Fresh.lean) proves the first-visit property and interprets this test. Thus the final c is at least 90, giving D ≤ 1. [Track.lean](Track.lean) proves

    13 Uⱼ + 25 Eⱼ ≤ 31 Cⱼ + 1.

## Three extra reads at the frontier

At the first crossing to height 275 the shared site has already been read exactly three times. No previous L was possible anywhere on this line. Every earlier visit to the crossing site came from the same room at height 274, since the opposite room was still unvisited. The heading at that corner is determined by the room. Consequently every prior visit is paired with a read at the other corner along the same edge, consistently one step earlier or consistently one step later. The paired times are distinct. The earlier-step case cannot run before time zero because the room is at height 274.

That other corner has exactly three reads as well. It has no L, so all three reads count as extra time beyond the price and line-parity estimates. [Edge.lean](Edge.lean) proves the pairing by an injection of read times. [EdgeClock.lean](EdgeClock.lean) adds six to the left sides of the clock inequalities above whenever the corresponding cut includes the site. This applies at cut zero and to Cⱼ₊₁ for j ≤ 273.

## Exact integer iteration

Use d = 275 and write i = d−j−1. For i ≥ 1, substitution gives

    74 Eⱼ ≥ 3 Cⱼ₊₁ + 39 i + 138.

For the last cut i = 0 we use only the fact that there is at least one entry to start the induction. Set

    a₀ = 0
    a₁ = 1
    aᵢ₊₁ = aᵢ + 2 ⌈(3 aᵢ + 39 i + 138) / 74⌉ − 1   for i ≥ 1.

[Threshold.lean](Threshold.lean) proves Cⱼ ≥ a[d−j] for the first arrival at 275 and evaluates a₂₇₅ = 414,192,644,407 in the kernel. The unrounded multiplier is 40/37, compared with 65/62 in the earlier proof.

| Recurrence index | Minimum switch count | Implied move count |
| ---: | ---: | ---: |
| 274 | 383,128,195,806 | 957,820,489,929 |
| 275 | 414,192,644,407 | 1,035,481,611,433 |

The last step of the recurrence takes the lower bound past 10¹². In particular, (5 × 414,192,644,407 + 3 × 275 + 6) / 2 = 1,035,481,611,433. The row at index 274 is included for numerical comparison.

## Verification

From the repository root, run the following commands. The Python audit checks the supplied rows and recurrence independently. The shell script replays the Lean proof, including its dependencies.

```bash
cd studies/rrrll-274
python3 audit.py
bash replay.sh
```

This study has its own toolchain and dependencies. The repository’s default Lean CI builds the main library. The [verification report](verification.txt) records the separate study build.

To reuse existing dependencies, first set `JOSH` to a clean, built clone of Homing Ants at commit `676973e9749ace20fe60731800acd8915ff425cd`. The proof uses Lean 4.37.0 and Mathlib as pinned there. Allow time and memory for the large tables. The replay builds the data in 11 separate modules to limit peak memory, checks each block with `decide +kernel` and prints the axiom dependencies. The search program, model reviews, and Python code are outside the trusted base.

## Reproducing the search

The optional [search program](search.cpp) starts from the 33,628 original rows, tests the two entry orientations for both kinds of L, and reduces the entry budget from 44 to 19 before adding the encoding offset of 78. For each budget it adds rows recursively, removes redundant facts and links to previously certified configurations. Pruning the resulting pool to rows needed by the four openings produces the supplied extension. The next trial, with budget 18, crossed the exploratory pool limit of 380,000 rows. This is a resource limit of this search. It gives no lower bound on what another proof can achieve.

On Linux, run `python3 reproduce.py` with GCC and libstdc++ available. The search reproduced the extension byte for byte with GCC 16.2.1. The order of ties in the C++ sort can differ across standard libraries. Neither the search nor this comparison is required for verification.

## Checks on this package

The development build reused the compiled 449 foundation. Lean checked every new module, including all eight batches of transition tests and the combined theorem. The axiom report is in [verification.txt](verification.txt). The three public bounds depend only on `propext`, `Classical.choice` and `Quot.sound`. The new table validity theorem itself uses only `propext`. The numerical comparison and independent row counts are in [audit.txt](audit.txt). The split-source build used both Linux and macOS with the same Lean version. The replay script provides the complete build in dependency order on one machine.
