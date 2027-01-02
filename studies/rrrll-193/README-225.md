# Blank RRRLL through a trillion moves

Liam Welsh · 1 January 2027 · Lean 4.37.0

The right-hand room stays within **225** of its initial label in each coordinate. The ant stays within **226** of its starting site in each coordinate. The proof applies to every initial site and heading, with phase zero everywhere, and to the **entire prefix** through 10¹² moves. The same room bound holds for every time strictly below **1,003,843,074,447**.

[Result225.lean](Result225.lean) states `RoomBound.room225`, `RoomBound.head226` and `RoomBound.longer225`. The maximum over time includes both endpoints. Both distances are Chebyshev distances. The room label is its northwest corner in the [Homing Ants model](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Model.lean). These are certified upper bounds. The actual maximum may be much smaller.

## Credit and prior work

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-hand rooms, the odd-corner invariant, the price argument and the method of checking local configurations. This work relies on his Lean development, including adaptations of Board, SepRows and SepFollow. [LICENSE](LICENSE) and [NOTICE](NOTICE) reproduce his project’s notices. The signed line argument builds on Liam Welsh’s [face-parity proof](https://github.com/lcww1/turmite-lean/tree/d0911a69a5e3dad2758f0755febd9e313f041b9c/studies/face-parity/equality).

This package includes the Lean sources of the [274 proof](https://github.com/lcww1/turmite-lean/tree/943f86b80b3d367fa89326d4d51fa1d0e15b770b/studies/rrrll-274). Codex extended the search and formalization. Claude Code and agy independently reviewed the recurrence and explored stronger prices. Claude Code identified the predecessor obstruction used below. The Lean proofs and certificate checks are the evidence for the stated bounds.

## What saves 49 rooms

Fix a signed coordinate. Stop at the first time T the room label reaches height d relative to the starting room. Use d = 233 for the intermediate proof and d = 226 for the final proof. For any nonnegative j below d, let Sⱼ be the rooms of the active colour strictly above j. Count moves before T.

- Cⱼ counts left turns touching Sⱼ.
- Eⱼ counts entries into Sⱼ from outside.
- Uⱼ counts reads for which both incident rooms of the active colour belong to Sⱼ. The opposite room counts for this test even on a right turn.

A left turn moves diagonally to the opposite room, changing the signed height by one. Right turns stay in the room. There is one more entry than exit. Internal left turns are exactly the left turns touching Sⱼ₊₁. Thus [Balance.lean](Balance.lean) gives

    Cⱼ + 1 = Cⱼ₊₁ + 2Eⱼ.

### First improvement to 232

The [274 proof](https://github.com/lcww1/turmite-lean/tree/943f86b80b3d367fa89326d4d51fa1d0e15b770b/studies/rrrll-274) used 13Uⱼ + 25Eⱼ ≤ 31Cⱼ + 1. For j ≤ d − 2 the first extension gives

    13Uⱼ + 31Eⱼ + 5 ≤ 31Cⱼ.

In particular, each entry now cancels its entire 31-unit charge. To see why, track D = 13Uⱼ + 31Eⱼ − 31Cⱼ at each prefix. Outside Sⱼ maintain D ≤ 0. Inside maintain D + c ≤ 91 for a row budget c.

* On entry, D is unchanged. Each of four entry cases now has a row with c ≤ 91, down from 97. The cases distinguish the two boundary orientations and the two left turns of the word.
* On an internal left turn D drops by 18. The successor budget can increase by at most 18.
* On exit D drops by 31. An exit requires c ≥ 60, which restores D ≤ 0 outside.
* A right turn costs 13 when both rooms are inside. The checker permits a free right turn only with evidence that the opposite room is outside.

[NewTrack.lean](NewTrack.lean) proves this accounting for any verified table. [NewAssembly.lean](NewAssembly.lean) preserves the 33,628 original and 105,206 previous extension rows. [Growth.lean](Growth.lean) adds 239,447 rows using the same local checker. [Collect.lean](Collect.lean) assembles 32 groups of kernel proofs. At this stage the table contains 378,281 rows. The search is a way of finding the data, with no assumption that it explored every possibility.

### The last room

A site is marked between its first and second left turns in each period. At first arrival only the entry corner of the new room is marked. There is more information along the record line. The site z where the ant turns left to set the record was read three times earlier, all right turns. All four reads are from the same penultimate room with the same heading. If the preceding site along that heading lay on the record line, the four distinct predecessor times would give it at least four reads before the record. A fourth read there would already have set a record. Therefore the neighbouring site along the line is the clockwise successor of z. It has exactly three reads.

This fixes the orientation. In the new room’s frame, the sites (0,2) and (0,3) lie on the same line as the entry corner (0,1). Neither has made a left turn. [NewEdge.lean](NewEdge.lean) proves both extra unmarked facts. Together with the fresh room and its four neighbours being inside the cut, they rule out every row with c < 96 at the final step. Hence D ≤ 91 − 96 = −5. Using just the previous fresh-room test with this new table gives a reserve of 86 and a bound of 233. The extra geometry saves the last unit.

### Second improvement to 225

The first extension tells the entry rows which rooms lie outside. In a search for another unit of saving, a path appeared to overspend by one because it could take an exit deep in the half-plane. The solver had forgotten that the proposed destination was inside. [FullWall.lean](FullWall.lean) establishes both directions of the boundary test. For an interior slot it also checks the colour of the room. This lets the proof discard spurious exits.

The four new entry rows start with c ≤ 90. In [InsideTrack.lean](InsideTrack.lean) an entry now increases D by one, with D = 13Uⱼ + 32Eⱼ − 31Cⱼ. The same invariant D + c ≤ 91 holds inside. The final reserve is at least 95, so

    13Uⱼ + 32Eⱼ + 4 ≤ 31Cⱼ.

[Inside.lean](Inside.lean) adds 127,520 rows, bringing the total to **505,801**. [Gather.lean](Gather.lean) assembles 16 further groups of kernel proofs. [InsideAssembly.lean](InsideAssembly.lean) lifts the earlier checks to the final table.

### The clock and the recurrence

Every complete period at a site uses five reads and two left turns. An odd left-turn count leaves four reads and one left turn, contributing three units to twice the reads minus five times the left turns. There is at least one odd site on each intervening line. The clockwise neighbour above contributes six more units from its three reads and no left turn. [InsideClock.lean](InsideClock.lean) gives, with i = d − j − 1,

    5Cⱼ₊₁ + 3i + 6 ≤ 2Uⱼ,
    5C₀ + 3d + 6 ≤ 2T.

Combining the inequalities gives 60Eⱼ ≥ 3Cⱼ₊₁ + 39i + 148 for i ≥ 1. Starting with N₀ = 0 and N₁ = 1, [InsideThreshold.lean](InsideThreshold.lean) proves Cⱼ ≥ N(d − j) using

    N(i+1) = N(i) + 2 ceil((3N(i) + 39i + 148) / 60) − 1    for i ≥ 1.

The kernel evaluates N(226) = 401,537,229,642. Consequently T ≥ 1,003,843,074,447. At height 225 the same numerical recurrence gives only 912,584,612,488 moves, so this calculation alone cannot rule out that height by one trillion. The starting and final sites are corners of their respective rooms. Their offsets from the room labels differ by at most one per coordinate, giving the head bound.

## Verification

The repository’s default build covers the main library. This study uses a separate replay. From this directory run `bash replay.sh` with Git, elan and a working Lean environment. The script checks out Josh’s package at `676973e9749ace20fe60731800acd8915ff425cd` and uses its pinned Lean 4.37.0 and Mathlib. Set `JOSH` to an existing clean checkout at that commit to reuse its build. The script builds in a fresh directory and checks modules sequentially. Allow substantial time and disk space for the large data modules. [Improved.lean](Improved.lean) also exposes the intermediate 232 theorem. The research run reused the already checked 274 dependencies and checked the new parts in parallel.

[The verification report](verification.txt) records the axiom checks. The final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The row elaborator produces ordinary Lean data. The local transitions and integer recurrence use kernel reduction, without a native decision oracle.

Two optional checks are independent of the Lean proof.

* `python3 audit.py` decodes the actual source data, checks the transitions, both sets of four entries and final reserve, and recomputes the recurrence. See [audit.txt](audit.txt).
* `python3 rebuild.py` compiles [extend.cpp](extend.cpp) with a C++17 compiler and compares both sets of newly generated rows to the supplied ones. Set `CXX` to select the compiler. It starts with the two previously published tables.

Use `shasum -a 256 -c SHA256SUMS` from the package directory to check the supplied files.
