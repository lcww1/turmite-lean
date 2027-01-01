# Blank RRRLL stays within 204 rooms for a trillion moves

Liam Welsh · 1 January 2027 · Extension of the [225 proof](https://github.com/lcww1/turmite-lean/tree/71923be03094846aa8ede286d48f2a09eaa1891d/studies/rrrll-225)

Start with phase zero at every site and choose any initial site and heading. Measure the largest absolute change of either coordinate from its initial value. At every time from zero through one trillion moves, the right-hand room has displacement at most **204**, and the head has displacement at most **205**. These are upper bounds. The sharp maximum is unknown.

[Result204.lean](Result204.lean) gives the three final theorems. `RoomBound.room204` bounds the maximum over the entire prefix. `RoomBound.head205` uses the fact that the head is a corner of the right-hand room. `RoomBound.longer204` extends the room result to every prefix of length **strictly less than 1,017,124,846,843**.

## Credit and scope

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) provides the right-hand rooms, odd-corner invariant, pricing argument, local certificate method and underlying Lean formalization. His [licence](LICENSE) and [notice](NOTICE) are included. The line argument uses Liam Welsh’s face-parity proof. Codex developed and formalized this extension. Claude Code and agy explored alternative geometric estimates. Lean checks the full argument independently.

The [225 note](README-225.md) explains the published argument. The [205 note](README-205.md) describes how a wider straight-boundary calculation raises the entry price from 32 to 35. This adds 269,647 rows. Both 205 and 204 use the same 775,448 rows. The last unit comes from using information about marked sites that the earlier count discarded.

## Why a second marked site matters

Fix a signed coordinate and stop at the first arrival at room height 205. A site is marked when its left-turn count is odd. On a blank RRRLL tape that means four reads remain after removing whole five-read cycles. The site has made one left turn in those four reads. It contributes three units to twice the reads minus five times the left turns.

For a cut at height j let Sⱼ be the active-colour rooms strictly above the cut. Let Cⱼ be the number of left turns touching Sⱼ, Eⱼ the entries into Sⱼ, and Uⱼ the reads with both incident rooms in Sⱼ. Write i = 205 − j − 1. For i ≥ 1 the [205 argument](README-205.md) gives

    13Uⱼ + 35Eⱼ + 9 ≤ 31Cⱼ
    5Cⱼ₊₁ + 3i + 6 ≤ 2Uⱼ
    Cⱼ + 1 = Cⱼ₊₁ + 2Eⱼ.

The first inequality uses the terminal row budget c ≥ 100. The second counts at least one marked site on each of i intervening lines, plus a site with exactly three reads on the record line.

When i ≥ 2, [PairEdge.lean](PairEdge.lean) proves four more facts in the final room's frame. The next instruction at (0,2) is L because the site has had three reads. The sites (2,3) and (0,5) are unmarked. The room at offset (−2,2) lies in Sⱼ.

[PairTest.lean](PairTest.lean) and [PairReserve.lean](PairReserve.lean) check all rows. With those facts, every possible final row satisfies at least one of two conditions.

* **Budget at least 106.** [PairTrack.lean](PairTrack.lean) increases the constant 9 in the first inequality to 15.
* **Two marked sites on one line.** The sites (−1,2) and either (−1,3) or (−1,5) are marked. These are distinct sites on the same intervening line. [PairClock.lean](PairClock.lean) proves that the number of marked sites exceeds the number of distinct line coordinates in their image. It replaces 3i by 3(i+1) in the second inequality.

Thus the first case adds 12 to the numerator below and the second adds 39. Using the smaller gain gives

    54Eⱼ ≥ 3Cⱼ₊₁ + 39i + 170    for i ≥ 2.

At i = 1 the previous constant 158 already forces four entries when starting the recurrence at N(1) = 1. Using 170 at that single numerical step gives the same rounded value. [PairThreshold.lean](PairThreshold.lean) handles this case separately. The kernel evaluates

    N(0) = 0,  N(1) = 1
    N(i+1) = N(i) + 2 ceil((3N(i) + 39i + 170) / 54) − 1    for i ≥ 1.

| Height | Minimum left turns from the recurrence | Lower bound on moves |
| ---: | ---: | ---: |
| 204 | 366,164,944,480 | 915,412,361,509 |
| 205 | 406,849,938,613 | 1,017,124,846,843 |

The second row excludes height 205 through a trillion moves. The first row explains why this recurrence alone cannot certify 203.

## Verification

[Verification report](verification204.txt) · [Independent audit](audit204.txt) · [Theorem checks](Confirm204.lean)

Run `bash replay.sh` for a fresh sequential Lean build. The script uses Josh’s pinned commit with Lean 4.37.0. Set `JOSH` to reuse a clean checkout of that dependency. Allow substantial time, disk space and memory. The research build reused compiled dependencies from the verified 225 proof, then checked the new tables in 24 groups and compiled the additional modules.

Run `python3 check204.py` for a separate audit of the tables and threshold. Run `python3 rebuild205.py` with a C++17 compiler to regenerate the 269,647 additional rows and compare them byte for byte. Neither script is required by the Lean proof. Use `shasum -a 256 -c SHA256SUMS` to check the supplied files.
