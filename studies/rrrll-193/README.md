# Blank RRRLL stays within 193 rooms through a trillion moves

Liam Welsh · 2 January 2027 · Extension of the [published 194 proof](https://github.com/lcww1/turmite-lean/tree/52b593abbe284b6c778d1ba8d85afcda97529b53/studies/rrrll-194)

Start the RRRLL ant at any site with any heading and all cells at phase zero. Through move 10¹² inclusive, each coordinate of its right-hand room differs from the initial room by at most **193**. Each head coordinate differs from its starting value by at most **194**. Room displacement 194 requires at least **1,057,890,300,679 moves**. The actual maximum remains unknown.

[Result193.lean](Result193.lean) proves the prefix bounds and a general deadline theorem. [Confirm193.lean](Confirm193.lean) checks these instances in Lean.

| Moves | Room | Head |
| ---: | ---: | ---: |
| 10⁶ | 67 | 68 |
| 10⁹ | 130 | 131 |
| 10¹² | 193 | 194 |
| 10¹⁵ | 256 | 257 |
| 10¹⁸ | 320 | 321 |
| 10²¹ | 383 | 384 |
| 10³⁰ | 573 | 574 |

## Credit

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-hand rooms, odd-corner invariant, crossing prices, local certificate method and underlying Lean development. His [licence](LICENSE) and [notice](NOTICE) accompany this study. Liam Welsh’s face-parity argument supplies the signed line count. The [194 note](README-194.md) covers the inherited proof and contributors.

Claude Code examined where the 194 recurrence is tight. agy proposed tracking the phase pair below the record and accounting for horizontal transfers on the two half-lines. Codex developed the local potentials on all blocks, checked their transitions, and formalized the resulting bound. The proof retains the same 775,448 inherited certificate rows.

## The last two lines

Use the notation of the [194 proof](README-194.md). Stop on first reaching a signed room height d ≥ 3. Set D = d − 2. Let V count site reads above cut D and C count left turns among those reads. The new estimate is

    P = 26 V − 62 C ≥ 336.

The earlier recurrence guaranteed 206 at this depth. To exploit the order of reads, orient the picture so the final approach is northward. In [Tiles.lean](Tiles.lean), Z₀ is the last site read. Coordinates are relative to it, with positive y northward. The top two lines split into blocks indexed by integers i.

```
                2i     2i+1
      y =  0    Zᵢ ───→ Yᵢ
                ↑       ↓
      y = −1    Bᵢ ←─── Aᵢ ───→ Bᵢ₊₁
```

Before the last read, every read of Z or Y turns right. The head can arrive at A from below or from Y, and at B from the preceding block or from A. A departure south leaves the two lines. An eastward transfer carries a signed amount across the block boundary. The diagram shows allowed edges within the two lines. [Lane.lean](Lane.lean), [Arcs.lean](Arcs.lean) and [TrackTiles.lean](TrackTiles.lean) justify this description in every orientation.

## Checking a local potential

Each read contributes 26 for R or −36 for L. Reserve 94 for each prior read of Z₀. A block tracks its phases at B and A and one of five modes. The rest mode permits entry at either lower site. The four active modes specify arrival at B from A, Z from B, Y from Z or A from Y.

[Vault.lean](Vault.lean) gives three tables. For each transition the new potential is at most the old one plus the read contribution, minus any reserve, plus the adjustments below.

| Block | Arrival from the west | Departure to the east |
| --- | ---: | ---: |
| i < 0 | −12 | +12 |
| i = 0 | +12 | +12 |
| i > 0 | +12 | −12 |

Adjacent adjustments cancel. The signed amount in transit is included when the head is between the two reads. The tables start at zero and are nonnegative at rest. The kernel checks all six arrival rules. A sentinel marks unreachable states, and the rules prove preservation of reachability. [AdvanceTile.lean](AdvanceTile.lean) and [ReserveTile.lean](ReserveTile.lean) sum the inequalities over the finite set of blocks encountered by the prefix.

Immediately before the record read, the central block is in the Z mode with potential at least 90. Every other block is at rest. Exactly three previous reads of Z₀ contribute to the reserve. The last L costs 36, giving

    P ≥ 90 + 3 × 94 − 36 = 336.

## From 336 to the deadline

[RidgeBound.lean](RidgeBound.lean) preserves N(1) = 1 and N(2) = 6. At depth i ≥ 2 the weighted floor on an interior line is 3N(i) + 71i + 176, which equals 336 at i = 2. The same cut inequality and odd-entry saving as in the 194 proof now give

    k = ceil((3N(i) + 71i + 254) / 104)
    N(i+1) = N(i) + 4k − 3
    deadline(d) = ceil((5N(d) + 3d + 6) / 2).

| Height d | N(d) | Earliest allowed move |
| ---: | ---: | ---: |
| 193 | 379,381,348,625 | 948,453,371,855 |
| 194 | 423,156,120,154 | 1,057,890,300,679 |

## Why another line matters

An exploratory check in [tiles193.py](tiles193.py) allows a free choice of where to re-enter from below after each southward exit. Enter at A₀ eleven times, then A₁ three times, then A₀ and A₋₁. This produces 53 reads and 16 left turns, scoring 386. A score of at least 392 would be required to get 192 rooms by changing only the even base score in this recurrence. This example concerns a relaxation. Reachability of the sequence on a blank board is unknown. The next question is which such entries are compatible with the third line.

## Reproduction

See the [local verification record](verification193.txt). Run `bash replay.sh` for a sequential replay from source against the pinned upstream commit, or set `JOSH` to a previously built checkout of that commit. See the [194 note](README-194.md) for prerequisites. The Python check is optional. Running `python3 tiles193.py` regenerates the potential entries independently, compares them to the Lean source, and checks the arithmetic and relaxed example. The [recorded output](audit193.txt) is included for comparison. The Lean proofs depend only on the checked Lean terms.
