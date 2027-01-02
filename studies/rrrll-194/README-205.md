# A 205-room bound for blank RRRLL

Liam Welsh · 1 January 2027 · Extension of the [225 proof](https://github.com/lcww1/turmite-lean/tree/71923be03094846aa8ede286d48f2a09eaa1891d/studies/rrrll-225)

Start with all phases zero, any site and any heading. Throughout the first trillion moves, the right-hand room stays within **205** of its initial label in each coordinate. The head stays within **206** of its starting site in each coordinate. Both statements use Chebyshev distance.

[Best.lean](Best.lean) proves `RoomBound.room205`, `RoomBound.head206` and `RoomBound.longer205`. The room bound holds for the entire prefix at every time strictly below **1,097,829,111,227**. We do not know the sharp maximum.

## What changes

Josh Miller’s [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) supplies the right-room model, odd-corner invariant, pricing argument, local certificate method and underlying Lean development. The package includes his [licence](LICENSE) and [notice](NOTICE). The signed line count builds on Liam Welsh’s face-parity proof. [The earlier note](README-225.md) explains these ingredients and the first-arrival orientation argument. Codex developed the extension. Claude Code and agy also explored geometric ways to improve the estimate.

Fix a coordinate and a sign. Stop at first arrival at height d = 206 above the initial room. For a nonnegative cut height j, let Sⱼ contain the rooms of the active colour strictly above j. Count left turns touching Sⱼ as Cⱼ, entries as Eⱼ and reads with both incident rooms inside as Uⱼ. For j ≤ d − 2 the old and new inequalities are

    225 proof      13Uⱼ + 32Eⱼ + 4 ≤ 31Cⱼ
    205 proof      13Uⱼ + 35Eⱼ + 9 ≤ 31Cⱼ.

The first change comes from retaining more information about which rooms are inside and outside the straight boundary. The search used relative coordinates from −24 to 24 on each axis at entry. It retained only the facts needed for the four entry cases and their successors. The new certificate adds 269,647 rows to the 505,801 published rows. [Advance.lean](Advance.lean) combines the tables. [Together.lean](Together.lean) assembles 24 groups of kernel checks. [FrontAssembly.lean](FrontAssembly.lean) preserves every previous lookup and establishes the four entry conditions.

Here is the accounting in [FrontTrack.lean](FrontTrack.lean). Put D = 13Uⱼ + 35Eⱼ − 31Cⱼ. Outside the cut D ≤ 0. Inside, the current row has budget c and D + c ≤ 91. An entry increases D by four. All four entry budgets are at most 87, so the inside inequality holds. The interior moves and exits use the same local checker as in the published proof.

The second change comes at the first record. In the entry frame, the corner just crossed is (0,1). The earlier argument showed that the sites (0,2) and (0,3) are unmarked. [FrontEdge.lean](FrontEdge.lean) extends this to (0,4) and shows that the room in slot (4,4) belongs to Sⱼ. The two extra facts exclude rows with too little budget. [FrontReserve.lean](FrontReserve.lean) checks the stronger test across the four earlier tables. The new rows pass the same test. Hence c ≥ 100 at the record and D ≤ −9.

## Integer calculation

Write i = d − j − 1. The crossing balance and blank clock give

    Cⱼ + 1 = Cⱼ₊₁ + 2Eⱼ
    5Cⱼ₊₁ + 3i + 6 ≤ 2Uⱼ.

Substitution gives 54Eⱼ ≥ 3Cⱼ₊₁ + 39i + 158 for i ≥ 1. With N(0) = 0 and N(1) = 1, [FrontThreshold.lean](FrontThreshold.lean) proves Cⱼ ≥ N(d − j) using

    N(i+1) = N(i) + 2 ceil((3N(i) + 39i + 158) / 54) − 1    for i ≥ 1.

| Height | Required left turns touching the first cut | Lower bound on moves |
| ---: | ---: | ---: |
| 205 | 395,218,479,657 | 988,046,199,453 |
| 206 | 439,131,644,366 | 1,097,829,111,227 |

The second row rules out height 206 by one trillion moves. The first row explains why the calculation stops at 205.

## Reproduction

Run `bash replay.sh` to rebuild all study modules in order. The dependency is Josh Miller’s package at commit `676973e9749ace20fe60731800acd8915ff425cd` with Lean 4.37.0. Set `JOSH` to reuse a clean checkout at that commit. Allow substantial time, memory and disk space for the data modules. The research build reused the verified 225 dependencies, compiled all new modules and checked the 24 groups in parallel. See [the theorem and axiom report](verification205.txt).

The optional `python3 check205.py` reads all 775,448 rows, audits the transitions and recomputes the threshold. Its [output](audit205.txt) covers 3,704,140 links. Run `python3 rebuild205.py` to reproduce the new rows from the published tables with a C++17 compiler. The earlier scripts `audit.py` and `rebuild.py` pertain to the 225 proof.

Use `shasum -a 256 -c SHA256SUMS` in this directory to verify the files.
