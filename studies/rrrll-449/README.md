# Blank RRRLL through a trillion moves

Liam Welsh · 1 January 2027 · [Lean theorems](Result.lean) · [Axiom report](verification.txt) · [Replay](#replay)

For any starting site and heading, with every site at phase zero of **RRRLL**, the right-hand room stays within **449** of its initial label in each coordinate through move **1,000,000,000,000**, inclusive. The ant's site stays within **450** of its starting site in each coordinate. These are upper bounds. The argument makes no claim that either bound is attained.

The [room theorem](Result.lean#L38-L41) bounds the maximum displacement over the whole prefix. The [head theorem](Result.lean#L48-L58) bounds the ant's position at every time in that prefix. Reaching a room displacement of 450 would require at least **1,021,674,565,488 moves**.

The coordinate convention is the one in Josh Miller's [model](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Model.lean). The label of a room is its northwest corner. Subtract the initial room label when measuring room displacement.

## Where the proof comes from

**Josh Miller** supplied the right-room model, the method of pricing crossings and the Lean machinery for checking local tables in [Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd). His [comparison](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/SHORT-PROOF.md#5-against-liam-welshs-face-parity) explains the relation to Liam Welsh's face-parity proof. We use his Lean model and adapt his `SepRows`, `SepFollow`, `Board.paid_le` and `Main.RRRLL_theta` under the included MIT licence. [LICENSE](LICENSE) and [NOTICE](NOTICE) retain his terms.

The count of sites with an odd number of left turns comes from Welsh's [equality argument](https://github.com/lcww1/turmite-lean/tree/d0911a69a5e3dad2768f0755febd9e313f041b9c/studies/face-parity/equality). The changes here are straight coordinate cuts, counting reads with both incident rooms beyond the cut, a special allowance at entry, a new table at 31/13, and integer iteration. Codex developed the Lean extension and the search with independent mathematical review from Claude Code and agy.

This improves our earlier room bound of 461. The previous calculation relied on an external search on shortened walks. Here Lean checks a new certificate on the original walk, from Miller’s definition of a step through to the integer bound. The [weaker bound of 461](Result.lean#L43-L46) follows as a corollary. The starting phase matters throughout. The result applies to blank `RRRLL` and makes no claim about `LRRRL`.

## Count reads at a straight cut

Fix a time T, a coordinate f, and write d for the absolute change in f of the right room at time T. Use the initial room as coordinate origin. For j ≥ 1 let S consist of the active-colour rooms with |f| ≥ j+1. A read occurs at a corner shared by two diagonally opposite rooms of the active colour. An R stays in the current room and an L switches to the opposite one.

Let Mⱼ count the reads before T for which **both** incident rooms have |f| ≥ j. This tests the opposite room even on an R. Each site touching S has both incident rooms at distance at least j in this coordinate. Its entire visit count therefore contributes to Mⱼ. The room at home is outside S.

Let P be the sum of Miller's prices for reads charged to S. For RRRLL a left turn costs u = 31/13 and a right turn costs zero. After v reads at one site there have been 2⌊v/5⌋ + [v mod 5 = 4] left turns. Thus its price is at most 62v/65. An **odd number of left turns** leaves an additional saving of 93/65. To see this, v must be 4 modulo 5 and the next read costs u.

Each coordinate line separating the initial and final room labels has an odd total number of switches across it. Different lines use disjoint sites. At least d−j of the lines supply distinct sites with an odd number of left turns touching S whenever d>j. [Boundary.lean](Boundary.lean) and [Account.lean](Account.lean) give

    65 P + 93 (d − j) ≤ 62 Mⱼ.

## What remains at a record

[SharpRows.lean](SharpRows.lean) defines a finite test. A row records an integer budget, local facts in the ant's coordinate frame and references to successors. The available observations are an unmarked site, a marked site whose next turn is L, an unmarked site whose next turn must be R, and rooms inside or outside S. At a nonhome occupied room the number of marked corners is odd. The test uses this parity to force a fourth corner when three are known, then tries every possible read. No horizon for the walk enters the test.

[SharpFollow.lean](SharpFollow.lean) proves that a sound table with the required entry rows and a minimum starting budget of 56 implies

    Mⱼ₊₁ ≤ P + 35/13   immediately after any left turn.

In units of one thirteenth, put D = 13(Mⱼ₊₁ − P) on the prefix so far. Outside S the invariant is D ≤ 0. Inside, with row budget c, the usual invariant is D+c ≤ 91. An entry pays 31, so a row of budget 122 is affordable. The straight cut supplies four outside rooms in either entry orientation. In one orientation the *next* read necessarily has its opposite room outside. There we may use budget 135, retaining D ≤ 0 and D+c ≤ 104. If this next read is R it contributes zero to Mⱼ₊₁ and consumes 13 of the budget. If L it exits. Either way the exceptional allowance vanishes. Stopping with it outstanding is safe because D ≤ 0. Every completed excursion returns to the outside invariant. For an unrestricted stopping point this gives seven moves of slack.

At a new room record the ant has just taken an L, so it either lies outside S or is at a fresh row. The kernel checks that **every** row starts with c ≥ 56. Inside, either D ≤ 0 or D ≤ 91 − 56 = 35. This yields a single allowance of 35/13. The final induction uses the same fact for any L. An R leaves the room unchanged, so the preceding time already covers it.

[Compact.lean](Compact.lean) supplies 33,628 rows, 644,683 recorded facts and 160,689 successor references. [WriteRows.lean](WriteRows.lean) elaborates strings into ordinary Lean lists. The proof uses only the properties of the table that Lean verifies, including the entry checks and minimum budget. [Check.lean](Check.lean) proves all the blocks valid with `decide +kernel`. [Result.lean](Result.lean) checks the actual entry rows, connects the tests to arbitrary walks and states the bounds. The search program is outside the trusted base. No C++ execution, simulation, external count, precomputed inequality or model review is an assumption.

## Finish with integers

[Layer.lean](Layer.lean) combines the two estimates to get

    65 Mⱼ₊₁ + 93 d ≤ 62 Mⱼ + 93 j + 175   after L.

Define a₀ = 0 and aᵢ₊₁ = max(0, ⌈(65 aᵢ + 93(i+1) − 175)/62⌉). With natural-number subtraction, adding 61 before subtracting 175 and dividing by 62 implements that ceiling. At a time immediately after L, if d ≥ j+i then Mⱼ ≥ aᵢ. For d ≥ 450 after L take j = 1 and i = 449. The kernel computes

    T ≥ M₁ ≥ a₄₄₉ = 1,021,674,565,488.

This excludes displacement 450 at every time up to a trillion. A site is a corner of its current room. Its coordinate offset from the label is 0 or 1 at either endpoint, so the extra displacement is at most one. This explains the distinct bounds for the room and the head.

## Replay

The study uses Lean 4.37.0 with [Homing Ants at `676973e`](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd). It runs separately from the repository’s root Lake project. With Git, Bash and Elan installed, run the following from the repository root.

```sh
cd studies/rrrll-449
bash replay.sh
```

The script checks out the pinned dependency under `deps/`, builds `Main`, compiles all nine study modules in a fresh directory and prints the [axioms used](verification.txt). Set `JOSH` to an existing clean checkout of the pinned commit to reuse a build. Allow several GiB for the toolchain, mathlib and build files. The table check alone took about 14 minutes on the reference machine.

The [optional Python audit](audit.py) checks the same data by rotating facts forward into each successor frame. Run `python3 audit.py` in this directory and compare with [audit.txt](audit.txt). The Lean proof does not call Python.

Miller’s [MIT licence](LICENSE) and [notice](NOTICE) accompany the adapted material. The [repository reuse terms](../../REUSE.md) cover Welsh’s contributions.
