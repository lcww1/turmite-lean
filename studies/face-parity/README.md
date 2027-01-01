# Face parity and the frequency of returns to the starting room

[Theorems](theorems.csv) · [Axiom audit](axioms.txt) · [Verification](check.py)

**Follow-up.** [Distance bounds and first arrivals](DECAY.md) develops the argument below using Josh Miller’s Homing Ants. It includes all 21 pairs, an arbitrary-length prefix test and a separate result using Miller’s main tables.

[When the prefix price equals one](equality) extends Josh Miller’s homing argument to the equality case. A square-root distance bound excludes highways for 80 literal words in Lean, including 70 previously open blank starts.

[From homing ants to 360 highway exclusions](atlas) checks the positional conclusion directly on the TurmiteLean walker.

## Result

**All thirteen specified blank starts return to their starting room arbitrarily late and admit no nonzero translating tail of positions.** The same proof covers **eight additional length-16 representatives** listed as finite-only in the [28 December Highway Atlas ledger](https://github.com/lcww1/turmite-highway-atlas/blob/d029be34456990b15c45a31f67cc2b89142d9d4d/data/coverage/rules.csv). Each representative and its letterwise mirror is checked, giving 21 pairs. Do not count the two orientations as different Atlas additions.

The proof supplies a quantitative statement. Let H(T) count the times before departures 0 through T−1 when the current room is the starting room. For each of the original thirteen, **T ≤ 15 H(T)** for every natural T. For the eight further words, **T ≤ 16 H(T)**. Thus each prefix has at least ⌈T/15⌉ or ⌈T/16⌉ home ticks respectively. Successive ticks in the same room count separately. There is no bound here on the interval between visits, no claim that the head returns to the origin itself and no claim that the whole tape recurs.

This independently verifies the **conclusions** for Josh Miller’s [catalogue](https://github.com/josh150/josh150.github.io/blob/9e0a2d4d41526c9f5ebaae4449dc0484b0c3156b/ant_catalog.html) entries. Miller’s [face parity argument](https://github.com/josh150/rrrll-finite-starts/blob/281f753996d91165139c4d9750fe4defdf0fe660/PROOF.md) motivated the proof. We did not obtain or check his own derivations for the thirteen, so our argument may overlap. The formalisation uses the TurmiteLean physical walker and recurrence library. It imports no separately asserted result for those rules. No claim of historical priority, human review or Atlas publication is made.

## Precisely which walk?

A single ant starts facing north at the origin of the square plane. Every phase is zero. Read the old phase, turn according to the literal word, increment modulo its full length, then step. East and north are positive. For an L-first word the room is the unit face on the left of the incoming edge. For a reflected R-first word it is the face on the right, as in the gallery. The starting face consists of the four cells with x in {−1,0} on the left or {0,1} on the right, and y in {−1,0}. Reflection negates x, swaps east and west, and preserves each phase. No cyclic rotation is used.

The table gives an integer r for which T ≤ r H(T) holds in **both** orientations. A smaller r gives a stronger estimate. These are sufficient constants for this accounting argument.

| Group | Atlas word | Mirror | r |
|---|---|---|---:|
| Gallery | `LLLLLLLLLRLR` | `RRRRRRRRRLRL` | 12 |
| Gallery | `LLLLLLLLLLRLR` | `RRRRRRRRRRLRL` | 7 |
| Gallery | `LLLLLLLLLRLRL` | `RRRRRRRRRLRLR` | 12 |
| Gallery | `LLLLLLLLLLLRLR` | `RRRRRRRRRRRLRL` | 5 |
| Gallery | `LLLLLLLLLLRLRL` | `RRRRRRRRRRLRLR` | 7 |
| Gallery | `LLLLLLLLLRLRLL` | `RRRRRRRRRLRLRR` | 12 |
| Gallery | `LLLLLLLLLLLLRLR` | `RRRRRRRRRRRRLRL` | 4 |
| Gallery | `LLLLLLLLLLLRLRL` | `RRRRRRRRRRRLRLR` | 5 |
| Gallery | `LLLLLLLLLLLRRRR` | `RRRRRRRRRRRLLLL` | 15 |
| Gallery | `LLLLLLLLLLRLRLL` | `RRRRRRRRRRLRLRR` | 7 |
| Gallery | `LLLLLLLLLLRRLRR` | `RRRRRRRRRRLLRLL` | 15 |
| Gallery | `LLLLLLLLLRLRLLL` | `RRRRRRRRRLRLRRR` | 12 |
| Gallery | `LLLLLLLLLRRLLRR` | `RRRRRRRRRLLRRLL` | 15 |
| Additional | `LLLLLLLLLLLLLRLR` | `RRRRRRRRRRRRRLRL` | 4 |
| Additional | `LLLLLLLLLLLLRLLR` | `RRRRRRRRRRRRLRRL` | 16 |
| Additional | `LLLLLLLLLLLLRLRL` | `RRRRRRRRRRRRLRLR` | 4 |
| Additional | `LLLLLLLLLLLRLRLL` | `RRRRRRRRRRRLRLRR` | 5 |
| Additional | `LLLLLLLLLLLRRLRR` | `RRRRRRRRRRRLLRLL` | 8 |
| Additional | `LLLLLLLLLLRLRLLL` | `RRRRRRRRRRLRLRRR` | 7 |
| Additional | `LLLLLLLLLLRRLRRL` | `RRRRRRRRRRLLRLLR` | 15 |
| Additional | `LLLLLLLLLRLRLLLL` | `RRRRRRRRRLRLRRRR` | 12 |

## Proof in brief

Work on the L-first side. At each site put a mark when the number of R turns preceding the current phase in its word is odd. All our words have an even number of R turns, so this rule is consistent across the wrap from the last letter to zero. A left turn stays on the face, and a right turn toggles the mark and switches to the diagonally opposite face. The walk uses just one checkerboard class of faces.

For each face in that class, the parity of its number of marked corners plus its occupancy indicator is invariant. It starts odd only at home. Consequently an occupied non-home face always has at least one marked corner.

Define D to be zero at home. Elsewhere count the corners up to and including the first mark, starting at the present site and proceeding in the order of successive left turns. Then 1 ≤ D ≤ 4 away from home. Let h be the current home indicator. The inequality

    1 + D(next) ≤ h + D(now) + c

holds with the following charges.

| Turn | Before reading | c | Reason |
|---|---|---:|---|
| L | Unmarked | 0 | Away from home the distance drops by one. At home the face stays home. |
| L | Marked | 4 | The distance after the step is at most four. |
| R | Unmarked | 4 | The new face can require all four corners. |
| R | Marked | 3 | Crossing erases the mark at the fourth corner of the new face. If away from home a mark must occur in its first three. |

The saving of one on the last line is essential. At each site store a nonnegative balance B indexed by its current phase i, initially zero. For a fixed r check every phase, including wraparound, against

    r c(i) + B(next i) + 1 ≤ r + B(i).

The compiler checks these inequalities by kernel reduction. The finite tables can be constructed by adding r−1−r c(i) at each read and discarding any surplus on wraparound. Every prefix within the word must have nonnegative balance.

**Example.** For L⁹RLR the first nine turns cost zero. The last three cost 4, 4, 3, totalling 11 in 12 reads. At r=12 the first nine leave 99 units. The successive balances are 62, 25 and 0. Each of the ten gallery words of the form L^a R L R L^b has a≥9. The other three have four crossings in two consecutive pairs with total cost 4+3+4+3=14. Their prefixes also pass, as checked individually. The eight extra cases include L¹²RLLR, where the two marked L turns bring the total to 15 in 16 reads.

Add the site inequalities over the physical walk and telescope the distance inequality. Equivalently the accounting invariant on any finite list of distinct sites is

    T + r D(T) + sum of their current balances ≤ r H(T).

The initial distance and all site balances are zero. At a step, include the changed site in the list for the induction hypothesis, then drop it afterwards if necessary. This avoids introducing an infinite board sum. Nonnegativity gives the claimed frequency.

A last home visit would leave H bounded, contradicting this inequality. In an eventual translating position sequence with nonzero drift each of finitely many offsets visits any fixed site at most once in the tail. The four cells of the starting room would therefore all be abandoned. This contradicts recurrence.

## Where the result is checked

| Module | Role |
|---|---|
| [Faces.lean](../../TurmiteLean/Highways/FaceParity/Faces.lean) | Face geometry, invariant, phase plan and one-step distance estimate |
| [Budget.lean](../../TurmiteLean/Highways/FaceParity/Budget.lean) | Finite-site summation, home frequency, arbitrarily late visits and positional exclusion |
| [Mirror.lean](../../TurmiteLean/Highways/FaceParity/Mirror.lean) | Literal letter swap, state conjugacy for all times, exact right-room counts and exclusion |
| [Thirteen.lean](../../TurmiteLean/Highways/FaceParity/Thirteen.lean) and [Eight.lean](../../TurmiteLean/Highways/FaceParity/Eight.lean) | Explicit word definitions, site tables and all individual proofs |
| [Witnesses.lean](../../TurmiteLean/Highways/FaceParity/Witnesses.lean) | Combined statements `Witnesses.allThirteen` and `Witnesses.allEight` in `TurmiteLean.Highways.FaceParity`. Each checks the actual character strings and both conclusions. |

## Verification and limits

From the repository root run `python3 -B studies/face-parity/check.py` with the pinned Lean toolchain. The script checks the CSV against the literal words and rates in Lean, compares the axiom report and replays the combined module with Lean's own kernel. The default `lake build` includes these modules. The argument uses [positional recurrence](../../TurmiteLean/Highways/Recurrence.lean) directly and is independent of the Truchet reconstruction hypotheses.

The blank start fixes both the face parity and each initial balance. A cyclic rotation or a painted seed can change them. For example, rotating L¹⁰RRLRR left by ten letters and reflecting gives LLRLLR¹⁰, a period-18 highway. The original frequency theorem alone gives no logarithmic estimate. The [follow-up](DECAY.md) keeps the reserve at each distance cut.
