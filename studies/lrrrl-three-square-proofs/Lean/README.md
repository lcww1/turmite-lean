# A three-square obstruction through visit six

**LRRRL · Clockwise squares · Lean 4.34.1**

The three local histories cannot agree at all three contacts, even if the contacts are tested only on visits 1 through 6. The theorem is [Six.sixVisits](Six.lean). It permits arbitrary later arrival bits. The stronger [Six.aggregateImpossible](Six.lean) uses only three sums of credits.

## Profiles and hypotheses

Number each square clockwise. Edge i goes from corner i to i+1 modulo four. A fresh corner reads LRRRL repeatedly. A visit is internal if it arrives along the preceding edge of the square. An L switches between internal and external and an R preserves the status. An internal departure must visit the next corner immediately. After an exit, allow a new exterior entry anywhere. A complete history starts and ends outside and uses all the indicated visits and edge crossings.

| Square | Visits | Directed edge counts | States checked | Distinct root codes |
|---|---|---|---:|---:|
| A | 11,11,11,11 | 7,6,7,6 | 6,000 | 22 |
| B | 11,11,6,11 | 4,5,4,5 | 8,601 | 40 |
| D | 11,6,11,6 | 4,5,4,5 | 1,107 | 3 |

The contacts are A1 with B3, A3 with B1, and A2 with D0. At a contact, the physical visits at the two corners have the same indices and complementary internal arrival bits. The theorem asks only for complementary raw bits on the first six visits. Later bits are unrestricted. Six.numbered derives the consecutive ranks, starting at zero, from a check on all four counters at every transition. Each history uses one simultaneous record of its four corners. No chronological relation between unrelated exterior entries is required.

## Proof

Write bⱼ for the internal bit on visit j and let r = b₂ + b₃ + b₄. At A1 and B3 assign X = 32b₆. At A3 and B1 assign Y = b₁ + 2r + 8b₅ + 16b₆. At A2 and D0 assign Z = r + 2b₅ + (1 − b₆). The exterior credit at visit six shifts the earlier signed score up by one. This makes each term nonnegative. Complementary histories require the two X scores to sum to 32, the Y scores to 31 and the Z scores to 6.

The A certificate records the integer X + Y + 64Z. The B certificate records Y + X. If the sides match, their side codes must sum to 63. Checking every A code against the complementary B code gives **Z(A2) ≤ 3**. D alone satisfies **Z(D0) ≤ 2**. Thus the two Z scores supply at most five units when six are required. In the original signed convention the caps are two and one and the demand is four.

## What Lean checks

[Core.lean](Core.lean) defines the local visit relation and the general certificate theorem. At one corner with n visits, I internal arrivals and O internal departures, the L count here is L = 2⌊n/5⌋ + 1. An exterior L creates an internal departure, and an interior L consumes an internal arrival. Their numbers sum to L and differ by O − I. Therefore the exterior L quota is a = (L + O − I)/2, the interior L quota is L − a and the interior R quota is O − a. All remaining visits are exterior R. The given counts have valid integral quotas. A state stores these four remaining counts and the number of visits used at each corner in four-bit fields. Each field stays between 0 and 11. A final field records the forced corner or free entry.

The generated tables store a set of possible continuation codes at each state as bits of a natural number. The kernel checks that every legal step goes to the stated state and that each possible successor code, shifted by the step credit, is covered at the source. The final state must include score zero. Induction on a history proves coverage. Extra codes could only make the final contradiction harder. The Python generator is outside the trusted proof. The separate exterior-entry recursion in direct.py agrees with all three root sets.

[Six.lean](Six.lean) splits a simultaneous score into the four traces, proves the two bounds, and derives the three required sums from pointwise complementarity. The theorem concerns the explicit local model. The identification of a strip row with these profiles, the reduction from physical motion to the quota description and the graph optimisation are separate arguments. The local obstruction needs no assumption about the translation period.

## Replay

With Python 3.13 and Lean 4.34.1 available, run `sh verify.sh`. It regenerates all tables in a temporary directory, compares them byte for byte, checks against the independent recursion and runs `lake build`. The reported dependencies of the final theorem are propext and Quot.sound. No external Lean packages are needed.
