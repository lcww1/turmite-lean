# Seven units at a contact requiring eight

**LRRRL · Lean 4.34.1 · Local theorem**

Number the corners of a fresh square clockwise from 0. Edge i goes from i to i+1 modulo four. An internal arrival comes along the preceding edge. L toggles the internal status and R preserves it. Internal departures force an immediate visit to the next corner. An exit allows a subsequent exterior entry anywhere. All four corners must use the same complete history, starting and finishing outside.

| Square | Visits | Directed crossings | Checked states |
|---|---|---|---:|
| B | 11,11,16,11 | 7,8,7,8 | 3,957 |
| C | 16,16,11,16 | 9,8,9,8 | 34,305 |
| D | 11,16,16,16 | 7,8,7,8 | 140,770 |

Write bⱼ for the internal arrival bit at visit j. At the central contact use

    Z = b₂ + b₃ + b₄ + b₅ + 2(1 − b₆) + 2(1 − b₁₁).

For a square, let X count exterior arrivals at corners 1 and 3 on visits six and eleven. These four exterior bits sum to 4 − s in the internal-bit convention.

**Seven.bounds** proves Z(B2) ≤ 1, Z(C0) + 2X(C) ≤ 8 and X(D) ≤ 3. Complementary side contacts C1/D3 and C3/D1 need X(C)+X(D)=4, so X(C) ≥ 1 and Z(C0) ≤ 6. Thus **Seven.sevenOfEight** bounds the combined score at B2/C0 by seven. Complementary arrivals at that contact require eight.

**Seven.impossible** assumes only the actual internal bits at visits 2, 3, 4, 5, 6 and 11 on the central contact and visits 6 and 11 on both sides. Positions in Lean start at zero. The proof derives the visit ranks from counter updates.

**Seven.minimal** proves inclusion-minimality for these ten individual comparisons. Delete any one. There are then three complete histories satisfying all nine retained comparisons and failing exactly the deleted one. Minimal.lean checks each witness against the very same History relation used for impossibility. It orders the comparisons by central contact, C1/D3 and C3/D1, with increasing visits within each group. This leaves open the possibility of a smaller obstruction using other comparisons. These are local histories with unrestricted exterior re-entry.

## How the proof is checked

At a corner with n visits, internal arrivals I and departures O, the L count is l = 2⌊n/5⌋+1. The exterior L count is (l+O−I)/2. Subtract this from l for the internal L quota and from O for the internal R quota. All other visits are exterior R. Core.lean uses these integer quotas and the forced corner or free entry. The profiles give integral nonnegative quotas. The reduction from the physical strip to these data is separate.

The generator proposes a set of continuation scores at each state. Each bit represents one score. Lean checks successor coverage, including the counters, and proves by induction that all complete histories are covered. The three root sets are 0–1, 0–8 and 0–3 respectively. A separate recursion from entry to exit confirms these sets. Run `sh verify.sh` with Python 3.13 and Lean 4.34.1. It regenerates the tables and witnesses, compares the sources byte for byte and runs Lake. The score proof uses propext, Classical.choice and Quot.sound. The deletion proof uses propext and Quot.sound.

## Changing the crossing counts

An optional calculation tests the same visit counts with only upper bounds on exterior R visits. Run `python3 budgets.py > budgets.log` followed by `python3 joint.py`. The caps for B, C and D are (1,1,5,1), (4,4,0,4) and (1,5,5,5). The three individual inequalities can each fail without the exact crossings.

Enumerating feasible crossing vectors leaves 6, 20 and 96 choices individually. The three contacts require the incident arrival counts and departure counts to sum separately to 16 at each contact. Four triples remain. Three have combined upper bound below the demand of 16 for Z(B2)+Z(C0)+2X(C)+2X(D). The fourth is the reversed alternating case addressed by the companion six-of-seven proof. The crossing-vector enumeration is computational.
