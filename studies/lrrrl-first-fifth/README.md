# A first- and fifth-visit obstruction with no upper visit limit

This extends the [fixed-profile three-contact theorem](../lrrrl-three-square-proofs/Trio/). The [Lean proof](Closing.lean) uses only three contacts. The local results leave highway existence open.

At a clockwise LRRRL square, number the corners 0 to 3. Edge i runs from i to i+1 modulo four. Write b(i,j) for an internal arrival at corner i on its jth visit, with value 1 for internal and 0 for exterior. Every corner starts fresh. L switches between inside and outside, R preserves the status, and an internal departure forces the next clockwise corner immediately. After any exit allow the next entry anywhere. A history begins and ends outside.

All four final counts have the form nᵢ = 5kᵢ + 1 with kᵢ ≥ 1. The kᵢ need not agree. Let eᵢ count crossings of edge i, δᵢ = eᵢ − eᵢ₋₁ modulo four and uᵢ count exterior R visits. Put F = b(1,1) + b(3,1).

| Square | Additional hypotheses | Conclusion | Certificate states |
|---|---|---|---:|
| A | n₂ ≥ 11, δ₂ = 1, u₁ ≤ 1, u₃ ≤ 1, **u₀ + u₂ ≤ 8** | b(2,5) = 0 | 45,881 |
| B | δ₀ = 3, u ≤ (5,1,1,1) componentwise | b(0,5) + F = 1 | 8,164 |
| D | every uᵢ ≤ 2 | F = 1 | 11,691 |

**Theorem.** These three histories cannot be complementary at A2/B0 on visit five and at B1/D3 and B3/D1 on visit one. Their contributions sum to two. The three contacts require three.

For a strip calculation one can recover the budgets directly. Each of the 2kᵢ+1 left turns contributes one incident crossing. Each internal R contributes two and an exterior R contributes zero. Subtract the internal R count from 3kᵢ to obtain

    uᵢ = 4kᵢ + (1 − eᵢ − eᵢ₋₁)/2.

Only L changes the crossing difference. An exterior L contributes +1 and an internal L contributes −1. This explains the running residue used in Lean.

## Why the finite proof covers arbitrary counts

Keep the visit counter exact from 0 through 6. From 7 onward use 7 + ((t − 7) mod 5). The sequence cycles from 11 back to 7. This remembers the next turn, distinguishes the two tested visits, and separates the terminal count 6 from 11, 16, 21 and so on. Track forced corner or free entry, the relevant residue, the accumulated score and the exterior R counters. For A, charge corners 0 and 2 to the same counter. Exterior costs never decrease, so a history meeting the final caps also meets them at every earlier step.

Core.lean defines the exact relation Reach with unbounded counters. Proof.lean proves by induction that a table containing the initial state and closed under every budget-respecting legal visit covers each such history. Each table checks its terminal scores and all successors in Lean. No induction on the size of a table or upper bound on the number of steps is needed. Closing.lean records the two arrival bits separately at each corner, proves that they yield the scores checked in the tables and combines them in FirstFifth.impossible.

The Lean proof starts at the stated local move rule and tracks the exterior costs and modular differences directly. The conversion from strip data, example families, sharpness witnesses and graph calculations are checked separately. The kernel proof uses propext, Classical.choice and Quot.sound.

## Why eight is sharp

With every other A hypothesis unchanged, each split of nine between corners 0 and 2 allows b(2,5) = 1. For example the exterior entry sequence **000130000121222222** yields n = (11,6,11,6), e = (3,4,5,4) and u = (5,1,4,0). Each digit starts one exterior visit. Follow any forced visits before reading the next digit. The last ten lines of examples.log give all ten witnesses. Removing the count threshold or the residue assumption also admits counterexamples. Raising any one of B’s or D’s four caps by one can break its stated equality.

Each individual square has examples at arbitrarily high counts. The following words specify prefix, repeatable middle and suffix. Repeat the middle k−1 times for integer k ≥ 1, with k ≥ 2 for A.

| Square | Prefix | Middle | Suffix | Crossings on edges 0,1, repeated on 2,3 |
|---|---|---|---|---|
| A | 000000001 | 1023 | 122323 | 4k, 4k−1 |
| B | 0001302 | 1230 | 00011323 | 4k−1, 4k |
| D | 000132 | 0123 | 10123322 | 4k−1, 4k−2 |

The middle adds five visits at each corner and four crossings of every edge, returning to the same phases and free entry. It uses no exterior R. With n = 5k+1 the resulting visits are (n+5,n,n,n) for A and B, and (n,n,n,n) for D. These are individual witnesses. Full shared counts impose additional restrictions. For example, matching A with parameter k+1 to B with parameter k gives 8k+3 combined arrivals from the preceding edges at A2/B0, against 5k+6 visits. Those totals agree only at k = 1. The general result does not assert infinitely many new physical strip matches.

## Verification

Run `sh verify.sh` in this folder with Python 3.13 and Lean 4.34.1. It regenerates all tables, checks the independent complete-run enumeration and witnesses, compares the files and runs Lake from scratch. The separate enumerator keeps counters through 9 before folding and records actual crossing differences. Its smaller state counts refer to free-entry states only.
