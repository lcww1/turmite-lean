# A general sixth-visit obstruction

The fixed-profile argument extends to arbitrarily many visits. Each clockwise square starts fresh with LRRRL at every corner. L switches internal status and R preserves it. Internal departures force an immediate visit to the next clockwise corner. After an exit the next entry is unrestricted. Histories begin and finish outside.

Number corners clockwise from zero. Let eᵢ count crossings of edge i from corner i to i+1 modulo four. All final visit counts are nᵢ = 5kᵢ + 1 with kᵢ ≥ 1. Write uᵢ for the number of exterior R visits at corner i. Each L contributes one incident crossing, each internal R two, so uᵢ = 4kᵢ + (1 − eᵢ − eᵢ₋₁)/2. An exterior L increments the difference of outgoing and incoming crossings. An interior L decrements it.

| Role | Additional assumptions | Exterior sixth arrivals on corners 0 and 2 |
|---|---|---|
| Outer | every uᵢ ≤ 2, n₀ ≥ 11, e₀ − e₃ ≡ 3 modulo 4 | zero |
| Middle | u₀ ≤ 4, u₂ ≤ 4, u₁ = u₃ = 0 | at most one |

Use independent left and right outer histories. Match the left corner 2 to middle corner 0, and middle corner 2 to right corner 0. Each contact requires one exterior arrival on visit six. The middle cannot supply both. Opposite.impossible uses no other contacts.

## Proof and scope

Lean tracks exact unbounded visit counters in Walk. Each sixth arrival is recorded when its pre-visit counter equals five. The finite certificate preserves counters from 0 to 6 and then cycles from 7 through 11. The next turn, the sixth visit and the terminal threshold are all distinguishable. Its state also keeps the forced corner or free entry, the four exterior R counts, the relevant crossing residue and the score. Exterior costs never decrease. Proof.lean proves that every history satisfying the caps projects to the checked table. The kernel checks 15,279 outer states and 5,123 middle states.

For the fixed outer square the exterior R counts are (2,2,2,2). The middle has (4,0,4,0). Both roles admit arbitrarily long histories individually. Use each digit below as the next exterior entry corner and follow any forced visits until exit. Repeat the parenthesised part any nonnegative number of times.

    Outer    00013012 (2301) 1223113323
    Middle   000000022 (2103) 2122223

Each repetition adds five visits at every corner and four crossings per edge, returning to the same phases. The examples concern individual squares. With full matching, exterior R counts at a shared corner sum to 3k. The two caps there sum to at most six, hence k ≤ 2. This local theorem does not imply arbitrarily wide physical occurrences.

Run `sh verify.sh` with Python 3.13 and Lean 4.34.1. The separate runs.py enumerates complete excursions, checks the examples and verifies the same score restrictions from actual edge increments. The conversion from edge counts to budgets and the strip application are separate from the Lean proof.
