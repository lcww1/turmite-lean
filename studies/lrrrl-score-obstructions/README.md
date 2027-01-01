# Two score obstructions for clockwise LRRRL squares

This standalone Lean 4.34.1 project proves two local contradictions. The first needs five squares and seven shared corners. The second needs only three squares and three shared corners. Both permit exterior re-entry anywhere. Neither assumes a period or a strip width.

## The local model

Number the corners clockwise from zero, with edge i going from i to i+1 modulo four. Visits start at one. Each corner starts fresh with rule LRRRL. An L toggles internal status and an R preserves it. An internal departure forces the next clockwise corner immediately. Start and finish outside.

Core.lean specifies each square by four visit counts and four directed crossing counts. For a corner with n = 5k+1 visits, incoming and outgoing totals x,y, write L = 2k+1. The four quotas for exterior L, interior L, exterior R and interior R are

    a = (L+y−x)/2,   b = L−a,   d = n−L−r,   r = y−a.

Indeed y−x = a−b and y = a+r. All the profiles below have nonnegative integral quotas. A state contains these remaining quotas and the visit rank for each corner, plus a forced corner or the free-entry mode. History ends only when the four ranks have reached their targets and all quotas are exhausted. Ranks in the code are zero based. The interpretation of physical crossings as quotas is the elementary counting argument above. The Lean proofs start from the specified quota model.

Each row of a certificate stores a state, successor references and a natural number p. Zero means no legal completion. A finishing row has p ≥ 1. For each allowed step from x to y with p(y) positive, the checker requires p(x) ≥ p(y) + the step credit. It checks the exact successor state and the effect on all four ranks. Induction in covered proves that p at the start bounds one plus the total credit of every complete history. Links.lean proves that the events used in the score have their true local visit numbers.

## Five squares

| Face | Visits | Crossings | States | Signed maximum | Offset | Adjusted maximum |
|---|---|---|---:|---:|---:|---:|
| A | 11,11,16,11 | 9,6,7,8 | 1,850 | −100 | 200 | 100 |
| B | 16,16,16,16 | 9,8,7,10 | 247,187 | 931 | 970 | 1,901 |
| C | 11,16,16,16 | 9,6,7,8 | 65,965 | 320 | 753 | 1,073 |
| D | 16,16,11,16 | 9,8,7,10 | 49,548 | −136 | 1,064 | 928 |
| E | 16,16,11,16 | 9,6,7,8 | 160,913 | 71 | 1,081 | 1,152 |

At each contact form the ten numbers b₁,b₅,b₆,b₁₀,b₁₁,b₁₅,b₁₆,R₁,R₂,R₃. Here b is the internal arrival bit. R₁,R₂,R₃ count internal arrivals on visits 2–4, 7–9 and 12–14. Each pair of corresponding bits sums to one. Each pair of corresponding R totals sums to three. These ten equations per contact are exactly Match. R order within each triple is free.

| Contact | Seven L coefficients | Three R coefficients |
|---|---|---|
| B1–C3 | 5,197,−23,113,0,0,0 | 43,0,−39 |
| B3–C1 | 0,115,−122,49,−89,0,0 | 30,0,−49 |
| D1–E3 | 0,133,−190,102,−172,0,−38 | 35,0,−13 |
| D3–E1 | 0,133,−177,96,−142,0,0 | 33,0,−17 |
| A2–B0 | 100,320,−100,224,−100,0,0 | 130,0,0 |
| B2–E0 | 37,116,−32,83,−30,0,0 | 17,0,−70 |
| C2–D0 | 3,148,−105,100,−75,0,0 | 61,0,−25 |

Apply each row at both ends. A negative coefficient −a on an interior bit becomes a positive credit a on its exterior complement. Subtract a once for that visit to restore the signed score. An R triple incurs three such adjustments. This allows the certificate to use natural numbers. The offsets total 4,068.

The adjusted demands at the seven contacts are 584, 612, 779, 698, 1,234, 559 and 689. Their total is 5,155. The five adjusted maxima sum to 5,154. Five.supply and Five.demand express this in the original units, giving at most 1,086 against exactly 1,087. Five.impossible concludes the contradiction. Witness.lean verifies an attaining word separately for every square.

## Three squares

The letters F,G,H refer to the second study. The ranks and crossings differ from those above.

| Face | Visits | Crossings | States | Maximum |
|---|---|---|---:|---:|
| F | 11,11,16,11 | 8,7,6,9 | 1,974 | 0 |
| G | 16,16,11,16 | 10,7,8,9 | 49,222 | 5 |
| H | 11,16,16,16 | 8,7,6,9 | 65,603 | 3 |

On F2–G0, G1–H3 and G3–H1 count one point for each exterior arrival at visits six and eleven. On F2–G0 also count each interior arrival at visits two through four. Matching requires two points per contact plus three more in the centre. Five.eightOfNine proves a contradiction even when the first R triple is matched only in total.

Five.allNine uses the individual comparisons. Five.minimal proves that for every index from zero to eight, legal square histories exist satisfying precisely the other eight tests. This is deletion minimality within this set. It says nothing about other sets or global realisability. The witnesses are checked by replaying each event in Lean. Dropping the first R total from the aggregated formulation is also possible, as is dropping any of its six individual L comparisons.

## Verification

Use Python 3.13 and Lean 4.34.1. Run `sh verify.sh` in this directory. It regenerates all certificates and witnesses in a fresh temporary directory, compares the files and builds the project. The optional reuse argument runs the comparison and reuses Lake's existing build. The independent direct.py computes each maximum from actual visit and crossing totals using complete excursions. The kernel checks the tables and concrete witnesses, independently of the Python search. The external strip projection is checked separately.
