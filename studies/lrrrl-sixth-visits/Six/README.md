# Six units at a contact requiring seven

This companion to Seven uses the same three contacts and reverses the alternating crossing counts. Each clockwise LRRRL square starts fresh and each history starts and finishes outside. After an exit the next entry can be anywhere. An internal departure forces the next clockwise corner. Number corners from 0, edges by departure corner, and visits from 1. Let bⱼ be the internal arrival bit on visit j.

| Square | Visits | Directed crossings | Checked states |
|---|---|---|---:|
| B | 11,11,16,11 | 8,7,8,7 | 3,968 |
| C | 16,16,11,16 | 8,9,8,9 | 34,345 |
| D | 11,16,16,16 | 8,7,8,7 | 140,894 |

Here Z = b₂ + b₃ + b₄ + 2b₅ + 2b₁₀. Let X be the count of internal arrivals at corners 1 and 3 on visits five and ten. Six.bounds proves Z(B2) ≤ 1, Z(C0)+2X(C) ≤ 7 and X(D) ≤ 3. Matching C1/D3 and C3/D1 requires X(C)+X(D)=4, hence X(C) ≥ 1. Six.sixOfSeven gives a combined central score of at most six. Complementarity at B2/C0 requires seven. Six.impossible uses only these nine individual comparisons.

Run `sh verify.sh` with Python 3.13 and Lean 4.34.1. The independent exterior-entry recursion checks all three score sets. Lean checks the tables, visit ranks and contradiction. The fixed-profile proof uses the same quota construction as Seven. The graph application and any conversion from physical crossings to local quotas are separate from this theorem.
