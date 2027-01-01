# Two contacts on visit six

Two independent copies of the same outer profile touch opposite corners of a middle square. Number corners clockwise from 0 and each directed edge by its departure corner. A fresh LRRRL square starts and ends outside. L toggles internal status and R preserves it. An internal departure forces the next clockwise corner immediately. Any next exterior entry is allowed after an exit.

| Role | Visits | Directed crossings | Checked states |
|---|---|---|---:|
| Outer, used twice | 11,11,11,11 | 6,7,6,7 | 6,000 |
| Middle | 11,6,11,6 | 5,4,5,4 | 1,125 |

Count exterior arrivals at corners 0 and 2 on visit six. Each outer square always has zero. The middle has at most one. Contact between the left outer corner 2 and middle corner 0 forces an exterior arrival at the middle. Contact between middle corner 2 and right outer corner 0 forces another. This contradicts the middle bound.

Sixth.outer, Sixth.middle and Sixth.impossible check actual arrival bits at zero-based position five. No other visit needs to be matched. Lean checks the coverage tables and derives consecutive ranks from the legal transitions. Run `sh verify.sh` with Lean 4.34.1 and Python 3.13. A separate recursion checks the attainable scores. The strip reduction is outside Lean.
