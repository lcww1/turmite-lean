# The blank highway for every LLRLLR extension

Let the rule be `LLRLLR` followed by any finite word over `L` and `R`, including the empty suffix. Start on the all-zero square lattice, at the origin, facing north. Every such rule has the same head position, incoming heading and symbol read at every physical time. The head moves one cell west and one cell south per 18 steps on the highway.

| Observable | Exact first step from which translation holds at every step |
|---|---:|
| Physical head position | 38 |
| Position, incoming heading and old symbol together | 55 |

Period 18 is minimal. Any eventual period with a fixed integer displacement even in the x-coordinate must be divisible by 18. Across all times the head reads only symbols 0 through 5. A write after reading 5 can produce 0 for the six-letter word and 6 for a longer word. The stored colours left behind can therefore differ.

## Proof

Use the existing lattice coordinates and parity walker's turn function. Store physical symbols modulo the literal word length. To verify a finite segment, count previous departures at each cell. When the incoming count is below six, it selects the same turn for every suffix. Lean checks these bounds from step 0 through the read at step 72.

At step 55 the head is at `(2,−1)`, heading east and reading 5. At step 73 it is at `(1,−2)`, again heading east and reading 5. During the intervening 18 steps every read is either at the entry cell `(2,−1)` or in the half-plane `y ≤ −2`. On that entire region the departure counts at step 55 equal the step-73 counts one cell southwest. The translated region lies inside the first one. Induction now replicates the 18 steps indefinitely. The equality checks include all unvisited sites through a proof that both counts vanish outside their finite supports.

The x-coordinate drops by one in 18 steps. For any other eventual period `p` with integer displacement `dx`, running for `18p` steps gives `18 dx = −p`. This proves minimality.

## Declarations and verification

Import `TurmiteLean.Highways.LLRLLR` or `TurmiteLean`. In the namespace `TurmiteLean.Highways.LLRLLR`, `blank_highway` quantifies over the suffix, the number of period copies and the phase within the block. `same_trace_from_blank` compares any two suffixes from time zero. `only_first_six_read`, `exact_path_onset`, `exact_trace_onset` and `period_multiple_of_eighteen` give the bounds above. The generic word step agrees with the existing four-colour parity step after projection, proved by `TurmiteLean.Highways.ofParity_step`.

The repository pins Lean 4.34.1. The finite calculations are kernel-reduced. The main universal theorem uses only `propext` and `Quot.sound`. The two exact-onset declarations also use `Classical.choice`.

```sh
lake build
lake env leanchecker --verbose TurmiteLean.Highways
```
