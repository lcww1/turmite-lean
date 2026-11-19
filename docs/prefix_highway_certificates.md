# Blank highways determined by the opening of a rule

Starting with one north-facing head at the origin on an all-zero square lattice, every word beginning `LLLRLLLR` follows the same path and reads the same symbols at every step. Its least positive highway period is 52. Each period moves the head two cells west and two south. This covers all 511 such literal words through length 16 and every longer finite extension.

| Opening | Least period | Displacement | First periodic position | First periodic position, heading and read symbol |
|---|---:|---|---:|---:|
| `LLRLLR` | 18 | (−1,−1) | 38 | 55 |
| `LLLRLLLR` | 52 | (−2,−2) | 78 | 79 |

At step 78 the period-52 head is at (1,−1), facing north and reading 7. At step 130 the position has the correct displacement, but the head faces south and reads 4. Steps 79 and 131 agree in both heading (east) and symbol (7). Only symbols 0–7 are ever read. Different suffix lengths can change the colours written behind the head.

## Using a witness

A `PrefixCertificate.Pattern` specifies the literal opening, blank-start time, period and signed displacement. Its `Checked` proposition is decidable. For the period-52 opening, the entire input is the eight turns and the values 79, 52, (−2,−2). The proof of soundness works for any nonzero lattice displacement.

```lean
import TurmiteLean.Highways.LLLRLLLR
open TurmiteLean TurmiteLean.Highways

example (suffix : List Rotor) (k j : Nat) (hj : j < 52) :
    LLLRLLLR.trace suffix (79 + 52*k + j) =
      LLLRLLLR.translate k (LLLRLLLR.trace [] (79+j)) :=
  PrefixCertificate.blank_highway LLLRLLLR.checked suffix k j hj
```

To use another record, construct its pattern and prove `PrefixCertificate.Checked pattern` with `by decide +kernel`. Apply `blank_highway`, `same_trace_from_blank` and `only_opening_read` to that proof. This yields the repeating block, equality for any two suffixes from step zero and the bound on all future reads. The optional finite checks `PrimitiveX` and `StartsAt` establish least period and exact onset when their hypotheses hold. [Shared Lean checker](../TurmiteLean/Highways/PrefixCertificate.lean) · [Period-52 instance](../TurmiteLean/Highways/LLLRLLLR.lean)

## Why the finite check suffices

For each site, the reference walk counts departures starting from zero. The maximum count through the end of the first block bounds the old symbol at each read. In the period-52 instance every incoming count in those 131 steps is below eight, so the literal opening supplies every turn for any suffix.

The candidate block reads 15 distinct sites. For every such site the checker considers the ray formed by shifting it through zero, one, two and all later period displacements. It compares the step-79 counts at sites on these rays with the step-131 counts at the corresponding translated sites. A discrepancy can occur only in the union of two finite supports. Testing membership of a site in a ray uses one nonzero coordinate to recover a possible copy index and checks both coordinates for exact equality. This also works for horizontal, vertical and oblique drift.

At steps 51 and 103 the position already has the correct displacement, and both the heading and read symbol agree. The count fields fail the reset there. Lean checks this earlier return as a negative example.

At the accepted period boundary the checker also verifies the translated position and incoming heading. Every read in the next block is on the rays, and translating the rays once leaves them inside the original region. This is the induction that gives all subsequent copies.

For minimality, any eventual fixed translation of the head at lag `p` preserves its successive horizontal moves. It would make rotation by `p % 52` a symmetry of the 52-move cycle. Lean checks that every nonzero rotation changes at least one move, so 52 divides `p`. In particular a period of 26 with drift (−1,−1), which has the same average speed, is impossible.

## Verification

Both instances use the existing physical word walker with the original lattice orientation and old-symbol turn convention. Importing `TurmiteLean` builds both. The universal period-52 theorem and its least-period and onset theorems depend only on `propext` and `Quot.sound`.

```sh
lake build
lake env leanchecker --verbose TurmiteLean.Highways
```
