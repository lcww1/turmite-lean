# M2 boundary results for the blank LLRR history

This branch adds 129 Lean files and 88 compact verification records to the public tree at `eece74fbc7524adff34e87650ef9fced18cc6cd9`. The files are byte-identical to their counterparts at the local research revision `de3516b838f6e7ba3f59eeea8a168eea36a257b8`. This single publication commit preserves the public parent. The local research history, working notes and raw process archives are omitted. Commit IDs and references to earlier evidence in the compact records refer to the original research history and may be unavailable on this branch.

For odd blank returns u < v with identical return data, write D = v − u and V for the sum of the level rises on the two rays. The general bound is D ≥ 8V + 8. In the equality case with the sum of the two neighbouring levels equal to one, the selected interface in the direction of Y has weights (3, 0) or (4, 1) towards and away from the large column. These are necessary conditions. This does not establish occurrence of either profile or of such a return pair.

## Checking the latest result

Use the pinned Lean 4.34.1 toolchain from the repository root. The focused target imports both new local lemmas and their dependencies. The root library import list is unchanged.

```sh
lake build TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero
lake env lean --stdin <<'LEAN'
import TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero
#check @TurmiteLean.Highways.PlateauBoundary.eight_equality_one_y_two_profiles
#print axioms TurmiteLean.Highways.PlateauBoundary.eight_equality_one_y_two_profiles
LEAN
```

See [the combined proof](../TurmiteLean/Highways/PlateauBoundary/OneLevelFourZero.lean) and [the ten checks](m2_y_four_zero_evidence/verification.txt).
