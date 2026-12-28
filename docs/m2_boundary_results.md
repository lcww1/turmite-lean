# M2 boundary results for the blank LLRR history

The first publication commit, `474b87a8`, added 129 Lean files and 88 compact verification records to the public tree at `eece74fbc7524adff34e87650ef9fced18cc6cd9`. The files are byte-identical to their counterparts at the local research revision `de3516b838f6e7ba3f59eeea8a168eea36a257b8`. It preserved all files of the public parent. The local research history, working notes and raw process archives are omitted. Commit IDs and references to earlier evidence in the compact records refer to the original research history and may be unavailable on this branch.

For odd blank returns u < v with identical return data, write D = v − u and V for the sum of the level rises on the two rays. The general bound is D ≥ 8V + 8. In the equality case with the sum of the two neighbouring levels equal to one, the selected interface in the direction of Y has weights (3, 0) or (4, 1) towards and away from the large column. These are necessary conditions. This does not establish occurrence of either profile or of such a return pair.

## Checking the two-profile result

Use the pinned Lean 4.34.1 toolchain from the repository root. The focused target imports both supporting lemmas and their dependencies. The root library import list is unchanged.

```sh
lake build TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero
lake env lean --stdin <<'LEAN'
import TurmiteLean.Highways.PlateauBoundary.OneLevelFourZero
#check @TurmiteLean.Highways.PlateauBoundary.eight_equality_one_y_two_profiles
#print axioms TurmiteLean.Highways.PlateauBoundary.eight_equality_one_y_two_profiles
LEAN
```

See [the combined proof](../TurmiteLean/Highways/PlateauBoundary/OneLevelFourZero.lean) and [the ten checks](m2_y_four_zero_evidence/verification.txt).

## The six interior laps and the H-side endpoint tests

The next publication commit adds seven Lean modules and four compact verification records from local research revision `269c3cd04fca85441e02340ee5eec36843e4611f`. All eleven files are byte-identical to the originals. The earlier publication is their public parent.

Under the same equality hypotheses, fix the prescribed origin doubles and a selected interface on Y. Let I be the large column and z its neighbour. Write H = (z,1), H₂ = (z,2) and L = (2z−I,1). The endpoints e and q satisfy q = e+7 < v. In the open interval between them, a visit to L or H₂ must be single on that lap and can occur only at e+2 or e+5.

* With weights (4,1), neither cell is visited on any of the six interior laps.
* With weights (3,0) and a double visit at H on q, the south side of L is unused on [u,v), L has no visits on [u,q), and any interior visit to H₂ must occur at e+5.

The second statement assumes the double visit. Neither statement establishes an example or excludes a profile. The [endpoint applications](../TurmiteLean/Highways/PlateauBoundary/YEndpointApplications.lean) use [two closed-component arguments](../TurmiteLean/Highways/PlateauBoundary/EndpointClosures.lean) that work in either horizontal direction, including at base row zero.

```sh
lake build TurmiteLean.Highways.PlateauBoundary.YEndpointApplications
lake env lean --stdin <<'LEAN'
import TurmiteLean.Highways.PlateauBoundary.EndpointClosures
import TurmiteLean.Highways.PlateauBoundary.YEndpointApplications
#check @TurmiteLean.Highways.PlateauBoundary.short_endpoint_condition
#print axioms TurmiteLean.Highways.PlateauBoundary.short_endpoint_condition
#check @TurmiteLean.Highways.PlateauBoundary.long_endpoint_condition
#print axioms TurmiteLean.Highways.PlateauBoundary.long_endpoint_condition
#check @TurmiteLean.Highways.PlateauBoundary.y_h_exterior_window
#print axioms TurmiteLean.Highways.PlateauBoundary.y_h_exterior_window
#check @TurmiteLean.Highways.PlateauBoundary.y_four_one_h_quiet
#print axioms TurmiteLean.Highways.PlateauBoundary.y_four_one_h_quiet
#check @TurmiteLean.Highways.PlateauBoundary.y_three_zero_h_double
#print axioms TurmiteLean.Highways.PlateauBoundary.y_three_zero_h_double
LEAN
```

The compact records cover [the quiet interval](m2_y_quiet_evidence/verification.txt), [exterior visits](m2_y_exterior_evidence/verification.txt), [the general endpoint tests](m2_endpoint_tests_evidence/verification.txt) and [the five closure and application checks](m2_h_endpoints_evidence/verification.txt).

## The post-q visits and the row-two link

This update follows `533866d6`. It adds four modules and two verification records from local research revision `7638f2c4e90aa815123e2a534e231c55d5e5b79c`. All six files match their original bytes.

Keep the same hypotheses and the (3, 0) profile. Write U = (I,1) and U₂ = (I,2). The [post-q schedule](../TurmiteLean/Highways/PlateauBoundary/YPostQ.lean) gives six laps t₁ < … < t₆ on which U is visited after q and before v. The visits at t₁ and t₄ are doubles. These are also the only two post-q visits to H.

The [row-two link](../TurmiteLean/Highways/PlateauBoundary/YRowTwoLink.lean) joins H₂ to U₂. It can be used only on e, q, t₁ or t₄. This restriction covers both the single and the double at H on q.

Now assume **H₂ is visited at e+2**. The [diagonal count](../TurmiteLean/Highways/PlateauBoundary/YDiagonalCount.lean) forces H to be single at q. The edge of H₂ away from U₂ has weight three or four. The [mask classification](../TurmiteLean/Highways/PlateauBoundary/YRowTwoMask.lean) gives two alternatives over [u,v). A double contributes two visit units.

| H₂ in the return mask | Units at H₂ | Link uses | Weight away from U₂ | Units at H₂ on t₁ and t₄ |
|---|---:|---|---:|---|
| No | 4 | None | 4 | One each |
| Yes | 5 | Exactly t₁ and t₄ | 3 | One single and one double |

The visit at e+2 is a hypothesis. These results do not establish whether either alternative occurs.

The final module imports the other three. Run the focused checks from the repository root.

```sh
lake build TurmiteLean.Highways.PlateauBoundary.YRowTwoMask
lake env lean --stdin <<'LEAN'
import TurmiteLean.Highways.PlateauBoundary.YRowTwoMask
#print TurmiteLean.Highways.PlateauBoundary.YPostQSchedule
#check @TurmiteLean.Highways.PlateauBoundary.y_three_post_q_free
#print axioms TurmiteLean.Highways.PlateauBoundary.y_three_post_q_free
#check @TurmiteLean.Highways.PlateauBoundary.y_three_post_q_units
#print axioms TurmiteLean.Highways.PlateauBoundary.y_three_post_q_units
#check @TurmiteLean.Highways.PlateauBoundary.y_three_post_q_schedule
#print axioms TurmiteLean.Highways.PlateauBoundary.y_three_post_q_schedule
#check @TurmiteLean.Highways.PlateauBoundary.y_row_two_link_confined
#print axioms TurmiteLean.Highways.PlateauBoundary.y_row_two_link_confined
#check @TurmiteLean.Highways.PlateauBoundary.y_row_two_missing_link
#print axioms TurmiteLean.Highways.PlateauBoundary.y_row_two_missing_link
#check @TurmiteLean.Highways.PlateauBoundary.y_single_diagonal_sides
#print axioms TurmiteLean.Highways.PlateauBoundary.y_single_diagonal_sides
#check @TurmiteLean.Highways.PlateauBoundary.y_single_left_bound
#print axioms TurmiteLean.Highways.PlateauBoundary.y_single_left_bound
#check @TurmiteLean.Highways.PlateauBoundary.y_a_row_two_reduction
#print axioms TurmiteLean.Highways.PlateauBoundary.y_a_row_two_reduction
#check @TurmiteLean.Highways.PlateauBoundary.y_a_diagonal_count
#print axioms TurmiteLean.Highways.PlateauBoundary.y_a_diagonal_count
#check @TurmiteLean.Highways.PlateauBoundary.y_a_four_or_five
#print axioms TurmiteLean.Highways.PlateauBoundary.y_a_four_or_five
#check @TurmiteLean.Highways.PlateauBoundary.y_a_mask_iff
#print axioms TurmiteLean.Highways.PlateauBoundary.y_a_mask_iff
#check @TurmiteLean.Highways.PlateauBoundary.y_a_mask_schedule
#print axioms TurmiteLean.Highways.PlateauBoundary.y_a_mask_schedule
LEAN
```

The two records cover [the post-q schedule](m2_y_post_q_evidence/verification.txt) and [the nine row-two results](m2_y_row_two_evidence/verification.txt).
