import TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion
import TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing

-- The signatures of the two public plateau all-gap-sharing theorems (at every admissible gap, a first-contact cell shares the base curve of the south side of the top-right footprint cell exactly when the lap u + rho visits a cell of that curve, the criterion of section 4 of docs/m2_larger_gap_first_contact_shared_curve_audit.md, and it does so if that south side lies on the origin curve of the lap u + rho + 1), full implicit parameters included.
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauAllGapSharing.topRight_cell_shares_iff_visit
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauAllGapSharing.topRight_cell_shares_of_onGamma_succ
