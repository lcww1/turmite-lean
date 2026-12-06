import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell

-- The signatures of the two public plateau lower-row-separation theorems (the lower-row separation of Section 3 of docs/m2_top_right_first_contact_shared_base_curve_audit.md), full implicit parameters included.
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLowerRowSeparation.topRight_cell_not_connected_lower_support
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLowerRowSeparation.singlePass_support_side
