import TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide
import TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve

-- The signatures of the two public plateau south-support-side theorems (the label 1 at the south side of a prescribed top-right footprint cell and the shared-curve corollary at v = u + rho + 2 of section 5 of docs/m2_lower_row_separation_equality_case_report.md), full implicit parameters included.
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_south_support_side
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauSouthSupportSide.topRight_cell_shared_base_curve
