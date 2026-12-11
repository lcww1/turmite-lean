import TurmiteLean.Highways.PlateauNorthEdgeHistory.ColumnHistory
import TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion

-- The signatures of the two public plateau north-edge-history theorems (which prove, for the top-right footprint cell c of a pair of odd returns u < v with equal blank return data, that the symbol of c at the return u is even and that the history labels at the return u of the south side of c and of the south side of its north neighbour are equal, and, at the gap v = u + rho + 3, that the lap u + rho visits a cell of the base curve of the south side of c exactly when the history label at the return u of the south side of the north neighbour of c is 1 (the statements (F1) and (F2) of section 6 of docs/m2_strict_gap_visit_forcing_audit.md)), full implicit parameters included.
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauNorthEdgeHistory.topRight_cell_even_and_south_history_eq_north_history
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauNorthEdgeHistory.topRight_cell_visit_iff_north_history_odd_of_gap_three
