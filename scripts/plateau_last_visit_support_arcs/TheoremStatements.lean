import TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit
import TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs

-- The signatures of the four public plateau last-visit-support-arcs theorems, full implicit parameters included. The four theorems are about a pair of odd returns u < v with equal blank return data. Three of the four concern the top-right footprint cell c of the pair; in these three a lap k is called a last visit when k < u, the lap k visits c and no lap strictly between k and u visits c, and nothing else is assumed of k. (A) There is a last visit k for which the history label at the return u of the south side of the north neighbour of c is natParity (k + 1). (B) Every last visit k exchanges c. (C) For every last visit k, the history label at the return u of every side of c is natParity (k + 1). The fourth has no cell c among its hypotheses. (D) If FirstSinglePass u v rho and v = u + rho + 3, then at no cell of the lattice do both entry sides of the cell carry the label difference 1. (A is the lemma proposed at lines 124 to 137 of docs/m2_p3_north_edge_history_forcing_audit.md; B and C state, in the form the commission of this milestone fixes, two deductions made on paper in item (5) of section 3 of that audit; D and an argument for D are stated in section 2 of the commission.)
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_north_history_eq_natParity_last_pass
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_last_pass_exchanged
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.topRight_cell_side_history_eq_natParity_last_pass
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauLastVisitSupportArcs.not_both_entry_sides_support_of_gap_three
