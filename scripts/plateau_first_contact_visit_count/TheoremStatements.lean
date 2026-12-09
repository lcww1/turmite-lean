import TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount
import TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap

-- The signatures of the eight public plateau first-contact-visit-count theorems (the visit-count law of a first-contact cell, two short-gap consequences of it, and the sharing equivalence at v = u + rho + 3 with its complementary statement and the exclusive alternatives; the count law and the equivalence are paper deductions in section 6 of docs/m2_larger_gap_first_contact_shared_curve_audit.md), full implicit parameters included.
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_pos
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_visits_mod_four
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_four_le_later_visits_of_not_exchanged
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_exchanged_of_gap_three
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.firstContact_later_counts_of_gap_four_of_not_exchanged
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_shares_iff_onGamma_succ
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_not_shares_iff_onGamma_succ_succ
set_option pp.proofs true in
#check @TurmiteLean.Highways.PlateauFirstContactVisitCount.topRight_cell_onGamma_succ_xor_succ_succ
