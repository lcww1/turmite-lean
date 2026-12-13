import TurmiteLean.Highways.SingleRight.Pending
import TurmiteLean.Highways.SingleRight.Blank13
import TurmiteLean.Highways.SingleRight.Blank65
import TurmiteLean.Highways.SingleRight.Blank76
import TurmiteLean.Highways.SingleRight.Blank107
import TurmiteLean.Highways.SingleRight.Blank108

/-! Formal reduction of the classification to finite reachability.
The exceptional rows are kept separate so the list of
ordinary lengths still needing measurements can be counted exactly. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open Compression

theorem exceptional_row (r₁ : Ledger.row143.Recorded) (r₂ : Ledger.row283.Recorded)
    (n : Nat) (ex : n = 65 ∨ n = 143 ∨ n = 283) :
    HasPeriod (n-2) (80*n-68) := by
  rcases ex with rfl | rfl | rfl
  · exact ⟨_,_,length65⟩
  · exact ⟨_,_,Ledger.length143 r₁⟩
  · exact ⟨_,_,Ledger.length283 r₂⟩

theorem ordinary_row (n : Nat) (lo : 7 ≤ n) (hi : n < 690)
    (measure : OrdinaryObservations) (need : pending n = true) :
    HasPeriod (n-2) (predicted n) := by
  apply single_row Ledger.checked n lo hi
  intro r mem hn
  exact measure r mem (by rwa [hn])

theorem small_known {n : Nat} (h : n = 13 ∨ n = 76 ∨ n = 107 ∨ n = 108) :
    HasPeriod (n-2) (56*n-52) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_,_,length13⟩
  · exact ⟨_,_,length76⟩
  · exact ⟨_,_,length107⟩
  · exact ⟨_,_,length108⟩

end TurmiteLean.Highways.SingleRight.Blank
