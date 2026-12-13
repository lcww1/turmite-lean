import TurmiteLean.Highways.SingleRight.Coverage
import TurmiteLean.Highways.SingleRight.BlankInterval
import TurmiteLean.Highways.SingleRight.BlankTail

/-! All lengths beyond the finite ledger, plus a 23-length subinterval.
No dynamical hypotheses occur in the statements for these ranges. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open Compression

theorem proved_ordinary (n : Nat) (hn : 7 ≤ n)
    (ordinary : n ≠ 65 ∧ n ≠ 143 ∧ n ≠ 283)
    (known : 690 ≤ n ∨ pending n = false) :
    HasPeriod (n-2) (56*n-52) := by
  rcases known with h | h
  · exact from690 n h
  · simp [pending,exceptional] at h
    by_cases b : 250 ≤ n ∧ n ≤ 272
    · exact interval n b.1 b.2
    · exact small_known (by omega)

theorem reduced (observed : OrdinaryObservations)
    (r₁ : Ledger.row143.Recorded) (r₂ : Ledger.row283.Recorded)
    (n : Nat) (hn : 7 ≤ n) : HasPeriod (n-2) (predicted n) := by
  by_cases e : n = 65 ∨ n = 143 ∨ n = 283
  · have ex : exceptional n = true := by simp [exceptional]; omega
    rw [predicted,ite_eq_left ex]
    exact exceptional_row r₁ r₂ n e
  by_cases missing : n < 690 ∧ pending n = true
  · exact ordinary_row n hn missing.1 observed missing.2
  have ex : exceptional n = false := by simp [exceptional]; omega
  simp only [predicted,ex,Bool.false_eq_true,↓reduceIte]
  refine proved_ordinary n hn (by omega) ?_
  by_cases h : n < 690
  · right; exact Bool.eq_false_iff.mpr (fun yes => missing ⟨h,yes⟩)
  exact Or.inl (by omega)

end TurmiteLean.Highways.SingleRight.Blank
