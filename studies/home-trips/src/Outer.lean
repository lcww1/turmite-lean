import Offset
import Second
import Third
import ShiftTwo
import ShiftThree
import EndTest
/-! All six initial bands hold at every natural time. The remaining
sufficient tests have identical thresholds everywhere, with no exceptions. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical

theorem settledA {d : ℕ} (hd : d < 3) (t : ℕ) : PaidBand 0 1 3 d t grant := by
  interval_cases d
  · exact inner_all t
  · exact Second.always t
  · exact Third.always t

theorem settledB {d : ℕ} (hd : d < 3) (t : ℕ) : PaidBand 1 2 3 d t (fun _ => 0) := by
  interval_cases d
  · exact Offset.always t
  · exact ShiftTwo.always t
  · exact ShiftThree.always t

def Outer (p q : ℕ) : Prop :=
  ∀ d ≥ 3, ∀ t, Risk p q d t (fun _ => 0) → PaidBand p q 3 d t (fun _ => 0)

theorem full_exact (h : Outer 0 1) : ∀ d t, Allow 2 d t := by
  apply sparse_exact
  intro d t a
  by_cases k : d < 3
  · exact settledA k t
  have e : grant d = 0 := by unfold grant;split <;> omega
  unfold PaidBand;rw [e]
  refine h d (by omega) t ?_
  unfold Risk at a
  rw [e] at a
  exact a

theorem full_shift (h : Outer 1 2) : ∀ d t, Enough d t := by
  apply sparse_shift
  intro d t a
  by_cases k : d < 3
  · exact settledB k t
  exact h d (by omega) t a

theorem global (h : Outer 0 1 ∨ Outer 1 2) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  rcases h with a|b
  · exact ⟨((check_exact 0).mp (full_exact a 0)).1,
      growth_by_allowance 2 fun d t _ => full_exact a d t⟩
  · exact ⟨((check_shift 0).mp (full_shift b 0)).1,
      growth_by_heights fun d t _ => full_shift b d t⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home
