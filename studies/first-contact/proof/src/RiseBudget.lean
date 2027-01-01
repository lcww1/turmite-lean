import RiseRisk
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

open BeforeOpening
/-! Flag a height once, at any earlier or current trip whose first rise
arrives with empty supply or no slack. The flags can cluster arbitrarily. -/
noncomputable def flagged (t : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, n+1 => flagged t (d+1) n + if ∃ i ≤ t, AtRise d i then 1 else 0

theorem cover_rises (t d n : ℕ) (h : d+n < row t) :
    n ≤ bigSteps t d n + flagged t d n := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    have k := ih (d+1) (by omega)
    rw [bigSteps,flagged]
    by_cases v : ∃ i ≤ t, AtRise d i
    · rw [ite_eq_left v];omega
    have u := safe_high (d:=d) (t:=t) (by omega) (fun i l r => v ⟨i,l,r⟩)
    unfold Ratio at u
    rw [ite_eq_left u]; omega

theorem contact_height (v : ℕ) : shell (point v) ≤ row v + 1 := by
  rcases side v with l | r
  · have x : row v = shell (point v) :=
      (congrArg Ant.norm l).trans (geometry (point v)).2.1
    omega
  · have x : row v + 1 = shell (point v) :=
      (congrArg (fun a => a+1) (congrArg Ant.norm r)).trans (geometry (point v)).2.2.1
    omega

/-- On first touching shell a+3+3n at most n distinct cuts in the
preceding 3n comparisons have been flagged. This is the open condition. -/
def SparseRises (a : ℕ) :=
  ∀ n v, Contact (a+3+3*n) v → flagged v a (3*n) ≤ n

theorem rises_contact {a : ℕ} (h : SparseRises a) : AtContact a 3 := by
  intro n v u
  have l := contact_height v
  rw [u.1] at l
  have := cover_rises v a (3*n) (by omega)
  have := h n v u
  omega

theorem sparse_result {a : ℕ} (h : SparseRises a) :
    Renew ∧ ((fun t : ℕ => (R t : ℝ)) =Θ[atTop] fun t => Real.log t) :=
  contact_result (by decide) (rises_contact h)

#print axioms cover_rises
#print axioms sparse_result
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
