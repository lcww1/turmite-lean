import Extent3
import Extent2
import Extent1
import Twin
/-! Exclude all completed ranges from the short-width and rescue criteria.
These statements leave a uniform hypothesis at arbitrarily high cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 50000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {d p t : ℕ}

def Covered (d p : ℕ) := (p=0 ∧ d < 15) ∨ (p=1 ∧ d < 14)

theorem windows_all (l : 3 ≤ d) (v : Covered d p) (t : ℕ) :
    Gap d p t ↔ rare d p t := by
  by_cases q : d < 12
  · exact windows12 l q (by unfold Covered at v;omega)
  have z : ¬ Gap d p t := by
    rcases v with ⟨rfl,b⟩|⟨rfl,b⟩
    · exact Extent3.safe0ext t d (by omega) b
    · exact Extent3.safe1ext t d (by omega) b
  simp [rare,z,show d ≠ 4 by omega,show d ≠ 6 by omega]

theorem only_six (l : 3 ≤ d) (v : Covered d p) (t : ℕ) :
    LastCritical d p t ↔ (d=4 ∧ p=0 ∧ t=5340) ∨
      (d=6 ∧ p=1 ∧ (t=46110 ∨ t=46590 ∨ t=51809 ∨ t=56760 ∨ t=59970)) := by
  by_cases q : d < 12
  · exact six12 l q (by unfold Covered at v;omega)
  constructor
  · intro x
    have h := (windows_all l v t).mp x.1.1
    unfold rare at h
    omega
  · intro y
    omega

def SharedLater :=
  ∀ j ≥ 14, ∀ t > 12405772,
    (AtRisk 0 (j+1) t ∧ LastIncrease 0 (j+1) t) ∨
    (AtRisk 1 j t ∧ LastIncrease 1 j t) → required j t ≤ fees (j+1) t

theorem after_horizon : SharedLater ↔ Joint := by
  constructor
  · intro h j a t _ x
    by_cases s : j < 14
    · exact (shared j t).mpr ⟨Extent3.safe0ext t (j+1) (by omega) (by omega),
        Extent3.safe1ext t j (by omega) s⟩
    by_cases m : t ≤ 12405772
    · exact (shared j t).mpr ⟨Extent3.prefix0 t m (j+1) (by omega),
        Extent3.prefix1 t m j (by omega)⟩
    exact h j (by omega) t (by omega) x
  intro h j a t b x
  exact h j (by omega) t (by omega) x

theorem common_target (h : SharedLater) :
    (∀ d t, Allow 2 d t ∧ Enough d t) ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  shared_suffices (after_horizon.mp h)

theorem either_rescue (h : Extent3.Need0 ∨ Extent3.Need1) :
    Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  rescue_suffices (h.imp Extent3.reduce0 Extent3.reduce1)

theorem failureA (bad : ¬ Allow 2 d t) :
    12405772 < t ∧ ∃ i ≥ 15, ∃ u > 12405772, LastCritical i 0 u ∧
      (trips 3 i u).card < Limit 0 1 i ∧ ¬ Payment 0 i u := by
  refine ⟨lt_of_not_ge (fun m => bad (Extent3.every_height t m d).1),?_⟩
  have r : ¬ Extent3.Need0 := fun m => bad (Extent3.conditionalA m d t)
  unfold Extent3.Need0 at r
  push Not at r
  exact r

theorem failureB (bad : ¬ Enough d t) :
    12405772 < t ∧ ∃ i ≥ 14, ∃ u > 12405772, LastCritical i 1 u ∧
      (trips 3 i u).card < Limit 1 2 i ∧ ¬ Payment 1 i u := by
  refine ⟨lt_of_not_ge (fun m => bad (Extent3.every_height t m d).2),?_⟩
  have r : ¬ Extent3.Need1 := fun m => bad (Extent3.conditionalB m d t)
  unfold Extent3.Need1 at r
  push Not at r
  exact r

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
