import BeforeOpening
import FirstShell
import ReachMore3
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical

namespace BeforeOpening
theorem paid_end (u : ℕ) (x : book u = literal38724000) : Single 16 u ∧ Single 17 u := by
  unfold Single shellOne fees
  simp only [demand_eq,supply_eq,x]
  decide +kernel

theorem base_done (j : ℕ) (l : 16 ≤ j) : Guard j 38724000 := by
  have e := paid_end _ at38724000
  by_cases b : j < 18
  · interval_cases j
    · exact Or.inl e.1
    · exact Or.inl e.2
  apply vacant
  intro i a
  have := ReachMore3.ceiling i a
  -- A vacant shell 22 also permits row 21. Exclude row 21 literally.
  have z : (activations 1 19 38724000).card = 0 := by
    rw [demand_eq,at38724000]
    decide +kernel
  have := (empty_iff _ _).mp z i a
  omega

def Later := ∀ j ≥ 16, ∀ t > 38724000, Rule j t

theorem sufficient (h : Later) : SharedLater := by
  intro j l t v _
  by_cases c : j < 16
  · exact (shared j t).mpr ⟨ReachMore3.safe0ext t (j+1) (by omega) (by omega),
       ReachMore3.safe1ext t j (by omega) c⟩
  by_cases a : t ≤ 38724000
  · exact (shared j t).mpr ⟨ReachMore3.prefix0 t a (j+1) (by omega),
       ReachMore3.prefix1 t a j (by omega)⟩
  exact passes ((local_iff _ _ (base_done j (by omega))).mpr
    (h j (by omega)) t (by omega))

theorem goal (h : Later) :
    (∀ d t, Allow 2 d t ∧ Enough d t) ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  common_target (sufficient h)

theorem to_time (t : ℕ) (l : 38724000 ≤ t)
    (h : ∀ j ≥ 16, ∀ u > 38724000, u ≤ t → Rule j u) (d : ℕ) :
    Allow 2 d t ∧ Enough d t := by
  have v (j : ℕ) (g : 16 ≤ j) : Guard j t := by
    induction t, l using Nat.le_induction with
    | base => exact base_done j g
    | succ i a ih => exact online j i (ih (fun k b u c e => h k b u c (by omega)))
                       (h j g _ (by omega) le_rfl)
  constructor
  · apply atA
    intro k e
    by_cases a : k < 17
    · exact ReachMore3.safe0ext t k e a
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact ((shared j t).mp (passes (v j (by omega)))).1
  apply atB
  intro k e
  by_cases b : k < 16
  · exact ReachMore3.safe1ext t k e b
  exact ((shared k t).mp (passes (v k (by omega)))).2

theorem obstruction {d t : ℕ} (x : ¬ Allow 2 d t ∨ ¬ Enough d t) :
    38724000 < t ∧ ∃ j ≥ 16, ∃ u > 38724000, u ≤ t ∧ (
    (Opens j u ∧ ¬ Single j u) ∨
    (shellOne j (u-1) < shellOne j u ∧ ¬ Single j u ∧
      (shellOne (j+1) u ≠ 0 ∨ ¬ Bridge j u))) := by
  have late : 38724000 < t := by
    by_contra! e
    exact not_and_or.mpr x (ReachMore3.every_height t e d)
  have z : ¬ (∀ j ≥ 16, ∀ u > 38724000, u ≤ t → Rule j u) :=
    fun h => not_and_or.mpr x (to_time t late.le h d)
  unfold Rule at z
  push Not at z
  refine ⟨late,?_⟩
  obtain ⟨j,a,u,b,c,r⟩ := z
  exact ⟨j,a,u,b,c,by tauto⟩

def CoveredNow (d p : ℕ) := (p=0 ∧ d < 17) ∨ (p=1 ∧ d < 16)
theorem extended_six {d p : ℕ} (l : 3 ≤ d) (v : CoveredNow d p) (t : ℕ) :
    LastCritical d p t ↔ (d=4 ∧ p=0 ∧ t=5340) ∨
      (d=6 ∧ p=1 ∧ (t=46110 ∨ t=46590 ∨ t=51809 ∨ t=56760 ∨ t=59970)) := by
  by_cases q : d < 12
  · exact six12 l q (by unfold CoveredNow at v;omega)
  have m : ¬ Gap d p t := by
    rcases v with ⟨rfl,b⟩|⟨rfl,b⟩
    · exact ReachMore3.safe0ext t d (by omega) b
    · exact ReachMore3.safe1ext t d (by omega) b
  exact iff_of_false (fun h => m h.1.1) (by omega)

end BeforeOpening
#print axioms ReachMore3.every_height
#print axioms BeforeOpening.goal
#print axioms BeforeOpening.obstruction
#print axioms BeforeOpening.extended_six
#print axioms FirstShell.one_test
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
