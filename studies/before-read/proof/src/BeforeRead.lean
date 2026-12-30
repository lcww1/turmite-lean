import Birth
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace BeforeOpening

/-! All times in the new test are completed moves, before the candidate
read. The test uses the current board and three already closed peak counts.
There is no reference to the last member of a future batch. -/

noncomputable def budgetA (j t : ℕ) : ℕ :=
  fees (j+1) t + if shellOne (j+1) t = 0 then fees (j+2) t else 0
noncomputable def budgetB (j t : ℕ) : ℕ :=
  fees j t + if shellOne (j+1) t = 0 then fees (j+1) t else 0

def Precheck (j t : ℕ) :=
  (Birth j t → shellOne j t + 1 ≤ budgetA j t ∧
      2 * (shellOne j t + 1) ≤ budgetB j t) ∧
  (Birth (j+1) t → shellOne (j+1) t = 0 → Single j t)

theorem same_test (j t : ℕ) : Precheck j t ↔ Rule j (t+1) := by
  unfold Precheck budgetA budgetB Rule Opens Single Bridge
  rw [Nat.add_sub_cancel,increment j t,increment (j+1) t]
  by_cases m : Birth j t
  · have a : ¬ Birth (j+1) t := fun h => by have := m.1;have := h.1;omega
    rw [ite_eq_left m,ite_eq_right a,unchanged m,unchanged m,unchanged m]
    by_cases e : shellOne (j+1) t = 0
    · rw [ite_eq_left e,ite_eq_left e]
      simp [m,a]
      omega
    rw [ite_eq_right e,ite_eq_right e]
    simp [m,a]
    omega
  rw [ite_eq_right m]
  by_cases k : Birth (j+1) t
  · rw [ite_eq_left k,unchanged k,unchanged k,unchanged k]
    simp [m,k]
  rw [ite_eq_right k]
  simp [m,k]

def Watch := ∀ j ≥ 16, ∀ t ≥ 38724000, Precheck j t

theorem equivalent : Watch ↔ Later := by
  constructor
  · intro v j l t a
    cases t with
    | zero => omega
    | succ u => exact (same_test j u).mp (v j l u (by omega))
  intro h j l t a
  exact (same_test j t).mpr (h j l _ (by omega))

theorem success (h : Watch) :
    (∀ d t, Allow 2 d t ∧ Enough d t) ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  goal (equivalent.mp h)

def WarningAt (j t : ℕ) :=
  (Birth j t ∧ (budgetA j t = shellOne j t ∨ budgetB j t = 2*shellOne j t ∨
    budgetB j t = 2*shellOne j t + 1)) ∨
  (Birth (j+1) t ∧ shellOne (j+1) t = 0 ∧ ¬ Single j t)

theorem narrow {j t : ℕ} (h : Guard j t) (bad : ¬ Precheck j t) :
    WarningAt j t := by
  have a : shellOne j t ≤ budgetA j t ∧ 2*shellOne j t ≤ budgetB j t := by
    unfold budgetA budgetB
    unfold Guard Single Bridge at h
    split <;> omega
  unfold Precheck at bad
  rcases not_and_or.mp bad with q|p
  · push Not at q
    exact Or.inl ⟨q.1, by have := q.2;omega⟩
  push Not at p
  exact Or.inr p

theorem before_failure {t d : ℕ} (x : ¬ Allow 2 d t ∨ ¬ Enough d t) :
    ∃ j ≥ 16, ∃ u ≥ 38724000, u < t ∧ Guard j u ∧ WarningAt j u := by
  have a : 38724000 < t := (obstruction x).1
  have e : ∃ u, 38724000 ≤ u ∧ u < t ∧ ∃ j ≥ 16, ¬ Precheck j u := by
    by_contra! m
    refine not_and_or.mpr x (to_time t a.le ?_ d)
    intro j l v r b
    cases v with
    | zero => omega
    | succ u => exact (same_test j u).mp (m u (by omega) (by omega) j l)
  let u := Nat.find e
  obtain ⟨lo,hi,j,l,b⟩ := Nat.find_spec e
  have valid (v : ℕ) (g : 38724000 ≤ v) (r : v ≤ u) : Guard j v := by
    induction v, g using Nat.le_induction with
    | base => exact base_done j l
    | succ i g ih =>
      have m : Precheck j i := by
        by_contra w
        have : Nat.find e ≤ i := Nat.find_min' e ⟨g,by change i+1 ≤ Nat.find e at r;omega,j,l,w⟩
        change i+1 ≤ Nat.find e at r
        omega
      exact online j i (ih (by omega)) ((same_test j i).mp m)
  have h := valid u lo le_rfl
  exact ⟨j,l,u,lo,hi,h,narrow h b⟩
#print axioms same_test
#print axioms success
#print axioms before_failure
end BeforeOpening
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
