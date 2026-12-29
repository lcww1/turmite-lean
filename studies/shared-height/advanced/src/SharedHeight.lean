import Joined
/-! A single threshold on the shared height for both short-width tests.
Parameter j gives B's starting height j+1 and A's starting height j+2.
The common shell is j+3. No disjoint assignment across tests is intended. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {j t : ℕ}

def quotaA (n N h : ℕ) : ℕ := min n (N-h)
def quotaB (n N g : ℕ) : ℕ := if 2*n ≤ g then 0 else 2*N-g
noncomputable def shellOne (j t : ℕ) := (activations 1 (j+1) t).card
noncomputable def shellPair (j t : ℕ) := (activations 2 (j+1) t).card
noncomputable def requiredA (j t : ℕ) :=
  quotaA (shellOne j t) (shellPair j t) (fees (j+2) t)
noncomputable def requiredB (j t : ℕ) :=
  quotaB (shellOne j t) (shellPair j t) (fees j t)
noncomputable def required (j t : ℕ) := max (requiredA j t) (requiredB j t)

theorem commonA (j t : ℕ) :
    requiredA j t ≤ fees (j+1) t ↔ ¬ Gap (j+1) 0 t := by
  unfold requiredA quotaA shellOne shellPair Gap OK PaidBand
  rw [add_fees]
  change _ ↔ ¬ (¬ 1 * (activations 1 (j+1) t).card ≤ fees (j+1) t + 0 ∧
    ¬ 1 * (activations 2 (j+1) t).card ≤ fees (j+1) t + fees (j+2) t + 0)
  omega

theorem commonB (j t : ℕ) :
    requiredB j t ≤ fees (j+1) t ↔ ¬ Gap j 1 t := by
  unfold requiredB quotaB shellOne shellPair Gap OK PaidBand
  rw [add_fees]
  change _ ↔ ¬ (¬ 2 * (activations 1 (j+1) t).card ≤ fees j t + 0 ∧
    ¬ 2 * (activations 2 (j+1) t).card ≤ fees j t + fees (j+1) t + 0)
  split <;> omega

theorem shared (j t : ℕ) :
    required j t ≤ fees (j+1) t ↔ ¬ Gap (j+1) 0 t ∧ ¬ Gap j 1 t := by
  rw [required,max_le_iff,commonA,commonB]

def Joint :=
  ∀ j ≥ 12, ∀ t > 2561920,
    (AtRisk 0 (j+1) t ∧ LastIncrease 0 (j+1) t) ∨
    (AtRisk 1 j t ∧ LastIncrease 1 j t) → required j t ≤ fees (j+1) t

theorem joint_exact : Joint ↔ Remaining 0 ∧ Remaining 1 := by
  constructor
  · intro v
    constructor
    · apply (compressed_remaining 0).mpr
      intro d a t b x z
      apply (exact_shortage x.1).mp
      have bad : ¬ OK 1 d 0 t := mt (first d 0 t).mp (not_le_of_gt x.1)
      by_contra m
      have g : Gap d 0 t := ⟨bad,m⟩
      by_cases e : d = 12
      · subst d
        exact ready b.le at2561920 (by decide +kernel) g
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      exact ((shared j t).mp (v j (by omega) t b (Or.inl ⟨x,z⟩))).1 g
    · apply (compressed_remaining 1).mpr
      intro d a t b x z
      apply (exact_shortage x.1).mp
      by_contra m
      exact ((shared d t).mp (v d a t b (Or.inr ⟨x,z⟩))).2
        ⟨mt (first d 1 t).mp (not_le_of_gt x.1),m⟩
  rintro ⟨a,b⟩ j c t e _
  apply (shared j t).mpr
  constructor
  · have v := adequate (p:=0) (d:=j+1) (t:=t) (by
      intro i _ r
      by_cases l : i ≤ 2561920
      · apply (exact_shortage r.1).mp
        exact Classical.byContradiction fun y => initial0 i l (j+1) (by omega)
          ⟨mt (first _ _ _).mp (not_le_of_gt r.1),y⟩
      exact a (j+1) (by omega) i (by omega) r)
    exact fun g => not_or.mpr g v
  · have v := adequate (p:=1) (d:=j) (t:=t) (by
      intro i _ r
      by_cases l : i ≤ 2561920
      · apply (exact_shortage r.1).mp
        exact Classical.byContradiction fun y => initial1 i l j (by omega)
          ⟨mt (first _ _ _).mp (not_le_of_gt r.1),y⟩
      exact b j c i (by omega) r)
    exact fun g => not_or.mpr g v

theorem shared_suffices (v : Joint) :
    (∀ d t, Allow 2 d t ∧ Enough d t) ∧ Renew ∧
      ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  obtain ⟨a,b⟩ := joint_exact.mp v
  have x := reduce_more 0 (by decide) a
  have y := reduce_more 1 (by decide) b
  exact ⟨fun d t => ⟨extendA x d t,extendB y d t⟩,sufficient (Or.inl x)⟩

theorem shared5340 : required 3 5340 = 14 ∧ fees 4 5340 = 12 := by
  unfold required requiredA requiredB shellOne shellPair fees
  simp only [demand_eq,supply_eq,at5340]
  decide +kernel

theorem shared51809 : required 6 51809 = 39 ∧ fees 7 51809 = 26 := by
  unfold required requiredA requiredB shellOne shellPair fees
  simp only [demand_eq,supply_eq,at51809]
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
