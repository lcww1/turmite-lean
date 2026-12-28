import TripReturn
/-! For a completed trip, exclude the endpoints of the preparation
interval. A failure has either no interior date or a short crowded block. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Finset Filter Asymptotics
open scoped Classical
variable {d t : ℕ}

noncomputable def afterFirst (d t : ℕ) (z : ↥(leaders d t)) := beginTrip d t z + 1
noncomputable def beforeSwitch (d t : ℕ) (z : ↥(leaders d t)) := endTrip d t z - 1

theorem strict_iff : Returned d t ↔ Assignment (afterFirst d t) (beforeSwitch d t) 1 := by
  constructor
  · rintro ⟨f,i,p⟩
    refine ⟨fun z => (f z,0), fun _ _ e => i (congrArg Prod.fst e), fun z => ?_⟩
    have := p z
    exact mem_product.mpr ⟨mem_Icc.mpr (show afterFirst d t z ≤ f z ∧ f z ≤ beforeSwitch d t z by
      unfold afterFirst beforeSwitch;omega), mem_range.mpr (show 0 < 1 by decide)⟩
  · rintro ⟨f,i,p⟩
    have zero (z) : (f z).2 = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (p z)).2))
    refine ⟨fun z => (f z).1,fun a b e => i (Prod.ext e (by rw [zero,zero])),fun z => ?_⟩
    have k := mem_Icc.mp (mem_product.mp (p z)).1
    unfold afterFirst beforeSwitch at k
    dsimp;omega

def Spaced (d t : ℕ) := ∀ z, afterFirst d t z ≤ beforeSwitch d t z

theorem return_test : Returned d t ↔ Spaced d t ∧
    ∀ a b, Test (afterFirst d t) (beforeSwitch d t) 1 a b →
      (jobs (afterFirst d t) (beforeSwitch d t) a b).card ≤ b+1-a := by
  rw [strict_iff]
  constructor
  · intro h
    have sp : Spaced d t := by
      obtain ⟨f,i,p⟩ := h
      intro z
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_product.mp (p z)).1
      exact l.trans r
    exact ⟨sp,by simpa using (critical_iff _ _ _ sp).mp h⟩
  · rintro ⟨sp,p⟩
    apply (critical_iff _ _ _ sp).mpr
    simpa using p

noncomputable def passedTrips (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => passedTrips t d + if Returned d t then 1 else 0

theorem partial_count (t d : ℕ) : passedTrips t d ≤ Budget.tally 2 0 t d := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    rw [passedTrips,Budget.tally]
    split
    · next h => rw [ite_eq_left (returned_budget h)];omega
    · omega

theorem partial_growth (p : ∃ k a : ℕ, ∀ t, First t → R t ≤ k * passedTrips t (R t) + a) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  obtain ⟨k,a,p⟩ := p
  exact Budget.budget_iff.mp ⟨2,0,k,a,fun t ht =>
    (p t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (partial_count t _)) _)⟩

end TurmiteLean.Highways.PhaseOne.Returns
