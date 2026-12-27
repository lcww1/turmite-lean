import TurmiteLean.Highways.PlateauSixLap.Weights

/-!
# The split (R10 of the S6 argument), in the form used

At any cell and any stage `u`, a side `s₁` of six-lap weight 4 whose opposite side has weight 0 forces two weights 2
on the perpendicular sides; the form proved here is the consequence used: no perpendicular side has weight 0. Over
the four visit laps the symbol of the cell runs through four consecutive values, so both rotors, hence both tiles,
occur, and each tile pairs `s₁` with a different perpendicular side.
-/

namespace TurmiteLean.Highways.PlateauSixLap
open TurmiteLean.Parity PlateauFirstContact PlateauSeparation
open Classical

/-- Two sides are perpendicular. -/
def Perp (s t : Side) : Prop := t ≠ s ∧ t ≠ s.opposite

/-- The rotor whose tile at colour `col` does not pair `s₁` with `s₃`. -/
def avoidRotor (col : Bool) (s₁ s₃ : Side) : Rotor :=
  if (Tile.ofRotor col .left).mate s₁ = s₃ then .right else .left

theorem rotor_of_mate_ne (col : Bool) (r : Rotor) (s₁ s₃ : Side) (hp : Perp s₁ s₃)
    (h : (Tile.ofRotor col r).mate s₁ ≠ s₃) : r = avoidRotor col s₁ s₃ := by
  obtain ⟨h1, h2⟩ := hp
  revert h1 h2 h
  cases col <;> cases r <;> cases s₁ <;> cases s₃ <;> decide

/-- The symbol increment of one lap with or without a visit. -/
def bump (c : Bool) : Symbol := if c then 1 else 0

/-- Four visits in six laps with a common rotor are impossible: the four pre-visit symbols are consecutive. -/
theorem four_visits_one_rotor (r : Rotor) (c0 c1 c2 c3 c4 c5 : Bool) : ∀ a : Symbol,
    (c0 = true → rotorOf a = r) →
    (c1 = true → rotorOf (a + bump c0) = r) →
    (c2 = true → rotorOf (a + bump c0 + bump c1) = r) →
    (c3 = true → rotorOf (a + bump c0 + bump c1 + bump c2) = r) →
    (c4 = true → rotorOf (a + bump c0 + bump c1 + bump c2 + bump c3) = r) →
    (c5 = true → rotorOf (a + bump c0 + bump c1 + bump c2 + bump c3 + bump c4) = r) →
    c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat + c5.toNat = 4 → False := by
  cases r <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide

theorem ind_eq_toNat (u k : Nat) (p : LatticeHalfEdge) :
    ind u k p = (decide (OnGamma (lapIter (u + k) Parity.blank) p)).toNat := by
  unfold ind gammaIndicator
  by_cases h : OnGamma (lapIter (u + k) Parity.blank) p <;> simp [h]

theorem increment_ind (u k : Nat) (p : LatticeHalfEdge) :
    increment (ind u k p) = bump (decide (OnGamma (lapIter (u + k) Parity.blank) p)) := by
  unfold ind gammaIndicator bump
  by_cases h : OnGamma (lapIter (u + k) Parity.blank) p <;> simp [h] <;> rfl

theorem symbol_step (u k : Nat) (x : Cell) :
    lapIter (u + (k + 1)) Parity.blank x = lapIter (u + k) Parity.blank x + increment (vis u k x) := by
  show lapIter (u + k + 1) Parity.blank x = _
  rw [lapIter_succ']; rfl

theorem ind_zero_of_weight_zero (u k : Nat) (p : LatticeHalfEdge) (h : weight u p = 0) (hk : k ≤ 5) :
    ind u k p = 0 := by
  unfold weight at h
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The split, as used**: a side of weight 4 opposite a side of weight 0 leaves no perpendicular side of
weight 0. -/
theorem corner_impossible (u : Nat) (x : Cell) (s₁ s₃ : Side) (hp : Perp s₁ s₃)
    (h4 : weight u ⟨x, s₁⟩ = 4) (h0 : weight u ⟨x, s₁.opposite⟩ = 0) (h3 : weight u ⟨x, s₃⟩ = 0) : False := by
  -- each lap: the visit count is the indicator of s₁
  have hvis : ∀ k, k ≤ 5 → vis u k x = ind u k ⟨x, s₁⟩ := by
    intro k hk
    have := ind_opp u k x s₁
    have := ind_zero_of_weight_zero u k _ h0 hk
    omega
  -- each visit lap has the rotor that avoids pairing s₁ with s₃
  have hrot : ∀ k, k ≤ 5 → decide (OnGamma (lapIter (u + k) Parity.blank) ⟨x, s₁⟩) = true →
      rotorOf (lapIter (u + k) Parity.blank x) = avoidRotor (oddColour x) s₁ s₃ := by
    intro k hk hc
    have hg : OnGamma (lapIter (u + k) Parity.blank) ⟨x, s₁⟩ := of_decide_eq_true hc
    apply rotor_of_mate_ne _ _ _ _ hp
    intro hm
    have hg' := (onGamma_mate (lapIter (u + k) Parity.blank) x s₁).mpr hg
    rw [tiling_apply, hm] at hg'
    have hz := ind_zero_of_weight_zero u k _ h3 hk
    unfold ind gammaIndicator at hz
    simp [hg'] at hz
  have st : ∀ k, k ≤ 4 → lapIter (u + (k + 1)) Parity.blank x =
      lapIter (u + k) Parity.blank x + bump (decide (OnGamma (lapIter (u + k) Parity.blank) ⟨x, s₁⟩)) := by
    intro k hk
    rw [symbol_step, hvis k (by omega), increment_ind]
  have e1 := st 0 (by omega); have e2 := st 1 (by omega); have e3 := st 2 (by omega)
  have e4 := st 3 (by omega); have e5 := st 4 (by omega)
  have hsum : (decide (OnGamma (lapIter (u + 0) Parity.blank) ⟨x, s₁⟩)).toNat +
      (decide (OnGamma (lapIter (u + 1) Parity.blank) ⟨x, s₁⟩)).toNat +
      (decide (OnGamma (lapIter (u + 2) Parity.blank) ⟨x, s₁⟩)).toNat +
      (decide (OnGamma (lapIter (u + 3) Parity.blank) ⟨x, s₁⟩)).toNat +
      (decide (OnGamma (lapIter (u + 4) Parity.blank) ⟨x, s₁⟩)).toNat +
      (decide (OnGamma (lapIter (u + 5) Parity.blank) ⟨x, s₁⟩)).toNat = 4 := by
    unfold weight at h4
    simp only [ind_eq_toNat] at h4
    exact h4
  have r0 := hrot 0 (by omega); have r1 := hrot 1 (by omega); have r2 := hrot 2 (by omega)
  have r3 := hrot 3 (by omega); have r4 := hrot 4 (by omega); have r5 := hrot 5 (by omega)
  simp only [Nat.zero_add] at e1 e2 e3 e4 e5
  rw [e1] at r1
  rw [e2, e1] at r2
  rw [e3, e2, e1] at r3
  rw [e4, e3, e2, e1] at r4
  rw [e5, e4, e3, e2, e1] at r5
  exact four_visits_one_rotor _ _ _ _ _ _ _ _ r0 r1 r2 r3 r4 r5 hsum

end TurmiteLean.Highways.PlateauSixLap
