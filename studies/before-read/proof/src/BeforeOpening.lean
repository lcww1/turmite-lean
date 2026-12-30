import Future
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical

/-! Online sufficient condition. The next shell must open with both first
budgets paid. Until it opens, no later shell has appeared. Earlier trips of
the next height can cover the temporary shortfall during that interval. -/
namespace BeforeOpening

def Single (j t : ℕ) :=
  shellOne j t ≤ fees (j+1) t ∧ 2 * shellOne j t ≤ fees j t

def Bridge (j t : ℕ) :=
  shellOne j t ≤ fees (j+1) t + fees (j+2) t ∧
  2 * shellOne j t ≤ fees j t + fees (j+1) t

def Guard (j t : ℕ) :=
  Single j t ∨ (shellOne (j+1) t = 0 ∧ Bridge j t)

def Opens (j t : ℕ) :=
  shellOne (j+1) (t-1) = 0 ∧ 0 < shellOne (j+1) t

def Rule (j t : ℕ) :=
  (Opens j t → Single j t) ∧
  (shellOne j (t-1) < shellOne j t → ¬ Single j t →
    shellOne (j+1) t = 0 ∧ Bridge j t)

theorem pair_sum (j t : ℕ) :
    shellPair j t = shellOne j t + shellOne (j+1) t := by
  have h := add_demand 0 (j+1) t
  simp only [bill, Nat.add_zero, Nat.zero_add, one_mul] at h
  exact h

theorem passes {j t : ℕ} (h : Guard j t) : required j t ≤ fees (j+1) t := by
  unfold required requiredA requiredB quotaA quotaB
  rw [pair_sum]
  unfold Guard Single Bridge at h
  split <;> omega

theorem online (j t : ℕ) (prior : Guard j t) (r : Rule j (t+1)) :
    Guard j (t+1) := by
  by_cases s : Single j (t+1)
  · exact Or.inl s
  right
  by_cases n : shellOne j t < shellOne j (t+1)
  · exact r.2 n s
  have a : fees j t ≤ fees j (t+1) := card_le_card (trips_mono 1 _ (Nat.le_succ _))
  have b : fees (j+1) t ≤ fees (j+1) (t+1) := card_le_card (trips_mono 1 _ (Nat.le_succ _))
  have c : fees (j+2) t ≤ fees (j+2) (t+1) := card_le_card (trips_mono 1 _ (Nat.le_succ _))
  rcases prior with one|⟨e,u⟩
  · unfold Single at one s
    omega
  constructor
  · exact Nat.eq_zero_of_not_pos fun p => s (r.1 ⟨e,p⟩)
  · unfold Bridge at *
    omega

theorem local_iff (j a : ℕ) (base : Guard j a) :
    (∀ t ≥ a, Guard j t) ↔ ∀ t > a, Rule j t := by
  constructor
  · intro h t b
    have x := h t b.le
    exact ⟨fun p => x.resolve_right (fun w => (ne_of_gt p.2) w.1),
      fun _ y => x.resolve_left y⟩
  intro h t b
  induction t, b using Nat.le_induction with
  | base => exact base
  | succ i l ih => exact online j i ih (h _ (by omega))

theorem vacant (j t : ℕ) (e : ∀ i ≤ t, row i ≤ j+2) : Guard j t := by
  have v : shellOne j t = 0 := (empty_iff (j+1) t).mpr e
  left
  simp [Single,v]

theorem old_base (j : ℕ) (b : 16 ≤ j) : Guard j 12405772 := by
  apply vacant
  intro i hi
  have := Extent3.ceiling i hi
  omega

theorem shared_at {j t : ℕ} (l : 16 ≤ j) (t0 : 12405772 ≤ t)
    (h : ∀ u > 12405772, u ≤ t → Rule j u) : required j t ≤ fees (j+1) t := by
  apply passes
  induction t, t0 using Nat.le_induction with
  | base => exact old_base j l
  | succ i a ih => exact online j i (ih fun u b c => h u b (by omega)) (h _ (by omega) le_rfl)

end BeforeOpening
#print axioms BeforeOpening.shared_at
#print axioms BeforeOpening.local_iff
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
