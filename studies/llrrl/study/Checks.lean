import Board
set_option autoImplicit false
open Asymptotics
namespace TurmiteLean.Highways.PhaseOne

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 32768 in
theorem ring_one :
    readsRing 0 23 = 14 ∧ crossesRing 0 23 = 6 := by
  decide +kernel

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 32768 in
theorem earlier : ∀ t : Fin 23, 5 * crossesRing 0 t.val ≤ 2 * readsRing 0 t.val := by
  decide +kernel

theorem ring_one_fails :
    2 * readsRing 0 23 < 5 * crossesRing 0 23 ∧ ¬Young 0 23 := by
  unfold Young
  rw [ring_one.1,ring_one.2]
  decide

/-- If the last failing ring at site records stays below a fixed fraction
of the radius (up to a constant), even an unbounded set of inner failures
does not block the proof. -/
def OuterFraction : Prop := ∃ k b : ℕ, ∀ T, First T → ∃ D : ℕ,
    R T ≤ k * (R T - D) + b ∧ ∀ j ≥ D, Young j T

theorem dense_outer (h : OuterFraction) : Density := by
  obtain ⟨k,b,hh⟩ := h
  refine ⟨k,b,?_⟩
  intro T ht
  obtain ⟨D,frac,outer⟩ := hh T ht
  have u (r : ℕ) : r ≤ count T r + D := by
    induction r with
    | zero => omega
    | succ r ih =>
      rw [count]
      by_cases z : D ≤ r
      · have g := good_of_young r T fun j hj => outer j (z.trans hj)
        rw [ite_eq_left g]
        omega
      · omega
  have a : R T - D ≤ count T (R T) := by have := u (R T); omega
  exact frac.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k a) b)

theorem outer_conclusion (h : OuterFraction) :
    ((fun T : ℕ => (R T : ℝ)) =Θ[Filter.atTop] fun T : ℕ => Real.log T) ∧
    ¬ Memory.Highway Short.LLRRL blank ∧ Excursions.DeepRead Short.LLRRL blank :=
  ⟨order (dense_outer h), no_highway (dense_outer h), returns (dense_outer h)⟩

#print axioms reflect_all
#print axioms infinite_background
#print axioms lower
#print axioms local_time
#print axioms rim_size
#print axioms clock
#print axioms forever
#print axioms aggregate
#print axioms contract
#print axioms obstruction
#print axioms dense_of_rings
#print axioms order
#print axioms young_order
#print axioms no_highway
#print axioms returns
#print axioms ring_one
#print axioms earlier
#print axioms ring_one_fails
#print axioms dense_outer
#print axioms outer_conclusion

#print axioms support
#print axioms value_eq
#print axioms snapshot_eq
#print axioms failure
#print axioms dense_board
#print axioms board_conclusion

end TurmiteLean.Highways.PhaseOne
