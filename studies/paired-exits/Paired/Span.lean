import MirrorProbability
/- The span estimate for paired exits.
   The right tail of the mate of port zero is not summable at balance.
   This file does not assume or prove a comparison with the second lap. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.Highways Strip
noncomputable section

def rightTail (n : ℕ) : Set Tiles := {x | ∃ j : ℤ, (n:ℤ) < j ∧ Arc x 0 j}

theorem rightTail_meas (n : ℕ) : MeasurableSet (rightTail n) := by
  simp only [rightTail, Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.inter
  · by_cases e : (n:ℤ) < j <;> simp [e]
  · exact arc_meas 0 j

/-- For an i.i.d. pairing field it suffices to know that port one is matched. -/
theorem rightTail_of_matched (v : Word)
    (one : ∀ᵐ x ∂plane v, ∃ j, Arc x 1 j) :
    ∑' n, plane v (rightTail n) = ∞ := by
  by_contra finite
  apply contradiction_normal v
  let S := fun n : ℕ => shift (-(n:ℤ)) ⁻¹' rightTail n
  have total : ∑' n, plane v (S n) ≠ ∞ := by
    have eq (n : ℕ) : plane v (S n) = plane v (rightTail n) :=
      (shift_preserves v _).measure_preimage (rightTail_meas n).nullMeasurableSet
    simpa only [eq] using finite
  filter_upwards [one, ae_eventually_notMem total] with x hx eventual
  refine ⟨hx, ?_⟩
  filter_upwards [eventual] with n hn
  rintro ⟨j,hj,a⟩
  apply hn
  exact ⟨j+n, by omega, (arc_move x 0 (j+n) (-(n:ℤ))).mpr (by simpa using a)⟩

/-- Express the tail for the actual directed field used by a free first lap. -/
theorem first_right_span {v : Word} (V : Both v) (bal : Balanced v) :
    ∑' n, plane v (directed ⁻¹' rightTail n) = ∞ := by
  have D := dir_preserves bal
  have one : ∀ᵐ x ∂plane v, ∃ j, Arc x 1 j := by
    have meas : MeasurableSet {x | ∃ j, Arc x 1 j} := by
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun j => arc_meas 1 j
    rw [← D.map_eq, ae_map_iff D.measurable.aemeasurable meas]
    filter_upwards [half_plane V false] with r hr
    exact hr 1
  have eq (n : ℕ) : plane v (directed ⁻¹' rightTail n) = plane v (rightTail n) :=
    D.measure_preimage (rightTail_meas n).nullMeasurableSet
  simp only [eq]
  exact rightTail_of_matched v one

end
end TurmiteLean.Redraw.Probability.Ports
