import Home.Excursion
import Home.Squares

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- The mean time from the empty mask to its first positive return.
A nonreturn has duration infinity. -/
theorem infinite_wait {v : Word} (V : Both v) : waitMean v ∅ = ∞ := by
  by_contra fin
  have small (n : ℕ) : waitMean v (square n) ≠ ∞ := by
    obtain ⟨x,a,b⟩ := two_laps V n
    have mid : waitMean v x ≠ ∞ := by
      rcases through_step fin a with h|h
      · rw [h];exact fin
      · exact h
    exact (through_step mid b).resolve_left (sq_ne n)
  have inf : ∑' _ : ℕ, (mass v {Rotor.right})^4 = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ (mass_pos V _).ne')
  apply fin
  rw [occupation]
  apply top_unique
  refine le_trans (b := ∑' n, weight v (square n) * ∑' k, hit v k (square n)) ?_
    (ENNReal.tsum_comp_le_tsum_of_injective sq_inj (fun x => weight v x * ∑' k, hit v k x))
  rw [← inf]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [sq_mass]
  exact le_mul_of_one_le_right' (hit_total V (small n))

theorem unbounded_wait {v : Word} (V : Both v) (a : ℝ≥0∞) (h : a ≠ ∞) :
    ∃ n : ℕ, a < ∑ i ∈ Finset.range n, tail v i ∅ := by
  have e := infinite_wait V
  rw [waitMean,ENNReal.tsum_eq_iSup_nat] at e
  exact lt_iSup_iff.mp (e.symm ▸ lt_top_iff_ne_top.mpr h : a < ⨆ n, ∑ i ∈ Finset.range n, tail v i ∅)

end
end TurmiteLean.Redraw.Probability.Home
