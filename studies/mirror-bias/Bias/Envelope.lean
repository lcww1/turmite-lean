import Bias.Density
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

/-- A deterministic upper envelope at the dyadic horizons permits
arbitrary thresholds at the individual dates, including omitted initial dates
(by dropping them from the final nonnegative count). -/
theorem densityBox (V : Both v) (h H : ℕ → ℕ)
    (D : ℕ → Finset Cell) (bad : ℕ → Set Home.Stream)
    (cap : ∀ᶠ n : ℕ in atTop, ∀ i < 2^n, h (i+1) ≤ H n)
    (box : ∀ᶠ n : ℕ in atTop, ∀ w ∉ bad n, ∀ i < 2^n+1,
      (Escape.state i ∅ w).image Prod.fst ⊆ D n)
    (series : Summable (fun n : ℕ =>
      (((2:ℝ)^n+1)*(Home.law V).real (bad n) +
         (bin (D n).card (H n):ℝ) * ((Home.law V).real never)⁻¹) / (2:ℝ)^n)) :
    ∀ᵐ w ∂Home.law V, Tendsto (fun n : ℕ => lowCount h n w/n) atTop (𝓝 0) := by
  apply densityDyadic V
  refine Summable.of_norm_bounded_eventually_nat series ?_
  filter_upwards [cap,box] with n p q
  let f (i : ℕ) := Home.law V {w | (Escape.state i ∅ w).card ≤ H n}
  have t : (∑ i ∈ Finset.range (2^n), Home.law V (scarce h i)) ≤
      ∑ i ∈ Finset.range (2^n+1), f i := by
    rw [Finset.sum_range_succ']
    apply le_add_right
    apply Finset.sum_le_sum
    exact fun i hi => measure_mono fun w hw =>
      (show (Escape.state (i+1) ∅ w).card ≤ h (i+1) from hw).trans (p i (Finset.mem_range.mp hi))
  have e := t.trans (smallCount V _ _ _ _ q)
  have a := ENNReal.inv_ne_top.mpr (positive_escape V).ne'
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _),
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) a⟩) e
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) a)] at r
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at r
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
    (Finset.sum_nonneg (fun i _ => measureReal_nonneg)) (by positivity))]
  exact div_le_div_of_nonneg_right r (by positivity)

end
end TurmiteLean.Redraw.Probability.Bias
