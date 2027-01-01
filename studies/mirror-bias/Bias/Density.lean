import Bias.Dated
import Bias.Tail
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

/-- Each date uses its own threshold. Index i represents date i+1. -/
def scarce (h : ℕ → ℕ) (i : ℕ) : Set Home.Stream :=
  {w | (Escape.state (i+1) ∅ w).card ≤ h (i+1)}

def lowCount (h : ℕ → ℕ) (n : ℕ) (w : Home.Stream) : ℝ :=
  ∑ i ∈ Finset.range n, (scarce h i).indicator (fun _ => (1:ℝ)) w

theorem densityDyadic (V : Both v) (h : ℕ → ℕ)
    (series : Summable (fun n : ℕ =>
      (∑ i ∈ Finset.range (2^n), (Home.law V).real (scarce h i)) / (2:ℝ)^n)) :
    ∀ᵐ w ∂Home.law V, Tendsto (fun n : ℕ => lowCount h n w/n) atTop (𝓝 0) := by
  let μ := Home.law V
  have m (i) : MeasurableSet (scarce h i) :=
    (ms (i+1) ∅) (Set.to_countable {z : Mask | z.card ≤ h (i+1)}).measurableSet
  have int (i) : Integrable ((scarce h i).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (m i)
  have pos (i w) : 0 ≤ (scarce h i).indicator (fun _ => (1:ℝ)) w :=
    Set.indicator_nonneg (fun _ _ => by simp) w
  have test (a : ℝ) (ha : 0 < a) :
      ∀ᵐ w ∂μ, ∀ᶠ n : ℕ in atTop, lowCount h (2^n) w < a*(2:ℝ)^n := by
    let E := fun n : ℕ => {w | a*(2:ℝ)^n ≤ lowCount h (2^n) w}
    have summ : Summable (fun n => μ.real (E n)) := by
      refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (series.div_const a)
      intro n
      have t := rare (E:=E n) (μ:=μ) (g:=lowCount h (2^n))
        (show 0 < a*(2:ℝ)^n by positivity)
        (Eventually.of_forall fun w => Finset.sum_nonneg fun i _ => pos i w)
        (integrable_finsetSum _ fun i _ => int i) (Eventually.of_forall fun _ e => e)
      unfold lowCount at t
      rw [integral_finsetSum _ (fun i _ => int i)] at t
      have val (i) : (∫ w, (scarce h i).indicator (fun _ => (1:ℝ)) w ∂μ) =
          μ.real (scarce h i) := integral_indicator_one (m i)
      simp_rw [val] at t
      rw [le_div_iff₀ ha,le_div_iff₀ (by positivity)]
      convert t using 1
      ring
    have y := ENNReal.ofReal_tsum_of_nonneg
      (fun n => (show 0 ≤ μ.real (E n) from measureReal_nonneg)) summ
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at y
    filter_upwards [ae_eventually_notMem (μ:=μ) (s:=E)
      (by rw [← y];exact ENNReal.ofReal_ne_top)] with w t
    exact t.mono fun n a => lt_of_not_ge a
  filter_upwards [ae_all_iff.mpr (fun i : ℕ => test (1/((i:ℝ)+1)/2) (by positivity))] with w p
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt e
  obtain ⟨j,hj⟩ := eventually_atTop.mp (p i)
  filter_upwards [eventually_ge_atTop (2^j)] with n hn
  have ng : 0 < n := lt_of_lt_of_le (by positivity) hn
  have q := (Nat.le_log2 ng.ne').mpr hn
  have r : lowCount h n w ≤ lowCount h (2^(n.log2+1)) w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_log2_self.le)
      (fun i _ _ => pos i w)
  have u : 0 ≤ lowCount h n w := Finset.sum_nonneg fun i _ => pos i w
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg u (Nat.cast_nonneg n)),
    div_lt_iff₀ (by positivity : (0:ℝ)<n)]
  refine (r.trans_lt (hj _ (by omega))).trans_le ?_
  rw [pow_succ]
  have y : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le ng.ne'
  linarith [mul_le_mul hi.le y (by positivity) e.le]

end
end TurmiteLean.Redraw.Probability.Bias
