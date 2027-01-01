import Locks
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- One doubled draw. The mean deficit is -d per pair. -/
theorem oneDraw {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1)
    (dr : a-b=d) (hd : 0 < d) :
    a*Real.exp (d/64*(d-2)) + b*Real.exp (d/64*(d+2)) ≤ Real.exp (-(d^2)/128) := by
  have aux (x : ℝ) (lo : -1 ≤ x) (hi : x ≤ 1) :
      Real.exp (d/64*(d-2*x)) ≤ Real.exp (-(d^2)/128)*(1+d/16*((d-x)/2)) := by
    have h := Locks.exp_step (show 0 < d/16 by positivity) (by linarith : d/16 ≤ 1/2)
      (show |(d-x)/2| ≤ 1 from abs_le.mpr ⟨by linarith,by linarith⟩)
    convert mul_le_mul_of_nonneg_left h (Real.exp_pos (-(d^2)/128)).le using 1
    rw [← Real.exp_add];congr 1;ring
  have j := mul_le_mul_of_nonneg_left (aux 1 (by norm_num) le_rfl) ha
  have k := mul_le_mul_of_nonneg_left (aux (-1) le_rfl (by norm_num)) hb
  rw [mul_one] at j
  rw [mul_neg_one,sub_neg_eq_add] at k
  have eq : a = (1+d)/2 := by linarith
  have el : b = (1-d)/2 := by linarith
  rw [eq] at j ⊢
  rw [el] at k ⊢
  linarith only [j,k]

theorem independentProduct {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ)
    (ind : iIndepFun X μ) (meas : ∀ i, AEStronglyMeasurable (X i) μ)
    (pos : ∀ i, ∀ᵐ x ∂μ, 0 ≤ X i x)
    {B : ℝ} (bound : ∀ i, (∫ x, X i x ∂μ) ≤ B) :
    (∫ x, ∏ i, X i x ∂μ) ≤ B ^ Fintype.card ι := by
  rw [ind.integral_fun_prod_eq_prod_integral meas]
  exact (Finset.prod_le_prod₀ (fun i _ => integral_nonneg_of_ae (pos i))
    (fun i _ => bound i)).trans (by simp)

/-- Prefix maximum. The deficit D includes odd prefixes, which may
exceed the preceding even deficit by at most two. -/
theorem stackCost {n : ℕ} (S : ℕ → Ω → ℝ) (D : Ω → ℝ)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (lt : r < 1)
    (step : ∀ i ≤ n, Integrable (fun x => Real.exp (t*S i x)) μ ∧
      (∫ x, Real.exp (t*S i x) ∂μ) ≤ r^i)
    (hit : ∀ x, ∃ i ≤ n, D x ≤ 2 + S i x)
    (finite : Integrable (fun x => Real.exp (t*D x)) μ) :
    (∫ x, Real.exp (t*D x) ∂μ) ≤ Real.exp (t*2)/(1-r) := by
  let I := Finset.range (n+1)
  have m (i) (hi : i ∈ I) := (step i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have p (x) : Real.exp (t*D x) ≤ Real.exp (t*2)*(∑ i ∈ I, Real.exp (t*S i x)) := by
    obtain ⟨i,hi,h⟩ := hit x
    have u := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le)
    rw [mul_add, Real.exp_add] at u
    exact u.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i => Real.exp (t*S i x))
      (fun _ _ => (Real.exp_pos _).le) (show i ∈ I by exact Finset.mem_range.mpr (by omega)))
      (Real.exp_pos _).le)
  have a := integral_mono finite ((integrable_finsetSum I m).const_mul (Real.exp (t*2))) p
  rw [integral_const_mul,integral_finsetSum I m] at a
  refine a.trans ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (Finset.sum_le_sum (fun i hi => (step i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2)).trans ?_
  rw [← tsum_geometric_of_lt_one hr lt]
  exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr i) (summable_geometric_of_lt_one hr lt)

end
end TurmiteLean.Redraw.Probability.Bias
