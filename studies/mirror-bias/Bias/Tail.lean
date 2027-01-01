import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rare {g : Ω → ℝ} {E : Set Ω} {u : ℝ} (hu : 0 < u)
    (pos : ∀ᵐ x ∂μ, 0 ≤ g x) (int : Integrable g μ)
    (large : ∀ᵐ x ∂μ, x ∈ E → u ≤ g x) :
    u * μ.real E ≤ ∫ x, g x ∂μ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le)
    (mul_meas_ge_le_integral_of_nonneg pos int u)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono_ae large

/-- Repeated one-step integral bounds for the normalised exploration weight.
The count J is the number of laps entering the exterior. -/
theorem exterior {M B : ℝ} (hM : 1 ≤ M) (hB : 0 < B)
    {K n H : ℕ} {E : Set Ω} {W : ℕ → Ω → ℝ} {J : ℕ → Ω → ℕ}
    (init : (∫ x, W 0 x / M ^ J 0 x ∂μ) ≤ B^n)
    (step : ∀ t < K, (∫ x, W (t+1) x / M ^ J (t+1) x ∂μ) ≤
      ∫ x, W t x / M ^ J t x ∂μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ W K x)
    (int : Integrable (fun x => W K x / M ^ J K x) μ)
    (hit : ∀ᵐ x ∂μ, x ∈ E → J K x ≤ H ∧ (4*B)^n * M^H ≤ W K x) :
    μ.real E ≤ (1/4:ℝ)^n := by
  have hm : 0 < M := by linarith
  have v (t : ℕ) (ht : t ≤ K) : (∫ x, W t x / M ^ J t x ∂μ) ≤ B^n := by
    induction t with
    | zero => exact init
    | succ t ih => exact (step t ht).trans (ih (by omega))
  apply le_of_mul_le_mul_left _ (show 0 < (4*B)^n by positivity)
  rw [← mul_pow, show 4*B*(1/4)=B by ring]
  refine (rare (by positivity) ?_ int ?_).trans (v K le_rfl)
  · filter_upwards [pos] with x hx
    exact div_nonneg hx (by positivity)
  · filter_upwards [hit] with x hx e
    rw [le_div_iff₀ (by positivity : 0 < M ^ J K x)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (hx e).1)
      (by positivity : 0 ≤ (4*B)^n)).trans (hx e).2

theorem ultimately {E : ℕ → Set Ω} {C : ℝ} (h : ∀ᶠ n in atTop,
    μ.real (E n) ≤ C * (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  have v : Summable (fun n => μ.real (E n)) :=
    Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C) (by simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] using h)
  apply ae_eventually_notMem
  have a := ENNReal.ofReal_tsum_of_nonneg (fun n => (show 0 ≤ μ.real (E n) from measureReal_nonneg)) v
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at a
  rw [← a]
  exact ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure μ] in
theorem unionRate {n q : ℕ} (A : ℕ → Set Ω)
    (h : ∀ i ≤ 2*(q*n), μ.real (A i) ≤ (1/4:ℝ)^n) :
    μ.real (⋃ i ∈ Finset.range (2*(q*n)+1), A i) ≤ (2*q+1:ℝ) * (1/2:ℝ)^n := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i hi => h i (by simpa using Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have r : 1+(n:ℝ) ≤ 2^n := by
    exact_mod_cast (show 1+n ≤ 2^n by have := Nat.lt_two_pow_self (n:=n);omega)
  push_cast
  calc
    _ ≤ ((2*q+1:ℝ)*2^n) * (1/4:ℝ)^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 2*q+1)]
    _ = _ := by rw [mul_assoc, ← mul_pow];norm_num

end
end TurmiteLean.Redraw.Probability.Bias
