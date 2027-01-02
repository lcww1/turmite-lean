import Rate.Bridge
open MeasureTheory Filter Real Set
open scoped ENNReal Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Convert the lap bound to physical time. The model must supply samples
for the finite list lengths, with k = ceil(ε t). -/
theorem exponential {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    (test : ℕ → Z → ℝ) (cont : ∀ j, Continuous (test j))
    (bridge : ∀ z, (∀ j, test j z ≤ 0) → ∃ μ P Q, limitData μ P Q)
    (mass : ℝ → ℕ → ℝ) (unit : ∀ b t, mass b t ≤ 1) {ε : ℝ} (pos : 0 < ε)
    (records : ∀ J t b, 0 ≤ b → b < 1/2 → 0 < t →
      sample test J ⌈ε*(t:ℕ)⌉₊ b (mass b t)) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ b t, 0 ≤ b → b ≤ δ → 0 < t → mass b t ≤ C * exp (-c*t) := by
  obtain ⟨J,a,ha,est⟩ := uniformBound test cont bridge
  refine ⟨min a (1/4),ε*a^2, (J:ℝ)+exp a, by positivity, by positivity, by positivity, ?_⟩
  intro b t b0 hb ht
  obtain ⟨ba,bq⟩ := le_min_iff.mp hb
  let k := ⌈ε*(t:ℝ)⌉₊
  have kt : ε*t ≤ (k:ℝ) := Nat.le_ceil _
  have kp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) kt
  by_cases big : 1/(k:ℝ) ≤ a
  · have bound := est k b _ ba big (records J t b b0 (by linarith) ht)
    apply bound.trans
    apply mul_le_mul (by linarith [exp_pos a]) _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right kt (sq_nonneg a)]
  · have small := (lt_div_iff₀ kp).mp (not_le.mp big)
    have aux := mul_le_mul_of_nonneg_left kt ha.le
    have lim : 0 ≤ a + -(ε*a^2)*(t:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (aux.trans small.le) ha.le]
    apply (unit b t).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (Nat.cast_nonneg (α := ℝ) J)) (exp_pos _).le)
    rw [← exp_add]
    exact one_le_exp_iff.mpr lim

def frequent {Ω : Type*} (H : ℕ → Ω → ℕ) (r : ℝ) (n : ℕ) : Set Ω :=
  {ω | r*n ≤ (H n ω : ℝ)}

theorem summableEvents {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → μ.real (A n) ≤ C * exp (-c*n)) :
    (∑' n, μ (A n)) ≠ ∞ := by
  have s := (summable_geometric_of_lt_one (exp_pos (-c)).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left C
  have g : Summable (fun n => μ.real (A n)) := by
    apply Summable.of_norm_bounded_eventually s
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← exp_nat_mul, mul_comm (n:ℝ)]
    exact h _ hn
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    g.tsum_ofReal_ne_top

theorem zeroRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℕ → Ω → ℕ)
    (bounds : ∀ r : ℝ, 0 < r → ∃ c C : ℝ, 0 < c ∧
      ∀ n : ℕ, 0 < n → μ.real (frequent H r n) ≤ C * exp (-c*n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (H n ω : ℝ) / n) atTop (𝓝 0) := by
  have good : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n in atTop,
      ω ∉ frequent H (1/((j:ℝ)+1)) n := by
    refine ae_all_iff.mpr fun j => ?_
    obtain ⟨c,C,hc,h⟩ := bounds (1/((j:ℝ)+1)) (by positivity)
    exact ae_eventually_notMem (summableEvents μ _ hc h)
  filter_upwards [good] with ω hw
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists
  filter_upwards [hw j,eventually_gt_atTop 0] with n hn pos
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ hj
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mpr (lt_of_not_ge hn)

end
end TurmiteLean.Redraw.Probability.Rate

