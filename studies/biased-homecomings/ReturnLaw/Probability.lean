import ReturnLaw.Drift
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open Real Filter
open scoped Topology
namespace Biased
noncomputable section

open MeasureTheory Set TurmiteLean.Redraw.Probability.Rate
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrable bounded differences with zero mean against tilts
of the past. This formulation also covers countable path spaces. -/
def increments (μ : Measure Ω) (S : ℕ → Ω → ℝ) : Prop :=
  (∀ ω, S 0 ω = 0) ∧ (∀ n ω, |S (n+1) ω - S n ω| ≤ 1) ∧
  ∀ n a, Integrable (fun ω => exp (a*S n ω)) μ ∧
    Integrable (fun ω => exp (a*S n ω) * (S (n+1) ω - S n ω)) μ ∧
    (∫ ω, exp (a*S n ω) * (S (n+1) ω - S n ω) ∂μ) = 0

theorem moment {S : ℕ → Ω → ℝ} (h : increments μ S) {a : ℝ}
    (ha : |a|≤1) (n : ℕ) :
    (∫ ω, exp (a*S n ω) ∂μ) ≤ exp (n*a^2) := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    obtain ⟨i,j,z⟩ := h.2.2 n a
    calc
      _ ≤ ∫ ω, (exp (a*S n ω)*exp (a^2) +
          exp (a*S n ω)*(S (n+1) ω-S n ω)*a) ∂μ := by
        apply integral_mono (h.2.2 (n+1) a).1 ((i.mul_const _).add (j.mul_const _))
        intro ω
        have v := mul_le_mul_of_nonneg_left (mgf (h.2.1 n ω) ha) (exp_pos (a*S n ω)).le
        rw [← exp_add, show a*S n ω + a*(S (n+1) ω-S n ω) = a*S (n+1) ω by ring] at v
        dsimp
        linarith
      _ ≤ _ := by
        rw [integral_add (i.mul_const _) (j.mul_const _),integral_mul_const,
          integral_mul_const,z,zero_mul,add_zero,Nat.cast_succ,add_mul,one_mul,exp_add]
        exact mul_le_mul_of_nonneg_right ih (exp_pos _).le

theorem testTail {S : ℕ → Ω → ℝ} (h : increments μ S) {a : ℝ}
    (hp : 0<a) (ha : a≤1) (n : ℕ) :
    μ.real {ω | 2*a*n ≤ S n ω} ≤ exp (-(a^2)*n) := by
  have u := (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (exp_pos (a*S n ω)).le)
    (h.2.2 n a).1 (exp (a*(2*a*n)))).trans
    (moment h (by rwa [abs_of_pos hp]) n)
  have e : {ω | exp (a*(2*a*n)) ≤ exp (a*S n ω)} = {ω | 2*a*n ≤ S n ω} := by
    ext ω
    exact exp_le_exp.trans (mul_le_mul_iff_right₀ hp)
  rw [e] at u
  apply (mul_le_mul_iff_right₀ (exp_pos (a*(2*a*n)))).mp
  rw [← exp_add, show a*(2*a*n)+ -(a^2)*n=n*a^2 by ring]
  exact u

theorem upperTests {S : ℕ → Ω → ℝ} (h : increments μ S) {a : ℝ}
    (hp : 0<a) (ha : a≤1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, S n ω < 2*a*n := by
  let A := fun n : ℕ => {ω | 2*a*n ≤ S n ω}
  have s := summable_geometric_of_lt_one (exp_pos (-(a^2))).le
    (exp_lt_one_iff.mpr (by nlinarith))
  have g : Summable (fun n => μ.real (A n)) := by
    apply Summable.of_norm_bounded s
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← exp_nat_mul, mul_comm (n:ℝ)]
    exact testTail h hp ha n
  have v : (∑' n, μ (A n)) ≠ ∞ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      g.tsum_ofReal_ne_top
  simpa [A,not_le] using ae_eventually_notMem v

theorem averageTests {S : ℕ → Ω → ℝ} (h : increments μ S)
    (q : increments μ (fun n ω => -S n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => S n ω/n) atTop (𝓝 0) := by
  have ev : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      |S n ω| < 2*(1/((j:ℝ)+1))*n := by
    refine ae_all_iff.mpr fun j => ?_
    have hp : (0:ℝ)<1/((j:ℝ)+1) := by positivity
    have ha : (1:ℝ)/((j:ℝ)+1)≤1 := div_le_one_of_le₀ (by simp) (by positivity)
    filter_upwards [upperTests h hp ha,upperTests q hp ha] with ω p r
    filter_upwards [p,r] with n l u
    exact abs_lt.mpr ⟨by linarith,l⟩
  filter_upwards [ev] with ω ok
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have z := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  rw [mul_zero] at z
  obtain ⟨j,hj⟩ := (z.eventually (gt_mem_nhds he)).exists
  filter_upwards [ok j,eventually_gt_atTop 0] with n hn pos
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (show (0:ℝ)≤(n:ℝ) by positivity)]
  exact lt_trans ((div_lt_iff₀ (by positivity : (0:ℝ)<n)).mpr hn) hj

/-- Countably many tests, including either sign of each difference.
The choice of a compact budget can be eventual along the sample path. -/
theorem almostSure {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    {d m : ℝ} (hd : 0<d)
    (D T : Ω → ℕ → ℝ) (H : Ω → ℕ → ℕ)
    (test : ℕ → Z → ℝ) (ct : ∀ j, Continuous (test j))
    (f : Z → ℝ) (cf : Continuous f)
    (data : witnessed test f m)
    (S : ℕ → ℕ → Ω → ℝ)
    (center : ∀ j, increments μ (S j) ∧ increments μ (fun k ω => -S j k ω))
    (paths : ∀ᵐ ω ∂μ, Tendsto (H ω) atTop atTop ∧
      (∀ k : ℕ, 4*(k:ℝ) ≤ T ω k) ∧ (∀ k, ∃ n : ℕ, T ω k=n ∧ H ω n=k) ∧
      Tendsto (fun t => D ω (H ω t)/t) atTop (𝓝 (d/4)) ∧
      ∃ r : ℕ → Z, (∀ᶠ k in atTop, f (r k) = D ω k/k) ∧
        ∀ j, (∀ᶠ k in atTop, test j (r k) = S j k ω/k) ∨
          (∀ᶠ k in atTop, test j (r k) = 1/((k:ℝ)+1))) :
    ∀ᵐ ω ∂μ, d ≤ m ∧
      Tendsto (fun t : ℕ => (H ω t:ℝ)/t) atTop (𝓝 (d/(4*m))) ∧
      Tendsto (fun k => T ω k/k) atTop (𝓝 (4*m/d)) := by
  have allTests : ∀ᵐ ω ∂μ, ∀ j,
      Tendsto (fun k => S j k ω/k) atTop (𝓝 0) :=
    ae_all_iff.mpr fun j => averageTests (center j).1 (center j).2
  filter_upwards [paths,allTests] with ω p h
  obtain ⟨grow,long,finish,drift,r,sign,rep⟩ := p
  refine fromWindows hd (D ω) (T ω) (H ω) grow long finish drift test ct f cf data r sign ?_
  intro j
  rcases rep j with a|b
  · exact (h j).congr' (a.mono fun _ he => he.symm)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.congr' (b.mono fun _ he => he.symm)

end
end Biased
