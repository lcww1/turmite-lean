import Locks.Average
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

/-- Centred increments of a bounded observable on successive masks. -/
def noise (d : Mask → Mask → ℝ) : ℕ → Mask → Home.Stream → ℝ
  | 0,_,_ => 0
  | n+1,x,w => d x (w 0 x) + noise d n (w 0 x) (skip w)

theorem noise_meas (d : Mask → Mask → ℝ) (n : ℕ) (x : Mask) : Measurable (noise d n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have t : Measurable (fun p : Mask × Home.Stream => d x p.1 + noise d n p.1 p.2) :=
      measurable_from_prod_countable_right (fun y => (measurable_const (a := d x y)).add (ih y))
    have ma : Measurable (fun w : Home.Stream => (w 0 x,skip w)) :=
      ((measurable_pi_apply x).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply _)
    exact t.comp ma

theorem noise_bound {d : Mask → Mask → ℝ} (b : ∀ x y, |d x y| ≤ 1)
    (n : ℕ) (x : Mask) (w : Home.Stream) : |noise d n x w| ≤ n := by
  induction n generalizing x w with
  | zero => simp [noise]
  | succ n ih =>
    rw [noise,Nat.cast_succ,add_comm (n:ℝ)]
    exact (abs_add_le _ _).trans (add_le_add (b _ _) (ih _ _))

theorem exp_step {t z : ℝ} (pos : 0 < t) (sm : t ≤ 1/2) (b : |z| ≤ 1) :
    Real.exp (t*z-2*t^2) ≤ 1+t*z := by
  have h := (abs_le.mp b).1
  have p : 1/2 ≤ 1+t*z := by nlinarith
  have r : z^2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |z| ≤ |(1:ℝ)| by simpa))
  have g := Real.add_one_le_exp (-(t*z-2*t^2))
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at g
  have a : 1 ≤ (1+t*z)*(-(t*z-2*t^2)+1) := by
    nlinarith only [mul_le_mul_of_nonneg_left r (sq_nonneg t),
      mul_le_mul_of_nonneg_left p (sq_nonneg t)]
  exact (show Real.exp (t*z-2*t^2) ≤ 1+t*z by
    nlinarith only [mul_le_mul_of_nonneg_right a (Real.exp_pos (t*z-2*t^2)).le,
      mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ 1+t*z)])

theorem mgf (V : Both v) {d : Mask → Mask → ℝ} (b : ∀ x y, |d x y| ≤ 1)
    (zero : ∀ x, P V (d x) x = 0)
    {t : ℝ} (pos : 0 < t) (sm : t ≤ 1/2) (n : ℕ) (x : Mask) :
    (∫ w, Real.exp (t * noise d n x w - 2*t^2*n) ∂Home.law V) ≤ 1 := by
  induction n generalizing x with
  | zero => simp [noise]
  | succ n ih =>
    let g := fun y w => Real.exp (t * (d x y + noise d n y w) - 2*t^2*(↑(n+1 : ℕ) : ℝ))
    have gm (y) : Measurable (g y) :=
      ((measurable_const.mul (measurable_const.add (noise_meas _ _ _))).sub measurable_const).exp
    have gb (y w) : |g y w| ≤ Real.exp (t*(1+n)) := by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_trans (le_abs_self _) (b x y))
        (le_trans (le_abs_self _) (noise_bound b n y w))) pos.le)
    rw [show (fun w => Real.exp (t * noise d (n+1) x w - 2*t^2*(↑(n+1 : ℕ) : ℝ))) =
      fun w => g (w 0 x) (skip w) from rfl,step_int V x g gm gb]
    have ig : Integrable (fun y => ∫ w, g y w ∂Home.law V) (trans V x) :=
      real_int (measurable_of_countable _) fun y => by
        simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := Home.law V)
          (f := g y) (C := Real.exp (t*(1+n))) (Eventually.of_forall fun w => by simpa using gb y w)
    have id' : Integrable (d x) (trans V x) := real_int (measurable_of_countable _) (b x)
    refine (integral_mono ig ((integrable_const (1:ℝ)).add (id'.const_mul t)) ?_).trans ?_
    · intro y
      have r : g y = fun w => Real.exp (t*d x y-2*t^2) *
          Real.exp (t*noise d n y w - 2*t^2*n) := by
        ext w
        unfold g
        rw [← Real.exp_add,Nat.cast_succ]
        congr 1
        ring
      change (∫ w, g y w ∂Home.law V) ≤ 1 + t*d x y
      simp only [r,integral_const_mul]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (ih y)).trans (exp_step pos sm (b x y))
    · change (∫ y, 1 + t*d x y ∂trans V x) ≤ 1
      rw [integral_add (integrable_const _) (id'.const_mul _),integral_const_mul,
        show (∫ y, d x y ∂trans V x) = 0 from zero x]
      simp

theorem concentration (V : Both v) {d : Mask → Mask → ℝ} (b : ∀ x y, |d x y| ≤ 1)
    (zero : ∀ x, P V (d x) x = 0) (x : Mask) {t : ℝ} (pos : 0 < t) (sm : t ≤ 1/2) :
    ∀ᵐ w ∂Home.law V, ∀ᶠ n : ℕ in atTop, noise d n x w < 3*t*n := by
  let A := fun n : ℕ => {w | 3*t*n ≤ noise d n x w}
  let r := Real.exp (-(t^2))
  have rp : 0 < r := Real.exp_pos _
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have bound (n : ℕ) : Home.law V (A n) ≤ (ENNReal.ofReal r)^n := by
    let g := fun w => Real.exp (t * noise d n x w - 2*t^2*n)
    have gm : Measurable g :=
      ((measurable_const.mul (noise_meas _ _ _)).sub measurable_const).exp
    have gi : Integrable g (Home.law V) := by
      apply real_int gm (b := Real.exp (t*n))
      intro w
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (noise_bound b n x w)) pos.le))
    have ma : MeasurableSet (A n) := measurableSet_le measurable_const (noise_meas _ _ _)
    have h : (Home.law V).real (A n) ≤ r^n := by
      rw [← integral_indicator_one ma]
      refine (integral_mono ((integrable_const (1:ℝ)).indicator ma) (gi.const_mul (r^n))
        (fun w => ?_)).trans ?_
      · by_cases u : w ∈ A n
        · rw [indicator_of_mem u]
          change 1 ≤ r^n * g w
          unfold r g
          rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
          change 3*t*n ≤ noise d n x w at u
          nlinarith [mul_le_mul_of_nonneg_left u pos.le]
        · rw [indicator_of_notMem u];exact mul_nonneg (pow_nonneg rp.le _) (Real.exp_pos _).le
      · rw [integral_const_mul]
        exact mul_le_of_le_one_right (pow_nonneg rp.le _) (mgf V b zero pos sm n x)
    simpa [measureReal_def,ENNReal.ofReal_pow rp.le] using ENNReal.ofReal_le_ofReal h
  have sum : (∑' n, Home.law V (A n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum bound)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr lt)).ne'
  filter_upwards [ae_eventually_notMem (μ := Home.law V) (s := A) sum] with w h
  exact h.mono fun _ g => lt_of_not_ge g

theorem small_noise (V : Both v) {d : Mask → Mask → ℝ} (b : ∀ x y, |d x y| ≤ 1)
    (zero : ∀ x, P V (d x) x = 0) (x : Mask) :
    ∀ᵐ w ∂Home.law V, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, noise d n x w < ε*n := by
  let t := fun i : ℕ => 1/((i:ℝ)+1)/3
  have a (i : ℕ) : 0 < t i ∧ t i ≤ 1/2 := by
    unfold t
    constructor
    · positivity
    · rw [div_le_iff₀ (by norm_num : (0:ℝ)<3),div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
  filter_upwards [ae_all_iff.mpr (fun i => concentration V b zero x (a i).1 (a i).2)] with w hw
  intro ε e
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt e
  exact (hw i).mono fun n u => u.trans_le (mul_le_mul_of_nonneg_right
    (by unfold t;linarith) (Nat.cast_nonneg n))

end
end TurmiteLean.Redraw.Probability.Locks
