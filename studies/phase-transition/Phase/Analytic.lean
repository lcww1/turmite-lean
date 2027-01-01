import Phase.Series
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


theorem majorant (l : 1 < t) (d : t^2 ≤ r) (a : ℕ) (u : a ≤ n) (w : k ≤ n) :
    (a:ℝ)*t^k ≤ (t-1)⁻¹*r^n := by
  have b : 0 < t := by linarith
  have g := one_add_mul_le_pow (show -2 ≤ t-1 by linarith) n
  rw [show 1+(t-1) = t by ring] at g
  have h : (a:ℝ)*(t-1) ≤ t^n := by
    have v : (a:ℝ) ≤ n := by exact_mod_cast u
    nlinarith
  rw [← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr l),mul_right_comm]
  refine (mul_le_mul h (pow_le_pow_right₀ l.le w) (by positivity) (by positivity)).trans ?_
  rw [← pow_two,← pow_mul,mul_comm n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) d n

theorem summableTime (V : Both v) (k : ℕ) (a : 1 < r)
    (h : (∫⁻ w, ENNReal.ofReal (r ^ elapsed k ∅ w) ∂weather v) < ∞) :
    Summable (fun i : Game k => r ^ elapsed k ∅ (sample i) *
      (weightOf v (lettersDrawn i.val)).toReal) := by
  have e := partition V k (fun w => ENNReal.ofReal (r ^ elapsed k ∅ w))
    (fun _ _ m d => by rw [(recover m d).2.2.1])
  rw [e] at h
  have z : 0 < r := by linarith
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg z.le _)] using
    ENNReal.summable_toReal h.ne

theorem locallyAnalytic (V : Both v) (a : chance v .right ≠ chance v .left) (k : ℕ) :
    AnalyticAt ℂ (series k) (chance v .right : ℂ) := by
  obtain ⟨r,m,b⟩ := biased V a (k+1)
  obtain ⟨t,l,u⟩ := smallBase r m 2
  obtain ⟨δ,d,h⟩ := closeFactor V l
  let U := Metric.ball (chance v .right : ℂ) δ
  have w : DifferentiableOn ℂ (series k) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F:=term k)
      ((summableTime V (k+1) m b).mul_left (t-1)⁻¹) ?_ Metric.isOpen_ball ?_
    · intro i
      exact ((differentiable_const _).mul (monoDiff _)).differentiableOn
    intro i z e
    unfold term
    rw [norm_mul,Complex.norm_natCast]
    have q := drawsLe (k+1) ∅ (sample i)
    rw [(sampleOk i).2] at q
    have g := majorant l u _ (lapLe k ∅ (sample i))
      (show (lettersDrawn i.val).length ≤ elapsed (k+1) ∅ (sample i) by omega)
    refine (mul_le_mul_of_nonneg_left (monoNorm (h z e) (lettersDrawn i.val)) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right g ENNReal.toReal_nonneg
  exact w.analyticAt (Metric.ball_mem_nhds _ d)

end
end TurmiteLean.Redraw.Probability.Phase
