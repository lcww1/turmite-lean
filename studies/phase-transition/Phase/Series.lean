import Phase.Partition
import Mathlib.Analysis.Complex.LocallyUniformLimit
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


def coinFactor (z : ℂ) : Rotor → ℂ
  | .right => z
  | .left => 1-z

def monomial (l : List Rotor) (z : ℂ) := (l.map (coinFactor z)).prod
def term (k : ℕ) (i : Game (k+1)) (z : ℂ) :=
  (lap k ∅ (sample i) : ℂ) * monomial (lettersDrawn i.val) z
def series (k : ℕ) (z : ℂ) := ∑' i, term k i z

theorem evaluation (v : Word) (l : List Rotor) :
    monomial l (chance v .right) = ((weightOf v l).toReal : ℂ) := by
  induction l with
  | nil => simp [monomial,weightOf]
  | cons z l ih =>
    simp only [monomial,weightOf,List.map_cons,List.prod_cons,ENNReal.toReal_mul,Complex.ofReal_mul]
    unfold monomial weightOf at ih
    rw [← ih]
    have u := bothWeights (by decide : Rotor.right ≠ .left) v
    have e : coinFactor (chance v .right) z = ((mass v {z}).toReal : ℂ) := by
      cases z
      · rw [coinFactor,← Complex.ofReal_one,← Complex.ofReal_sub]
        exact congrArg Complex.ofReal (show 1-chance v .right = chance v .left by linarith)
      · rfl
    rw [e]

theorem evalSeries (V : Both v) (a : chance v .right ≠ chance v .left) (k : ℕ) :
    series k (chance v .right) = ((expectation v ∅ k).toReal : ℂ) := by
  have e := partition V (k+1) (fun w => (lap k ∅ w : ℝ≥0∞))
    (fun _ _ h d => by rw [(recover h d).2.2.2 k (by omega)])
  change expectation v ∅ k = _ at e
  have b := (finiteLap V a k).2.ne
  rw [e] at b ⊢
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top b),Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp [term,evaluation,ENNReal.toReal_mul]

theorem monoDiff (l : List Rotor) : Differentiable ℂ (monomial l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons z l ih =>
    have m : Differentiable ℂ (fun w => coinFactor w z) := by
      cases z <;> simp only [coinFactor] <;> fun_prop
    exact m.mul ih

theorem closeFactor (V : Both v) (l : 1 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (chance v .right : ℂ) δ, ∀ b : Rotor,
      ‖coinFactor z b‖ ≤ t*chance v b := by
  let r := chance v .right
  let a := chance v .left
  have pos (b) : 0 < chance v b :=
    ENNReal.toReal_pos (mass_pos V b).ne' (measure_ne_top _ _)
  have d : 0 < min r a := lt_min (pos _) (pos _)
  refine ⟨(t-1)*min r a,mul_pos (sub_pos.mpr l) d,?_⟩
  intro z hz b
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have u : ‖coinFactor z b - (chance v b : ℂ)‖ = ‖z - (r:ℂ)‖ := by
    cases b
    · have h : chance v .left = 1-r := by
        unfold r;linarith [bothWeights (by decide : Rotor.right ≠ .left) v]
      rw [h,Complex.ofReal_sub,Complex.ofReal_one,coinFactor,
        show 1-z-(1-(r:ℂ)) = -(z-r) by ring,norm_neg]
    · rfl
  have c : min r a ≤ chance v b := by cases b;exact min_le_right _ _;exact min_le_left _ _
  have h := norm_sub_norm_le (coinFactor z b) (chance v b : ℂ)
  rw [u,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos b)] at h
  change ‖z-(r:ℂ)‖ < (t-1)*min r a at hz
  linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr l.le)]

theorem monoNorm {z : ℂ} (a : ∀ b : Rotor, ‖coinFactor z b‖ ≤ t*chance v b)
    (u : List Rotor) : ‖monomial u z‖ ≤ t^u.length*(weightOf v u).toReal := by
  induction u with
  | nil => simp [monomial,weightOf]
  | cons c u ih =>
    change ‖coinFactor z c * monomial u z‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (a c) ih (norm_nonneg _) ((norm_nonneg _).trans (a c))).trans_eq ?_
    simp only [weightOf,List.map_cons,List.prod_cons,ENNReal.toReal_mul,List.length_cons,pow_succ,chance]
    ring

end
end TurmiteLean.Redraw.Probability.Phase
