import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Real
open scoped Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Tilt one cylinder. d is the drop in log density, p the forward mass, q its reverse. -/
theorem tilt {p q d t : ℝ} (hp : 0 ≤ p) (bal : p = q * exp d) :
    t*p - (exp t - 1)*q + (p-q) ≤ p*d := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t-d)) hp
  have eq : p * exp (t-d) = q * exp t := by
    rw [bal, mul_assoc, ← exp_add, show d+(t-d) = t by ring]
  rw [eq] at h
  linarith

/-- Bad rows need only the two endpoint masses, a bound on the local weight
change and the cost k of describing the arc. No area factor. -/
theorem codeCost {p x y d b k : ℝ} (hp : 0 < p) (hx : p ≤ x) (hy : 0 < y)
    (drop : log x - log y - b ≤ d) :
    -(p * (b+k) + y * exp (-k)) ≤ p*d := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (log y - log p - k)) hp.le
  have eq : p * exp (log y - log p - k) = y * exp (-k) := by
    rw [show log y-log p-k = log y + -k - log p by ring, exp_sub, exp_add, exp_log hy, exp_log hp]
    field_simp
  rw [eq] at h
  have hl := mul_le_mul_of_nonneg_left ((log_le_log hp hx).trans
    (show log x ≤ d + log y + b by linarith)) hp.le
  linarith

/-- Countably many rows of a projected stationary transition. On inside rows
the reversed mass is q. Outside rows are charged to a summable bill. -/
theorem entropyBound {ι : Type*} {p q d bill a z : ι → ℝ} {P Q E : ℝ}
    (stat : HasSum (fun i => p i * d i) 0)
    (mass : HasSum (fun i => p i - q i) 0)
    (cost : HasSum bill E) (sel : HasSum a P) (rev : HasSum z Q)
    (rows : ∀ i, 0 ≤ bill i ∧
       ((0 ≤ p i ∧ p i = q i * exp (d i) ∧
         ((a i = p i ∧ z i = q i) ∨ (a i = 0 ∧ z i = 0))) ∨
        (q i = p i ∧ a i = 0 ∧ z i = 0 ∧ -bill i ≤ p i * d i)))
    (t : ℝ) : t*P - (exp t - 1)*Q ≤ E := by
  have lt := ((sel.mul_left t).sub (rev.mul_left (exp t - 1))).add mass
  have rt := stat.add cost
  have h : t*P - (exp t - 1)*Q + 0 ≤ 0 + E := by
    apply hasSum_le _ lt rt
    intro i
    obtain ⟨bc, ⟨hp,hq,⟨ha,hz⟩|⟨ha,hz⟩⟩|⟨hq,ha,hz,h⟩⟩ := rows i
    · rw [ha,hz]; linarith [tilt (t := t) hp hq]
    · have u := tilt (t := 0) hp hq
      simp at u
      rw [ha,hz]; linarith
    · rw [ha,hz,hq]; linarith
  simpa using h

theorem identify {P Q : ℝ} (hq : 0 ≤ Q)
    (cuts : ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → t*P - (exp t - 1)*Q ≤ ε) :
    P ≤ Q := by
  by_contra! bad
  have hp := lt_of_le_of_lt hq bad
  let t := (P-Q)/(2*P)
  have t0 : 0 < t := div_pos (by linarith) (by positivity)
  have et : t*(2*P) = P-Q := div_mul_cancel₀ _ (by positivity)
  have t1 : 0 < 1-t := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < 2*P)).mpr (by linarith)
  have eg : (1-t) * exp t ≤ 1 := by
    have u := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at u
    linarith
  have pos : 0 < t*P - (exp t - 1)*Q := by
    apply pos_of_mul_pos_left _ t1.le
    have h := mul_le_mul_of_nonneg_right eg hq
    have h' := mul_pos t0 (sub_pos.mpr bad)
    nlinarith [congrArg (fun z => t*z) et]
  linarith [cuts t _ (half_pos pos)]

end
end TurmiteLean.Redraw.Probability.Rate

