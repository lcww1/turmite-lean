import Lower

/-!
A missing visit threshold gives a quantitative lower bound on how fast
the front must have advanced. Works for all five phases.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Window (weight)
open Real (log)
variable (a : Fin 5)

theorem budget_bound (w x r b : ℝ) (hu : w ≤ 6) (hr : 0 ≤ r)
    (hx : r ≤ x) (h : b ≤ 19600*w*r+350) :
    10/3 * (50*b + 98*w*(x+1)^2 + 350 + 8*(x+1)) ≤ 20000000 * (x+1)^2 := by
  have u := mul_le_mul_of_nonneg_right hu hr
  have v := mul_le_mul_of_nonneg_right hu (sq_nonneg (x+1))
  nlinarith [sq_nonneg x]

theorem thin_time (r T : ℕ) (hr : 1 ≤ r) (hx : r ≤ R a T) (miss : ¬ Heavy a r T) :
    (T:ℝ) ≤ 20000000 * ((R a T:ℝ)+1)^2 * (28/3:ℝ)^r := by
  have u : weight a.val ≤ 6 := by
    have w := Window.weight_le a.val
    split at w <;> omega
  have small : (visits a r 0 T:ℝ) ≤ 19600 * (weight a.val:ℝ) * r + 350 := by
    exact_mod_cast le_of_not_gt miss
  have b := budget_bound (weight a.val) (R a T) r (visits a r 0 T)
    (by exact_mod_cast u) (by positivity) (by exact_mod_cast hx) small
  refine (lower_bound a r T hr).trans ?_
  rw [mul_right_comm (10/3:ℝ)]
  exact mul_le_mul_of_nonneg_right b (by positivity)

/-- Failure forces log(T) below a line of slope log(28/3), up to a log area term. -/
theorem thin_log (r T : ℕ) (ht : 1 ≤ T) (hr : 1 ≤ r)
    (hx : r ≤ R a T) (miss : ¬ Heavy a r T) :
    log T ≤ log 20000000 + 2*log ((R a T:ℝ)+1) + r*log (28/3) := by
  have u : (0:ℝ) < T := by exact_mod_cast ht
  have k := Real.log_le_log u (thin_time a r T hr hx miss)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow] at k
  norm_num at k
  exact k

theorem absorb (A x δ : ℝ) (ha : 0 ≤ A) (hx : 0 ≤ x) (hd : 0 < δ) :
    2*A*log (x+1) ≤ δ*(x+1) + 2*A*log ((2*A+1)/δ) := by
  have q : 0 < (2*A+1)/δ := by positivity
  have u := Real.log_le_sub_one_of_pos (show 0 < (x+1)/((2*A+1)/δ) by positivity)
  rw [Real.log_div (by positivity) q.ne'] at u
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 2*A by positivity)
  have z : 2*A*((x+1)/((2*A+1)/δ)) ≤ δ*(x+1) := by
    have w : 0 < 2*A+1 := by positivity
    rw [div_div_eq_mul_div,← mul_div_assoc, div_le_iff₀ w]
    nlinarith
  linarith

/-- A bound with any log coefficient strictly below k/log(28/3) eventually
forces every layer through ceil(R/k) to satisfy the threshold. -/
theorem no_miss_large (A : ℝ) (ha : 0 ≤ A) (k : ℕ)
    (hk : A * log (28/3) < k) :
    ∃ b : ℕ, ∀ T : ℕ, 1 ≤ T → (R a T:ℝ) ≤ A * log T → b < R a T →
      ∀ r : ℕ, 1 ≤ r → r ≤ R a T → k*r ≤ R a T + k → Heavy a r T := by
  have hlog : 0 < log (28/3) := Real.log_pos (by norm_num)
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let δ := ((k:ℝ) - A*log (28/3))/(2*k)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have id : 2*δ*k = (k:ℝ)-A*log (28/3) := by unfold δ;field_simp
  let C := A * log 20000000 + δ + 2*A*log ((2*A+1)/δ) + A * log (28/3)
  obtain ⟨b,hb⟩ := exists_nat_gt (C/δ)
  refine ⟨b, fun T ht small big r hr hx close => ?_⟩
  by_contra miss
  have u := mul_le_mul_of_nonneg_left (thin_log a r T ht hr hx miss) ha
  have v := absorb A (R a T) δ ha (by positivity) hδ
  have bound : C < δ*(R a T:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hb.trans (by exact_mod_cast big))
  have rem : A*log (28/3)*r ≤ (1-2*δ)*(R a T:ℝ) + A*log (28/3) := by
    apply le_of_mul_le_mul_left _ kp
    have w : (k:ℝ)*r ≤ (R a T:ℝ)+k := by exact_mod_cast close
    have b1 := mul_le_mul_of_nonneg_left w (show 0 ≤ A*log (28/3) by positivity)
    have b2 := congrArg (fun z : ℝ => z * R a T) id
    linarith
  unfold C at bound
  linarith

end TurmiteLean.Highways.Uniform
