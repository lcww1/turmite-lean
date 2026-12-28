import Budget
import Equivalent

/-! Contraction across an enlarged step and a subcritical linear deficit. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Asymptotics Filter
open Real (log)

theorem discounted {T h M : ℕ} (a : Allowance (stateAt T) (R T) h M)
    (m : ℕ) (fit : 2*((h+1)*m) ≤ R T) :
    (H ((h+1)*m) T : ℝ) ≤ (49/50:ℝ)^m*T + 49/2*M + 350 := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,one_mul]
    have z : (H 0 T:ℝ) ≤ T := by exact_mod_cast H_le 0 T
    linarith [Nat.cast_nonneg (α := ℝ) M]
  | succ m ih =>
    rw [Nat.mul_succ] at fit ⊢
    have prev := ih (by omega)
    let d := (h+1)*m
    have cut := expanded a d (by unfold d; omega)
    have c := local_time (d+h) T
    have s : 100 * H (d+(h+1)) T ≤ 98 * H d T + 49*M + 700 := by
      rw [← Nat.add_assoc]
      omega
    have u : 100 * (H (d+(h+1)) T:ℝ) ≤ 98 * H d T + 49*M + 700 := by exact_mod_cast s
    rw [pow_succ]
    unfold d at u
    linarith

theorem finite {T h M : ℕ} (pos : 1 ≤ T) (a : Allowance (stateAt T) (R T) h M) :
    2*(R T:ℝ) ≤ 4*(h+1)*(log T/log (50/49) + 1) + 49*M + 704 := by
  have lp : 0 < log (50/49) := Real.log_pos (by norm_num)
  have nn : 0 ≤ log T := Real.log_nonneg (by exact_mod_cast pos)
  let m := ⌊log T/log (50/49)⌋₊+1
  have lo : log T/log (50/49) < m := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hi : (m:ℝ) ≤ log T/log (50/49) + 1 := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have sm : (49/50:ℝ)^m*T ≤ 1 := by
    have p : (T:ℝ) ≤ (50/49:ℝ)^m := by
      by_contra! no
      have b := Real.log_le_log (by positivity) no.le
      rw [Real.log_pow] at b
      exact (not_le.mpr ((div_lt_iff₀ lp).mp lo)) b
    calc
      _ ≤ (49/50:ℝ)^m * (50/49:ℝ)^m := mul_le_mul_of_nonneg_left p (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have cmp : (((h+1)*m:ℕ):ℝ) ≤ (h+1)*(log T/log (50/49) + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have u : 0 ≤ (((h+1)*m:ℕ):ℝ) := Nat.cast_nonneg _
  by_cases fits : 2*((h+1)*m) ≤ R T
  · have d := discounted a m fits
    have t : (R T:ℝ) ≤ (((h+1)*m:ℕ):ℝ)+1 + H ((h+1)*m) T := by
      exact_mod_cast reach ((h+1)*m) T
    linarith
  · have t : (R T:ℝ) ≤ 2*(((h+1)*m:ℕ):ℝ) := by exact_mod_cast (le_of_not_ge fits)
    linarith [Nat.cast_nonneg (α := ℝ) M]

/-- A fixed radial enlargement h. Unpaid volume is allowed to grow as
(2-1/k)*R/49 plus an arbitrary additive constant. -/
def Tolerable := ∃ h k b : ℕ, 1 ≤ k ∧ ∀ T, Uniform.First 1 T →
    ∃ M, Allowance (stateAt T) (R T) h M ∧ 49*k*M + R T ≤ 2*k*R T + b

theorem fixed_budget {h B : ℕ}
    (pay : ∀ T, Uniform.First 1 T →
      ∃ f u, PartialPayment (stateAt T) (R T) h B f u) : Tolerable := by
  refine ⟨h,1,49*B,le_rfl,fun T first => ?_⟩
  obtain ⟨f,u,p⟩ := pay T first
  exact ⟨B,sufficient p,by omega⟩

theorem tolerable_upper (ok : Tolerable) :
    (fun T : ℕ => (R T:ℝ)) =O[atTop] fun T : ℕ => log T := by
  obtain ⟨h,k,b,kp,tol⟩ := ok
  let A : ℝ := 4*k*(h+1) / log (50/49)
  let B : ℝ := k*(4*(h+1)+704)+b
  have lp : 0 < log (50/49) := Real.log_pos (by norm_num)
  have ap : 0 ≤ A := by unfold A; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  refine IsBigO.of_bound (A+B) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with T pos hl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R T ≤ R t := ⟨T,pos,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht,ge⟩ := Nat.find_spec ex
  have first : Uniform.First 1 t := ⟨ht,fun u hu ut => lt_of_lt_of_le
    (lt_of_not_ge (fun a => Nat.find_min ex ut ⟨hu,a⟩)) ge⟩
  have le : t ≤ T := Nat.find_min' ex ⟨pos,le_rfl⟩
  obtain ⟨M,a,c⟩ := tol t first
  have base : 49*(k:ℝ)*M + R t ≤ 2*k*R t + b := by exact_mod_cast c
  have v := mul_le_mul_of_nonneg_left (finite ht a) (Nat.cast_nonneg (α := ℝ) k)
  have recd : (R t:ℝ) ≤ A*log t + B := by
    unfold A B t
    unfold t at base
    simp only [div_eq_mul_inv] at v ⊢
    linarith only [base,v]
  have l : log t ≤ log T := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast le)
  have r : (R T:ℝ) ≤ R t := by exact_mod_cast ge
  exact r.trans (recd.trans ((add_le_add (mul_le_mul_of_nonneg_left l ap)
    (le_mul_of_one_le_right bp hl)).trans_eq (by ring)))

theorem tolerable_frequent (ok : Tolerable) : Uniform.Frequent 1 :=
  Uniform.frequent_of_solid 1 (Uniform.solid_of_upper 1 (tolerable_upper ok))

theorem tolerable_order (ok : Tolerable) :
    (fun T : ℕ => (R T:ℝ)) =Θ[atTop] fun T : ℕ => log T :=
  Uniform.order 1 (tolerable_frequent ok)

theorem tolerable_no_highway (ok : Tolerable) : ¬ Highway LLRRL blank :=
  Uniform.no_highway 1 (tolerable_frequent ok)

theorem tolerable_returns (ok : Tolerable) : Excursions.DeepRead LLRRL blank :=
  Uniform.returns 1 (tolerable_frequent ok)

end TurmiteLean.Highways.PhaseOne
