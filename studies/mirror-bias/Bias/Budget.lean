import Bias.Rims
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff


theorem maxVolume (S : Finset Cell) (k : ℕ) (x : Mask) (w : Weather) :
    volume S k x w ≤ 2 * k * S.card := by
  induction k generalizing x w with
  | zero => simp [volume]
  | succ n ih =>
    have u := Finset.sum_le_sum (s:=S)
      (f:=fun c => if freshHit x c (w 0) then (2:ℝ) else 0)
      (g:=fun _ => (2:ℝ)) (fun i _ => by split <;> norm_num)
    rw [Finset.sum_const,nsmul_eq_mul] at u
    rw [volume,Nat.cast_succ]
    linarith [ih (advance x (w 0)) (rest w)]

theorem maxTotal (k : ℕ) (w : Weather) (n : ℕ) : totalIn k w n ≤ 4*k*(n:ℝ)^2 := by
  induction n with
  | zero => simp [totalIn]
  | succ n ih =>
    have a := maxVolume (rim n) k ∅ w
    rw [rimCard] at a
    unfold totalIn at *
    rw [Finset.sum_range_succ]
    push_cast at *
    linarith

theorem boxBudget (q n : ℕ) (w : Weather) :
    totalIn (2^n) w (2*(q*n)+1) - totalIn (2^n) w 0 ≤
      4*(2*(q:ℝ)+1)^2 * 8^n := by
  have e : 2*((q:ℝ)*n)+1 ≤ (2*q+1)*(2:ℝ)^n := by
    exact_mod_cast (show 2*(q*n)+1 ≤ (2*q+1)*2^n by
      have h := Nat.lt_two_pow_self (n:=n)
      rw [add_mul,one_mul]
      exact Nat.add_le_add (by rw [← mul_assoc];exact Nat.mul_le_mul_left _ h.le) (by omega))
  rw [show totalIn (2^n) w 0 = 0 by simp [totalIn],sub_zero]
  apply (maxTotal _ _ _).trans
  push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (by positivity)).trans ?_
  apply le_of_eq
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul, mul_comm 3 n, pow_mul]
  ring

theorem chooseHeight {d : ℝ} (hd : 0 < d) (q : ℕ) :
    ∃ h : ℕ, 4*(2*(q:ℝ)+1)^2 ≤ h ∧
      d/64*(8*q+2)+Real.log 4 ≤ d/64*(d/4*h) := by
  obtain ⟨h,t⟩ := exists_nat_gt (max (4*(2*(q:ℝ)+1)^2)
    ((d/64*(8*q+2)+Real.log 4)/(d/64*(d/4))))
  obtain ⟨a,b⟩ := max_lt_iff.mp t
  exact ⟨h,a.le,by rw [← mul_assoc,mul_comm _ (h:ℝ)];exact ((div_lt_iff₀ (by positivity)).mp b).le⟩

theorem errors {r l : Rotor} {d : ℝ} (ne : r ≠ l)
    (dr : chance v r - chance v l = d) (hd : 0 < d)
    {h q n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ 2*(q*n))
    (scale : d/64*(8*q+2)+Real.log 4 ≤ d/64*(d/4*h)) (K : ℕ) :
    let D := fun w => receipts r d (rim i) K ∅ w + (rim i).card
    Integrable (fun w => Real.exp (d/64*D w)) (weather v) ∧
    (∫ w, Real.exp (d/64*D w) ∂weather v) ≤
      Real.exp (d/64*(d/4*(↑(h*n) : ℝ))) * (1/4:ℝ)^n := by
  obtain ⟨a,b⟩ := ringMGF ne dr hd (rim i) K ∅
  have c : ((rim i).card:ℝ) ≤ (8*(q:ℝ)+2)*n := by
    rw [rimCard]
    exact_mod_cast (show 4*i+2 ≤ (8*q+2)*n by rw [add_mul, mul_assoc];omega)
  dsimp only
  simp_rw [mul_add,Real.exp_add]
  refine ⟨a.mul_const _,?_⟩
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
  rw [one_mul,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    show (4:ℝ)^n = Real.exp (n * Real.log 4) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4)],
    ← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ d/64)]

end
end TurmiteLean.Redraw.Probability.Bias
