import Escape.Levels
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word} {B : ℕ}

def dropAt (n : ℕ) : ℝ := (1/2:ℝ)^n / 4
def floorAt (n : ℕ) : ℝ := 1/2 + (1/2:ℝ)^n / 2

theorem attenuation (V : Both v) (big : 4 ≤ (B:ℝ)*q v ^ 12) (n : ℕ) :
    q v ^ (8*B+6) / 16 ≤ q v ^ (12*n+8*B+6) * ((B:ℝ)^n * dropAt n ^ 2) := by
  have z : 1 ≤ ((B:ℝ)*q v ^ 12 * (1/2:ℝ)^2)^n := one_le_pow₀ (by linarith)
  have l := q_pos V
  have t := mul_le_mul_of_nonneg_left z (show 0 ≤ q v ^ (8*B+6) / 16 by positivity)
  rw [mul_one,mul_pow,mul_pow] at t

  rw [← pow_mul (1/2:ℝ), Nat.mul_comm 2 n, pow_mul] at t
  refine t.trans ?_
  rw [show 12*n+8*B+6=12*n+(8*B+6) by omega,pow_add, pow_mul]
  unfold dropAt
  generalize (1/2:ℝ)^n = half at t ⊢
  apply le_of_eq
  ring

theorem drop_bound (V : Both v) (big : 4 ≤ (B:ℝ)*q v ^ 12) (N n : ℕ)
    (tiny : (tail v (N+1) ∅).toReal ≤ q v ^ (8*B+6)/128) (t : Fin B) :
    total v N B n -
      ∑ w : Code B n, value v N (node (extend w t)) ≤ (B:ℝ)^n * dropAt n := by
  let f := fun w : Code B n => value v N (node w) - value v N (node (extend w t))
  have E : ∑ w, f w ^ 2 ≤ (B:ℝ)^n * dropAt n ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (q_pos V) (12*n+8*B+6))
    exact (step_energy V N n t).trans ((show 8*(tail v (N+1) ∅).toReal ≤
      q v ^ (8*B+6)/16 by linarith).trans (attenuation V big n))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Code B n => (1:ℝ)) f
  simp [Code] at cs
  unfold total
  rw [← Finset.sum_sub_distrib]
  apply le_of_sq_le_sq _ (by unfold dropAt;positivity)
  exact cs.trans ((mul_le_mul_of_nonneg_left E (by positivity : (0:ℝ) ≤ (B:ℝ)^n)).trans
    (by apply le_of_eq; ring))

theorem persist (V : Both v) (big : 4 ≤ (B:ℝ)*q v ^ 12) (N : ℕ)
    (tiny : (tail v (N+1) ∅).toReal ≤ q v ^ (8*B+6)/128) (n : ℕ) :
    (B:ℝ)^n * floorAt n ≤ total v N B n := by
  induction n with
  | zero =>
    have u (w : Code B 0) : node w = ∅ := by simp [node]
    simp [floorAt,total,u,value,at_root V]
    norm_num
  | succ n ih =>
    let e := Fin.snocEquiv (n := n) (fun _ => Fin B)
    have st (t : Fin B) :
        (B:ℝ)^n * floorAt (n+1) ≤ ∑ w : Code B n, value v N (node (extend w t)) := by
      have rel : floorAt (n+1) = floorAt n - dropAt n := by
        unfold floorAt dropAt
        rw [pow_succ];ring
      rw [rel,mul_sub]
      linarith only [ih,drop_bound V big N n tiny t]
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => st t)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    unfold total
    rw [← e.sum_comp (fun w => value v N (node w)), Fintype.sum_prod_type]
    rw [pow_succ',mul_assoc]
    exact sum

theorem branching (V : Both v) : ∃ B : ℕ, 4 ≤ (B:ℝ)*q v ^ 12 := by
  obtain ⟨B,a⟩ := exists_nat_gt (4/q v ^ 12)
  exact ⟨B,(div_lt_iff₀ (pow_pos (q_pos V) 12)).mp a |>.le⟩

/-- Quantitative escape at every finite horizon, without assuming recurrence. -/
theorem escape_bound (V : Both v) (big : 4 ≤ (B:ℝ)*q v ^ 12) (N : ℕ) :
    q v ^ (8*B+6)/128 ≤ (tail v N ∅).toReal := by
  have h := q_pos V
  cases N with
  | zero =>
    have e := pow_le_one₀ h.le (q_le v) (n := 8*B+6)
    rw [tail,ENNReal.toReal_one];linarith
  | succ N =>
    by_contra! a
    have j : 1 < (B:ℝ)*q v ^ 4 := by
      have E := pow_le_pow_of_le_one h.le (q_le v) (show 4 ≤ 12 by omega)
      have U := mul_le_mul_of_nonneg_left E (show 0 ≤ (B:ℝ) by positivity)
      linarith
    obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (2*((N:ℝ)+1)) j
    have m := persist V big N a.le n
    have L : (1/2:ℝ) ≤ floorAt n := by unfold floorAt;exact le_add_of_nonneg_right (by positivity)
    have w := (mul_le_mul_of_nonneg_left L (show (0:ℝ) ≤ (B:ℝ)^n by positivity)).trans m
    have t := (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (q v ^ 4)^n)).trans (total_bound V N B n)
    rw [mul_pow] at g
    linarith only [g,t]

end
end TurmiteLean.Redraw.Probability.Escape
