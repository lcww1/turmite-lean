import Phase.Cutoff
import Phase.Capacity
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


/-- Tail sums in physical distance units. The argument f i denotes
the probability of a strictly larger (integer) distance than i. -/
def truncated (f : ℕ → ℝ) (m : ℕ) := ∑ i ∈ Finset.range m, f i

variable {F : ℕ → ℝ} {C d : ℝ}

theorem blockSum (F : ℕ → ℝ) (j : ℕ) :
    truncated F (2^(j+1)) = truncated F (2^j) +
      ∑ i ∈ Finset.range (2^j), F (2^j+i) := by
  unfold truncated;rw [pow_succ,mul_two,Finset.sum_range_add]

theorem blockUpper (h : Antitone F) (j : ℕ) :
    truncated F (2^(j+1)) ≤ truncated F (2^j) + 2^j * F (2^j) := by
  rw [blockSum]
  apply add_le_add le_rfl
  simpa using Finset.sum_le_sum (s:=Finset.range (2^j)) (fun i _ =>
    h (show 2^j ≤ 2^j+i by omega))

theorem blockLower (h : Antitone F) (j : ℕ) :
    truncated F (2^j) + 2^j * F (2^(j+1)) ≤ truncated F (2^(j+1)) := by
  rw [blockSum]
  apply add_le_add le_rfl
  simpa using Finset.sum_le_sum (s:=Finset.range (2^j)) (fun i a =>
    h (show 2^j+i ≤ 2^(j+1) by rw [pow_succ];have := Finset.mem_range.mp a;omega))

theorem logLower (h : Antitone F) (z : 0 ≤ F 0) (N : ℕ)
    (u : ∀ j ≤ N, C ≤ 2^j*F (2^j)) :
    N*C/2 ≤ truncated F (2^N) := by
  induction N with
  | zero => simpa [truncated] using z
  | succ N ih =>
    have w := ih (fun j a => u j (by omega))
    have m := u (N+1) le_rfl
    rw [pow_succ] at m
    push_cast
    linarith [blockLower h N]

theorem logUpper (h : Antitone F) (z : ∀ i, 0 ≤ F i)
    (c : 0 ≤ C) (a : 1 < r) (u : ∀ j : ℕ, 2^j * F (2^j) ≤ C * Real.exp (-(d*r^j)))
    (N : ℕ) (q : 1 ≤ d*r^N) (m : ℕ) :
    truncated F m ≤ F 0 + N*C + C/(1-r⁻¹) := by
  have b : 0 < r := by linarith
  have p : 0 < d := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one q) (by positivity)
  have short (j : ℕ) : truncated F (2^j) ≤ F 0 + j*C := by
    induction j with
    | zero => simp [truncated]
    | succ j ih =>
      have y : Real.exp (-(d*r^j)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := pow_pos b j;nlinarith)
      push_cast
      linarith [blockUpper h j,(u j).trans (mul_le_of_le_one_right c y)]
  have long (j : ℕ) : 2^(N+j)*F (2^(N+j)) ≤ C * (r⁻¹)^j := by
    refine (u _).trans (mul_le_mul_of_nonneg_left ?_ c)
    rw [inv_pow,Real.exp_neg]
    apply (inv_anti₀ (by positivity))
    rw [pow_add,← mul_assoc]
    have e := mul_le_mul_of_nonneg_right q (pow_pos b j).le
    linarith [Real.add_one_le_exp (d*r^N*r^j)]
  have v (j : ℕ) : truncated F (2^(N+j)) ≤ F 0 + N*C +
      C*∑ i ∈ Finset.range j, (r⁻¹)^i := by
    induction j with
    | zero => simpa using short N
    | succ j ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      linarith [blockUpper h (N+j),long j]
  have t := v m
  have y : m ≤ 2^(N+m) := le_trans (Nat.lt_two_pow_self (n:=m)).le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have x : truncated F m ≤ truncated F (2^(N+m)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono y) (fun i _ _ => z i)
  refine (x.trans t).trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ c
  have l : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ a
  rw [le_div_iff₀ (sub_pos.mpr l)]
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

end
end TurmiteLean.Redraw.Probability.Phase
