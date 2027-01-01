import Locks
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- F i is the accumulated number of upper reads strictly inside ring i.
S i is the signed turn in rings strictly outside ring i. -/
def visits (F : ℕ → ℝ) (i : ℕ) := F (i+1) - F i

/-- A one-ring lower deviation can be paid for by its own traffic if all
rings are busy. Signed credits telescope over an arbitrary interval. -/
theorem squeeze {F S D : ℕ → ℝ} {d H : ℝ} {N : ℕ}
    (hd : 0 < d)
    (turn : ∀ i ≤ N, |S i| ≤ 8 * visits F i)
    (bias : ∀ i < N, d/2 * visits F (i+1) ≤ S i - S (i+1) + D (i+1))
    (errors : ∀ i ≤ N, D i ≤ d/4 * H)
    (busy : ∀ i ≤ N, H < visits F i)
    {i j : ℕ} (ij : i < j) (jn : j ≤ N) :
    F j - F (i+1) ≤ (32/(32+d)) * (F (j+1) - F i) := by
  have paid (k : ℕ) (ik : i ≤ k) (kn : k ≤ N) :
      d/4 * (F (k+1) - F (i+1)) ≤ S i - S k := by
    induction k, ik using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have t := mul_le_mul_of_nonneg_left (busy (k+1) kn).le (show 0 ≤ d/4 by positivity)
      have u := bias k kn
      unfold visits at t u
      linarith [ih (by omega), errors _ kn]
  have a := (abs_le.mp (turn i (by omega))).2
  have b := (abs_le.mp (turn j jn)).1
  have c := mul_nonneg hd.le ((show 0 ≤ visits F j from by
    linarith [abs_nonneg (S j),turn j jn]))
  unfold visits at a b c
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 32+d)]
  linarith [paid j ij.le jn]

/-- Remove a ring at each end. The final interval consists of one ring. -/
theorem quiet {F S D : ℕ → ℝ} {d H : ℝ} {m : ℕ}
    (hd : 0 < d)
    (turn : ∀ i ≤ 2*m, |S i| ≤ 8 * visits F i)
    (bias : ∀ i < 2*m, d/2 * visits F (i+1) ≤ S i - S (i+1) + D (i+1))
    (errors : ∀ i ≤ 2*m, D i ≤ d/4 * H)
    (start : (32/(32+d))^m * (F (2*m+1) - F 0) ≤ H) :
    ∃ i ≤ 2*m, visits F i ≤ H := by
  by_contra! busy
  let r := 32/(32+d)
  have h (k : ℕ) (km : k ≤ m) :
      F (2*m-k+1) - F k ≤ r^k * (F (2*m+1) - F 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t := squeeze hd turn bias errors busy (i:=k) (j:=2*m-k) (by omega) (by omega)
      rw [show 2*m-(k+1)+1 = 2*m-k by omega, pow_succ', mul_assoc]
      exact t.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have g := (h m le_rfl).trans start
  rw [show 2*m-m=m by omega] at g
  exact (busy m (by omega)).not_ge g

theorem depth {d : ℝ} (hd : 0 < d) :
    ∃ q : ℕ, (32/(32+d))^q * 8 ≤ 1 := by
  obtain ⟨q,h⟩ := exists_pow_lt_of_lt_one (show 0 < (1:ℝ)/8 by norm_num)
    (show 32/(32+d) < 1 by rw [div_lt_iff₀ (by positivity)];linarith)
  exact ⟨q,by linarith⟩

theorem startCost {d A H x : ℝ} {q n : ℕ} (hd : 0 < d) (ha : 0 ≤ A)
    (dep : (32/(32+d))^q * 8 ≤ 1) (box : x ≤ A * 8^n) (cap : A ≤ H) :
    (32/(32+d))^(q*n)*x ≤ H := by
  refine (mul_le_mul_of_nonneg_left box (by positivity : 0 ≤ (32/(32+d))^(q*n))).trans ?_
  rw [pow_mul, mul_left_comm, ← mul_pow]
  exact (mul_le_of_le_one_right ha (pow_le_one₀ (by positivity) dep)).trans cap

end
end TurmiteLean.Redraw.Probability.Bias
