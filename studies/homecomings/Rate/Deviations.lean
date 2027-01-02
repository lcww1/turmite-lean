import Rate.Entropy
open Real Finset
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Conditional exponential estimate for bounded centred tests. -/
theorem mgf {a x : ℝ} (h : |x| ≤ 1) (ha : |a| ≤ 1) :
    exp (a*x) ≤ exp (a^2) + a*x := by
  have ax : |a*x| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have e := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (ax.trans ha))
  have sq : (a*x)^2 ≤ a^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) ax 2)
  linarith [add_one_le_exp (a^2)]

/-- Zero conditional mean tested against the exponential of the past sum.
The finite sample may encode a fixed horizon of independent draws. -/
def centred {ι : Type*} [Fintype ι] (m : ι → ℝ) (S : ℕ → ι → ℝ) (k : ℕ) : Prop :=
  (∀ i, S 0 i = 0) ∧ (∀ j < k, ∀ i, |S (j+1) i - S j i| ≤ 1) ∧
  ∀ j < k, ∀ a : ℝ, (∑ i, m i * exp (a*S j i) * (S (j+1) i - S j i)) = 0

theorem capital {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (one : ∑ i, m i = 1)
    (S : ℕ → ι → ℝ) {k : ℕ} (fair : centred m S k) {a : ℝ} (ha : |a| ≤ 1) :
    ∑ i, m i * exp (a * S k i) ≤ exp (k*a^2) := by
  induction k with
  | zero => simp [fair.1, one]
  | succ k ih =>
    have old := ih ⟨fair.1, fun j e => fair.2.1 j (by omega),
      fun j e => fair.2.2 j (by omega)⟩
    calc
      _ ≤ ∑ i, (m i * exp (a*S k i) * exp (a^2) +
          m i * exp (a*S k i) * (S (k+1) i - S k i) * a) := by
        apply sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (mgf (fair.2.1 k (by omega) i) ha)
          (mul_nonneg (hm i) (exp_pos (a*S k i)).le)
        rw [mul_assoc, ← exp_add, show a*S k i+a*(S (k+1) i - S k i) =
          a*S (k+1) i by ring] at h
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul,← sum_mul,fair.2.2 k (by omega),zero_mul,add_zero,
          Nat.cast_succ,add_mul,one_mul,exp_add]
        exact mul_le_mul_of_nonneg_right old (exp_pos _).le

/-- Event A is covered by J one-sided test deviations. Both signs can be
included in the test list. -/
theorem concentration {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (one : ∑ i, m i = 1)
    (A : Finset ι) {k J : ℕ} (S : ℕ → ℕ → ι → ℝ)
    (fair : ∀ j < J, centred m (S j) k) {a : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (cover : ∀ i ∈ A, ∃ j < J, 2*a*k ≤ S j k i) :
    ∑ i ∈ A, m i ≤ J * exp (-(k:ℝ)*a^2) := by
  classical
  have h (j : ℕ) (hj : j ∈ range J) :
      ∑ i, m i * exp (a*S j k i) ≤ exp (k*a^2) :=
    capital m hm one _ (fair j (mem_range.mp hj)) (by rwa [abs_of_pos ha])
  apply (mul_le_mul_iff_left₀ (exp_pos (2*k*a^2))).mp
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ range J, m i * exp (a*S j k i) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨j,hj,good⟩ := cover i hi
      apply le_trans _ (single_le_sum (f := fun j => m i * exp (a*S j k i))
        (fun _ _ => mul_nonneg (hm i) (exp_pos _).le) (mem_range.mpr hj))
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left good ha.le])) (hm i)
    _ ≤ ∑ j ∈ range J, ∑ i, m i * exp (a*S j k i) := by
      rw [sum_comm]
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => mul_nonneg (hm i) (exp_pos _).le
    _ ≤ ∑ _j ∈ range J, exp (k*a^2) := sum_le_sum h
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_assoc,← exp_add]
      ring_nf

end
end TurmiteLean.Redraw.Probability.Rate

