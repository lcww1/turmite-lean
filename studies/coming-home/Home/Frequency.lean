import Home.Discount

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

variable {v : Word} {q : ℝ≥0∞}

/-- A discounted upper bound for many resets in a short interval. -/
theorem many (V : Both v) (l : q ≤ 1) (N n k : ℕ) (x : Mask) :
    q^n * law V {w | k < visits n x w} ≤
      discount v q N x * discount v q N ∅ ^ k := by
  induction n generalizing k x with
  | zero => simp [visits]
  | succ n ih =>
    refine le_trans ?_ (mul_le_mul (shrinking V l N x) le_rfl (by simp) (by simp))
    rw [condition V n x (fun i => k < i),discount,pow_succ',mul_assoc,mul_assoc]
    refine mul_le_mul le_rfl ?_ (by simp) (by simp)
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro y
    rw [mul_left_comm, mul_assoc (kernel v x y)]
    refine mul_le_mul le_rfl ?_ (by simp) (by simp)
    by_cases h : y = ∅
    · subst y
      cases k with
      | zero => simpa using (pow_le_one' l n)
      | succ k =>
        simpa [Nat.add_comm 1,pow_succ'] using ih k ∅
    · simpa [h] using ih k y

theorem geometric (V : Both v) (a : ℕ) :
    ∃ r : ℝ≥0∞, r < 1 ∧ ∀ m : ℕ, law V {w | m < visits (a*m) ∅ w} ≤ r^m := by
  obtain ⟨q,N,hq,lo,b⟩ := small_discount V a
  let u := discount v q N ∅
  let r := u / (q^a)
  have P : q^a ≠ 0 := pow_ne_zero _ hq.ne'
  have Q : q^a ≠ ∞ := ENNReal.pow_ne_top (lo.trans ENNReal.one_lt_top).ne
  have lt : r < 1 := (ENNReal.div_lt_iff (.inl P) (.inl Q)).mpr (by rw [one_mul];exact b)
  have c : u ≤ 1 := b.le.trans (pow_le_one' lo.le a)
  let S (m : ℕ) := {w | m < visits (a*m) ∅ w}
  have bound (m : ℕ) : law V (S m) ≤ r^m := by
    have d := (many V lo.le N (a*m) m ∅).trans
      (mul_le_mul c le_rfl (by simp) (by simp))
    rw [one_mul,pow_mul,mul_comm] at d
    have pos := pow_ne_zero m P
    have fin : (q^a)^m ≠ ∞ := ENNReal.pow_ne_top Q
    unfold r
    rw [div_eq_mul_inv,mul_pow,← ENNReal.inv_pow]
    calc
      law V (S m) = law V (S m) * (q^a)^m * ((q^a)^m)⁻¹ := by
        rw [mul_assoc,ENNReal.mul_inv_cancel pos fin,mul_one]
      _ ≤ _ := mul_le_mul d le_rfl (by simp) (by simp)
  exact ⟨r,lt,bound⟩

theorem sparse_grid (V : Both v) (a : ℕ) :
    ∀ᵐ w ∂law V, ∀ᶠ m in atTop, visits (a*m) ∅ w ≤ m := by
  let S (m : ℕ) := {w | m < visits (a*m) ∅ w}
  obtain ⟨r,lt,bound⟩ := geometric V a
  have sum : (∑' m, law V (S m)) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum bound) ?_
    rw [ENNReal.tsum_geometric]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt lt).ne')
  filter_upwards [ae_eventually_notMem sum] with w h
  filter_upwards [h] with m hm
  exact le_of_not_gt hm

theorem visits_mono (x : Mask) (w : Stream) {m n : ℕ} (h : m ≤ n) :
    visits m x w ≤ visits n x w := by
  induction m generalizing n x w with
  | zero => simp [visits]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [visits,visits]
      exact Nat.add_le_add le_rfl (ih _ _ (by omega))

/-- Zero density in integer form: eventually at most one reset per
a laps, for every fixed positive a. -/
theorem zero_density (V : Both v) :
    ∀ᵐ w ∂law V, ∀ a : ℕ, ∀ᶠ n in atTop, a * visits n ∅ w ≤ n := by
  apply ae_all_iff.mpr
  intro a
  by_cases z : a = 0
  · simp [z]
  filter_upwards [sparse_grid V (2*a)] with w h
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  apply eventually_atTop.2
  refine ⟨2*a*(b+1),?_⟩
  intro n hn
  let k := n / (2*a)
  have pos : 0 < 2*a := by omega
  have k1 : b+1 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact hn)
  have upper : n ≤ 2*a*(k+1) := by
    have e : 2*a*k + n%(2*a) = n := Nat.div_add_mod n _
    have lt := Nat.mod_lt n pos
    rw [Nat.mul_add,mul_one]
    omega
  have lim := (visits_mono ∅ w upper).trans (hb (k+1) (by omega))
  calc
    _ ≤ a*(k+k) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*a*k := by ring
    _ ≤ n := Nat.mul_div_le _ _

/-- Counts every initial boundary before the first reset, including
time zero. Infinite on paths which never reset. -/
def waiting (w : Stream) : ℝ≥0∞ :=
  ∑' n, {u | visits n ∅ u = 0}.indicator (fun _ => (1:ℝ≥0∞)) w

theorem infinite_integral (V : Both v) : ∫⁻ w, waiting w ∂law V = ∞ := by
  have h (n : ℕ) : MeasurableSet {w | visits n ∅ w = 0} :=
    count_meas n ∅ (fun k => k = 0)
  unfold waiting
  rw [lintegral_tsum (fun n => (measurable_const.indicator (h n)).aemeasurable)]
  simpa [lintegral_indicator,h] using reset_mean V

end
end TurmiteLean.Redraw.Probability.Home
