import Escape.Potential
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

/-- At least k further resets. -/
def reaches (x : Mask) (k : ℕ) : Set Home.Stream := ⋃ n : ℕ, {w | k ≤ Home.visits n x w}

def freq (V : Both v) (x : Mask) (k n : ℕ) :=
  Home.law V {w | k ≤ Home.visits n x w}

theorem reach_meas (x : Mask) (k : ℕ) : MeasurableSet (reaches x k) :=
  MeasurableSet.iUnion fun n => count_meas n x (fun i => k ≤ i)

theorem inc (x : Mask) (k : ℕ) :
    Monotone fun n => {w | k ≤ Home.visits n x w} := fun _ _ h w t =>
  le_trans t (visits_mono x w h)

theorem limit_freq (V : Both v) (x : Mask) (k : ℕ) :
    Home.law V (reaches x k) = ⨆ n, freq V x k n := (inc x k).measure_iUnion

theorem one_less (V : Both v) (x : Mask) (k n : ℕ) :
    freq V x (k+1) (n+1) =
      ∑' y, kernel v x y * (if y = ∅ then freq V ∅ k n else freq V y (k+1) n) := by
  unfold freq
  rw [condition V n x (fun i => k+1 ≤ i)]
  apply tsum_congr
  intro y
  by_cases e : y=∅ <;> simp [e]
  simp_rw [show ∀ a : ℕ, k < 1+a ↔ k ≤ a from fun a => by omega]

theorem upper (V : Both v) (k n : ℕ) (x : Mask) :
    freq V x (k+1) n ≤ freq V x 1 n * Home.law V (reaches ∅ k) := by
  induction n generalizing x with
  | zero => simp [freq,Home.visits]
  | succ n ih =>
    rw [one_less,one_less V x 0,← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro y
    rw [mul_assoc]
    apply mul_le_mul_right
    by_cases e : y=∅
    · rw [ite_eq_left e,ite_eq_left e,show freq V ∅ 0 n = 1 by simp [freq],one_mul,limit_freq]
      exact le_iSup _ n
    · simpa only [ite_eq_right e] using ih y

theorem lower (V : Both v) (k m n : ℕ) (x : Mask) :
    freq V x 1 n * freq V ∅ k m ≤ freq V x (k+1) (m+n) := by
  induction n generalizing x with
  | zero => simp [freq,Home.visits]
  | succ n ih =>
    rw [one_less V x 0,← ENNReal.tsum_mul_right, Nat.add_succ m n,one_less V x k (m+n)]
    apply ENNReal.tsum_le_tsum
    intro y
    rw [mul_assoc]
    apply mul_le_mul_right
    by_cases e : y=∅
    · rw [ite_eq_left e,ite_eq_left e,show freq V ∅ 0 n = 1 by simp [freq],one_mul]
      exact measure_mono (inc ∅ k (Nat.le_add_right m n))
    · simpa only [ite_eq_right e] using ih y

/-- Infinite-horizon renewal without an optional stopping theorem. -/
theorem renew (V : Both v) (x : Mask) (k : ℕ) :
    Home.law V (reaches x (k+1)) = Home.law V (reaches x 1) * Home.law V (reaches ∅ k) := by
  rw [limit_freq,limit_freq V x 1,ENNReal.iSup_mul]
  apply le_antisymm
  · exact iSup_mono fun n => upper V k n x
  · apply iSup_le
    intro n
    rw [limit_freq,ENNReal.mul_iSup]
    exact iSup_le fun m => le_trans (lower V k m n x) (le_iSup _ (m+n))

theorem reset_count (V : Both v) (k : ℕ) :
    Home.law V (reaches ∅ k) = Home.law V (reaches ∅ 1) ^ k := by
  induction k with
  | zero => rw [show reaches ∅ 0 = univ by ext; simp [reaches],measure_univ,pow_zero]
  | succ k ih => rw [renew,ih,pow_succ']

def never : Set Home.Stream := {w | ∀ n, Home.visits n ∅ w = 0}

theorem never_compl : never = (reaches ∅ 1)ᶜ := by
  ext w
  simp [never,reaches]

theorem split_law (V : Both v) : Home.law V (reaches ∅ 1) + Home.law V never = 1 := by
  rw [never_compl,prob_add_prob_compl (reach_meas _ _)]

theorem exact_resets (V : Both v) (k : ℕ) :
    Home.law V (reaches ∅ k \ reaches ∅ (k+1)) =
      Home.law V (reaches ∅ 1) ^ k * Home.law V never := by
  have sub : reaches ∅ (k+1) ⊆ reaches ∅ k := by
    apply iUnion_subset
    intro i w h
    exact mem_iUnion.mpr ⟨i,le_trans (Nat.le_succ k) h⟩
  apply ENNReal.add_right_inj (measure_ne_top (Home.law V) (reaches ∅ (k+1))) |>.mp
  rw [measure_sdiff sub (reach_meas _ _).nullMeasurableSet (measure_ne_top _ _),
    add_tsub_cancel_of_le (measure_mono sub),
    reset_count V k,reset_count V (k+1),pow_succ _ k,← mul_add,split_law,mul_one]

end
end TurmiteLean.Redraw.Probability.Escape
