import Home.Kernel

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- The next step must avoid the empty field. -/
def kill (g : Mask → ℝ≥0∞) (x : Mask) := if x = ∅ then 0 else g x

def advance (v : Word) (g : Mask → ℝ≥0∞) (x : Mask) :=
  ∑' y, kernel v x y * kill g y

/-- Probability of seeing no reset on the next n lap boundaries. -/
def tail (v : Word) : ℕ → Mask → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => advance v (tail v n)

/-- First hit, allowing a hit at time zero. -/
def hit (v : Word) : ℕ → Mask → ℝ≥0∞
  | 0 => fun x => if x = ∅ then 1 else 0
  | n+1 => kill fun x => ∑' y, kernel v x y * hit v n y

def waitMean (v : Word) (x : Mask) := ∑' n, tail v n x

theorem dual (v : Word) (n : ℕ) (g : Mask → ℝ≥0∞) :
    ∑' x, weight v x * hit v (n+1) x * g x =
    ∑' y, weight v y * hit v n y * advance v g y := by
  have term (x : Mask) : weight v x * hit v (n+1) x * g x =
      ∑' y, weight v y * hit v n y * (kernel v y x * kill g x) := by
    by_cases h : x = ∅
    · simp [hit,kill,h]
    simp only [hit,kill,ite_eq_right h]
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro y
    rw [← mul_assoc,balance v x y]
    ac_rfl
  simp_rw [term]
  rw [ENNReal.tsum_comm]
  simp only [advance,ENNReal.tsum_mul_left]

theorem prefix_reversal (v : Word) (n k : ℕ) :
    ∑' x, weight v x * hit v n x * tail v k x = tail v (k+n) ∅ := by
  induction n generalizing k with
  | zero =>
    rw [tsum_eq_single ∅]
    · simp [hit,weight_free]
    · intro b h
      simp [hit,h]
  | succ n ih =>
    rw [dual,← show tail v (k+1) = advance v (tail v k) from rfl, ih]
    congr 1
    omega

theorem occupation (v : Word) :
    waitMean v ∅ = ∑' x, weight v x * ∑' n, hit v n x := by
  unfold waitMean
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  simpa only [tail,mul_one,Nat.zero_add] using (prefix_reversal v n 0).symm

theorem finite_swap {α : Type} (s : Finset ℕ) (f : ℕ → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' j, f i j = ∑' j, ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.sum_insert h,ih,ENNReal.tsum_add]

theorem add_next {v : Word} (V : Both v) (n : ℕ) (x : Mask) :
    (∑ i ∈ Finset.range (n+1), hit v i x) + kill (tail v n) x = 1 := by
  induction n generalizing x with
  | zero => by_cases h : x = ∅ <;> simp [hit,tail,kill,h]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    by_cases e : x = ∅
    · simp [e,hit,kill]
    simp only [hit,kill,ite_eq_right e,add_zero,tail,advance]
    rw [finite_swap,← ENNReal.tsum_add]
    refine Eq.trans ?_ (rows V x)
    apply tsum_congr
    intro y
    rw [← Finset.mul_sum,← mul_add]
    have H := ih y
    unfold kill at H
    rw [H,mul_one]

theorem through_step {v : Word} {x y : Mask} (e : waitMean v x ≠ ∞)
    (p : kernel v x y ≠ 0) : y = ∅ ∨ waitMean v y ≠ ∞ := by
  by_cases h : y = ∅
  · exact .inl h
  right
  have b : kernel v x y * waitMean v y ≤ waitMean v x := by
    unfold waitMean
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (b := ∑' n, tail v (n+1) x) ?_ ?_
    · apply ENNReal.tsum_le_tsum
      intro i
      have k := ENNReal.le_tsum (f := fun t => kernel v x t * kill (tail v i) t) y
      simpa only [tail,advance,kill,ite_eq_right h] using k
    · exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun n => tail v n x)
  intro he
  rw [he,ENNReal.mul_top p] at b
  exact e (top_unique b)

theorem hit_total {v : Word} (V : Both v) {x : Mask} (e : waitMean v x ≠ ∞) :
    1 ≤ ∑' i, hit v i x := by
  by_contra! h
  let a := 1 - ∑' i, hit v i x
  have nz : a ≠ 0 := (tsub_pos_of_lt h).ne'
  have low (n : ℕ) : a ≤ tail v n x := by
    apply tsub_le_iff_right.mpr
    rw [add_comm]
    refine (add_next V n x).symm.le.trans ?_
    apply add_le_add
    · exact ENNReal.sum_le_tsum _
    · unfold kill
      split <;> simp
  exact e (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) nz).symm.le.trans
    (ENNReal.tsum_le_tsum low)))

end
end TurmiteLean.Redraw.Probability.Home
