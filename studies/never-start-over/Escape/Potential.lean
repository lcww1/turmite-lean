import Escape.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

/-- Probability of hitting the empty mask by time N, including time zero. -/
def pot (v : Word) (N : ℕ) (x : Mask) := ∑ i ∈ Finset.range (N+1), hit v i x

theorem split_pot (V : Both v) (N : ℕ) (x : Mask) :
    pot v N x + kill (tail v N) x = 1 := add_next V N x

theorem at_root (V : Both v) (N : ℕ) : pot v N ∅ = 1 := by
  simpa [kill] using split_pot V N ∅

theorem pot_le (V : Both v) (N : ℕ) (x : Mask) : pot v N x ≤ 1 :=
  le_trans le_self_add (split_pot V N x).le

theorem tail_le (V : Both v) (N : ℕ) (x : Mask) : tail v N x ≤ 1 := by
  rw [← survival V]
  exact prob_le_one

theorem pot_mass (V : Both v) (N : ℕ) :
    ∑' x, weight v x * pot v N x ≤ (N:ℝ≥0∞)+1 := by
  simp only [pot,Finset.mul_sum]
  rw [← finite_swap]
  calc
    _ ≤ ∑ _i ∈ Finset.range (N+1), (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      have e := prefix_reversal v i 0
      simp only [tail, mul_one,Nat.zero_add] at e
      exact e.le.trans (tail_le V i ∅)
    _ = _ := by simp

def avg (v : Word) (f : Mask → ℝ≥0∞) (x : Mask) := ∑' y, kernel v x y * f y

theorem pot_step (V : Both v) (N : ℕ) (x : Mask) :
    pot v N x ≤ avg v (pot v N) x + if x = ∅ then tail v (N+1) ∅ else 0 := by
  by_cases h : x = ∅
  · subst x
    rw [at_root V,ite_eq_left rfl,tail,advance,avg,← ENNReal.tsum_add]
    simp_rw [← mul_add,split_pot V,mul_one,rows V]
    exact le_rfl
  · rw [ite_eq_right h,add_zero]
    calc
      _ ≤ pot v (N+1) x := by
        unfold pot
        rw [Finset.sum_range_succ _ (N+1)]
        exact le_self_add
      _ = _ := by
        unfold pot avg
        rw [Finset.sum_range_succ']
        simp only [hit,kill,ite_eq_right h,add_zero]
        simp_rw [Finset.mul_sum]
        rw [finite_swap]

def sqdiff (a b : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal ((a.toReal - b.toReal)^2)

theorem sq_id {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    sqdiff a b + 2*a*b = a^2 + b^2 := by
  have e : (a.toReal-b.toReal)^2 + 2*a.toReal*b.toReal = a.toReal^2+b.toReal^2 := by ring
  have h := congrArg ENNReal.ofReal e
  have i := ENNReal.ofReal_toReal (ha.trans_lt ENNReal.one_lt_top).ne
  have j := ENNReal.ofReal_toReal (hb.trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),i,j] at h
  simpa [sqdiff] using h

def cost (v : Word) (f : Mask → ℝ≥0∞) (x : Mask) :=
  ∑' y, (weight v x * kernel v x y) * sqdiff (f x) (f y)

theorem cost_id (V : Both v) {f : Mask → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (x : Mask) :
    cost v f x + 2*weight v x*f x*avg v f x =
    weight v x*(f x)^2 + weight v x*avg v (fun y => f y ^ 2) x := by
  unfold cost avg
  conv_rhs => lhs; rw [← one_mul (weight v x * f x ^ 2),← rows V x]
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add,← ENNReal.tsum_add]
  apply tsum_congr
  intro y
  calc
    _ = (weight v x * kernel v x y) * (sqdiff (f x) (f y) + 2*f x*f y) := by ring
    _ = _ := by rw [sq_id (hf x) (hf y)]; ring

theorem stationary (V : Both v) (f : Mask → ℝ≥0∞) :
    ∑' x, weight v x * avg v f x = ∑' x, weight v x * f x := by
  simp only [avg,← ENNReal.tsum_mul_left,← mul_assoc]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => by rw [ENNReal.tsum_mul_right,invariant V]

theorem energy (V : Both v) (N : ℕ) :
    ∑' x, cost v (pot v N) x ≤ 2*tail v (N+1) ∅ := by
  let f := pot v N
  let S := ∑' x, weight v x*(f x)^2
  have fin : S ≠ ∞ := by
    have k : S ≤ ∑' x, weight v x*pot v N x :=
      ENNReal.tsum_le_tsum fun x => by
        apply mul_le_mul_right
        rw [pow_two]
        exact mul_le_of_le_one_right' (pot_le V N x)
    exact ne_top_of_le_ne_top (by finiteness) (k.trans (pot_mass V N))
  have bound (x : Mask) :
      2*(weight v x*(f x)^2) + cost v f x ≤
        weight v x*(f x)^2 + weight v x*avg v (fun y => f y ^ 2) x +
        (if x = ∅ then 2*tail v (N+1) ∅ else 0) := by
    rw [← cost_id V (pot_le V N),add_assoc,add_comm _ (cost v f x)]
    apply add_le_add le_rfl
    rw [show 2*(weight v x*(f x)^2)=2*weight v x*f x*f x by ring]
    have m := mul_le_mul_right (pot_step V N x) (2*weight v x*f x)
    rw [mul_add] at m
    by_cases e : x=∅
    · subst x;simpa [f,weight_free,at_root V] using m
    · simpa [f,e] using m
  have b := ENNReal.tsum_le_tsum bound
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left, ENNReal.tsum_add,ENNReal.tsum_add,
    stationary V,tsum_ite_eq,two_mul] at b
  exact ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.mpr ⟨fin,fin⟩) b

end
end TurmiteLean.Redraw.Probability.Escape
