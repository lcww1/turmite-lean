import Home.Process

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

open scoped Topology
variable {v : Word}

/-- The discount stops at the first positive reset or at the cutoff. -/
def discount (v : Word) (q : ℝ≥0∞) : ℕ → Mask → ℝ≥0∞
  | 0 => fun _ => 1
  | m+1 => fun x => q * ∑' y, kernel v x y * (if y = ∅ then 1 else discount v q m y)

def cost (v : Word) (q : ℝ≥0∞) (m : ℕ) (x : Mask) :=
  ∑ i ∈ Finset.range m, q^i * tail v i x

theorem cost_succ (v : Word) (q : ℝ≥0∞) (m : ℕ) (x : Mask) :
    cost v q (m+1) x = q * advance v (cost v q m) x + 1 := by
  rw [cost,Finset.sum_range_succ']
  simp only [pow_zero,tail,mul_one,advance,pow_succ',← ENNReal.tsum_mul_left,finite_swap]
  congr 1
  apply tsum_congr
  intro y
  by_cases h : y = ∅
  · simp [kill,h]
  simp only [kill,ite_eq_right h,cost,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem account (V : Both v) {q : ℝ≥0∞} (l : q ≤ 1) (n : ℕ) (x : Mask) :
    discount v q n x + (1-q) * cost v q n x = 1 := by
  induction n generalizing x with
  | zero => simp [discount,cost]
  | succ n ih =>
    rw [discount,cost_succ,mul_add,mul_one,← add_assoc,mul_left_comm (1-q),← mul_add]
    suffices (∑' y, kernel v x y * (if y = ∅ then 1 else discount v q n y)) +
        (1-q) * advance v (cost v q n) x = 1 by
      rw [this,mul_one,add_comm,tsub_add_cancel_of_le l]
    rw [advance,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    refine Eq.trans ?_ (rows V x)
    apply tsum_congr
    intro y
    by_cases e : y = ∅
    · simp [e,kill]
    simp only [kill,ite_eq_right e]
    rw [mul_left_comm (1-q),← mul_add,ih,mul_one]

theorem shrinking (V : Both v) {q : ℝ≥0∞} (l : q ≤ 1) (m : ℕ) (x : Mask) :
    discount v q (m+1) x ≤ discount v q m x := by
  induction m generalizing x with
  | zero => exact le_self_add.trans (account V l 1 x).le
  | succ m ih =>
    rw [discount,show discount v q (m+1) x = q * ∑' y, kernel v x y * (if y = ∅ then 1 else discount v q m y) from rfl]
    refine mul_le_mul le_rfl ?_ (by simp) (by simp)
    apply ENNReal.tsum_le_tsum
    intro y
    refine mul_le_mul le_rfl ?_ (by simp) (by simp)
    split
    · exact le_rfl
    · exact ih y

theorem small_discount (V : Both v) (a : ℕ) :
    ∃ (q : ℝ≥0∞) (N : ℕ), 0 < q ∧ q < 1 ∧ discount v q N ∅ < q^a := by
  obtain ⟨N,hN⟩ := unbounded_wait V a (ENNReal.natCast_ne_top a)
  have finite (i : ℕ) : tail v i ∅ ≠ ∞ := by
    rw [← survival V]
    exact measure_ne_top _ _
  have cont : Continuous (fun q => cost v q N ∅) := by
    apply continuous_finsetSum
    intro i _
    exact (ENNReal.continuous_mul_const (finite i)).comp (ENNReal.continuous_pow _)
  have larger : (a : ℝ≥0∞) < cost v 1 N ∅ := by simpa [cost] using hN
  have ev : ∀ᶠ q in 𝓝[<] (1 : ℝ≥0∞), (a : ℝ≥0∞) < cost v q N ∅ :=
    (cont.continuousWithinAt : ContinuousWithinAt (fun z => cost v z N ∅) (Iio (1:ℝ≥0∞)) 1).eventually
      (lt_mem_nhds larger)
  obtain ⟨q,b,d⟩ := (ev.and (show ∀ᶠ q : ℝ≥0∞ in 𝓝[<] 1, q ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one)).exists
  have L : ∑ i ∈ Finset.range a, q^i ≤ (a : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range a, (1:ℝ≥0∞) := Finset.sum_le_sum fun i _ => pow_le_one' d.2.le i
      _ = _ := by simp
  have geo (m : ℕ) : q^m + (1-q) * (∑ i ∈ Finset.range m, q^i) = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,mul_add,pow_succ,add_comm ((1-q) * _),← add_assoc,
        mul_comm (1-q),← mul_add,add_comm q,tsub_add_cancel_of_le d.2.le,mul_one,ih]
  refine ⟨q,N,d.1,d.2,?_⟩
  by_contra! H
  have lt := ENNReal.mul_lt_mul_right (tsub_pos_of_lt d.2).ne'
    (ne_of_lt ((tsub_le_self : (1:ℝ≥0∞)-q ≤ 1).trans_lt ENNReal.one_lt_top)) (L.trans_lt b)
  have bad := (add_le_add_left H ((1-q) * (∑ i ∈ Finset.range a, q^i))).trans_lt
    ((ENNReal.add_lt_add_iff_left (a := discount v q N ∅)
      (ne_of_lt ((le_self_add.trans (account V d.2.le N ∅).le).trans_lt ENNReal.one_lt_top))).mpr lt)
  rw [geo,account V d.2.le] at bad
  exact lt_irrefl _ bad

end
end TurmiteLean.Redraw.Probability.Home
