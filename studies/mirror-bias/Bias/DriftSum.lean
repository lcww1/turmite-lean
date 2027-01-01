import Bias.Tilt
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


def receipts (r : Rotor) (d : ℝ) (S : Finset Cell) : ℕ → Mask → Weather → ℝ
  | 0,_,_ => 0
  | n+1,x,w => receipt r d S x (w 0) + receipts r d S n (advance x (w 0)) (rest w)

theorem lapCost {r : Rotor} {d : ℝ} {B : ℝ} {Y : Rotor → ℝ}
    (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (fair : ∀ c, (∫ g : Tiles, Y (g c) ∂plane v) = 1)
    (h : ∀ z, Real.exp (d/64*(d-2*signed r z)) ≤ Y z)
    (S : Finset Cell) (x : Mask) :
    (∫ g, Real.exp (d/64*receipt r d S x g) ∂plane v) ≤ 1 := by
  have m := ((measurable_const (a:=d/64)).mul (receiptM r d S x)).exp
  have i := real_int (μ:=plane v) m (fun f => (abs_of_pos (Real.exp_pos _)).trans_le
    ((coverReceipt h S x f).trans (gainB b bd x S ∅ f).2))
  exact (integral_mono i (gainInt b bd x S ∅) (coverReceipt h S x)).trans
    (fullGain b bd fair x S).le

theorem receiptsM (r : Rotor) (d : ℝ) (S : Finset Cell) (n : ℕ) (x : Mask) :
    Measurable (receipts r d S n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have m : Measurable (fun z : Mask × Weather => receipts r d S n z.1 z.2) :=
      measurable_from_prod_countable_right ih
    exact ((receiptM r d S x).comp (measurable_pi_apply 0)).add
      (m.comp (((advanceM x).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (i+1))))

theorem receiptsBound {r : Rotor} {d : ℝ} {B : ℝ} {Y : Rotor → ℝ}
    (b : 1 ≤ B) (bd : ∀ z, Y z ∈ Icc (0:ℝ) B)
    (h : ∀ z, Real.exp (d/64*(d-2*signed r z)) ≤ Y z)
    (S : Finset Cell) (n : ℕ) (x : Mask) (w : Weather) :
    Real.exp (d/64 * receipts r d S n x w) ≤ (B^S.card)^n := by
  induction n generalizing x w with
  | zero => simp [receipts]
  | succ n ih =>
    rw [receipts,mul_add,Real.exp_add,pow_succ']
    exact mul_le_mul ((coverReceipt h S x (w 0)).trans (gainB b bd x S ∅ (w 0)).2)
      (ih _ _) (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans b) _)

theorem ringMGF {r l : Rotor} {d : ℝ} (ne : r ≠ l)
    (dr : chance v r - chance v l = d) (hd : 0 < d)
    (S : Finset Cell) (n : ℕ) (x : Mask) :
    Integrable (fun w => Real.exp (d/64 * receipts r d S n x w)) (weather v) ∧
    (∫ w, Real.exp (d/64 * receipts r d S n x w) ∂weather v) ≤ 1 := by
  obtain ⟨Y,B,b,bd,fair,h⟩ := tiltExists ne dr hd
  have int (n : ℕ) (x : Mask) : Integrable (fun w => Real.exp (d/64 * receipts r d S n x w))
      (weather v) := real_int (((measurable_const (a:=d/64)).mul (receiptsM r d S n x)).exp)
        (fun w => (abs_of_pos (Real.exp_pos _)).trans_le (receiptsBound b bd h S n x w))
  refine ⟨int n x,?_⟩
  induction n generalizing x with
  | zero => simp [receipts]
  | succ n ih =>
    let F := fun p : Tiles × Weather => Real.exp (d/64 * (receipt r d S x p.1 +
      receipts r d S n (advance x p.1) p.2))
    have m : Measurable (fun p : Mask × Weather => receipts r d S n p.1 p.2) :=
      measurable_from_prod_countable_right (receiptsM r d S n)
    have mf : Measurable F := (measurable_const.mul
      (((receiptM r d S x).comp measurable_fst).add
        (m.comp (((advanceM x).comp measurable_fst).prodMk measurable_snd)))).exp
    have p := weatherSplit v
    have i : Integrable F ((plane v).prod (weather v)) :=
      (p.integrable_comp mf.aestronglyMeasurable).mp (int (n+1) x)
    have e := integral_map p.measurable.aemeasurable
      (mf.aestronglyMeasurable (μ := (weather v).map (fun w : Weather => (w 0,rest w))))
    rw [p.map_eq,integral_prod _ i] at e
    change (∫ w : Weather, F (w 0,rest w) ∂weather v) ≤ 1
    rw [← e]
    refine (integral_mono i.integral_prod_left (gainInt b bd x S ∅) ?_).trans
      (fullGain b bd fair x S).le
    intro g
    unfold F
    simp only [mul_add,Real.exp_add,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le).trans
      (by rw [mul_one];exact coverReceipt h S x g)

end
end TurmiteLean.Redraw.Probability.Bias
