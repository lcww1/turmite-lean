import Phase.Growth
import Phase.Duration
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


/-- Accumulated growth above the permitted factor d. -/
def surplus (s : Rotor) (d : ℕ) : ℕ → Mask → Patch → Weather → ℕ
  | 0,_,_,_ => 0
  | k+1,X,A,w => over s d X A (w 0) +
      surplus s d k (advance X (w 0)) (addArc s A (board X (w 0))) (rest w)

theorem surplusM (s d k X A) : Measurable (surplus s d k X A) := by
  induction k generalizing X A with
  | zero => exact measurable_const
  | succ k ih =>
    have m : Measurable (fun p : (Mask × Patch) × Weather =>
        surplus s d k p.1.1 p.1.2 p.2) := measurable_from_prod_countable_right fun p => ih p.1 p.2
    exact ((overM s d X A).comp (measurable_pi_apply 0)).add
      (m.comp ((((advanceM X).comp (measurable_pi_apply 0)).prodMk
        ((updateM s A X).comp (measurable_pi_apply 0))).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (i+1))))

theorem accumulate (V : Both v) {d : ℕ} (l : 1 < t)
    (u : ∀ X A, AnyKey v X → Stored s 0 X A →
      (∫⁻ g, ENNReal.ofReal (t ^ over s d X A g) ∂plane v) ≤ 2)
    (k : ℕ) {X : Mask} (m : AnyKey v X) (h : Stored s 0 X A) :
    (∫⁻ w, ENNReal.ofReal (t ^ surplus s d k X A w) ∂weather v) ≤ 2^k := by
  induction k generalizing X A with
  | zero => simp [surplus]
  | succ k ih =>
    let D := fun p : (Mask × Patch) × Weather => surplus s d k p.1.1 p.1.2 p.2
    let F := fun z : Tiles × Weather => ENNReal.ofReal (t ^ over s d X A z.1) *
        ENNReal.ofReal (t ^ D ((advance X z.1,addArc s A (board X z.1)),z.2))
    have md : Measurable D :=
      measurable_from_prod_countable_right fun p => surplusM _ _ _ p.1 p.2
    have powM := measurable_of_countable (fun j : ℕ => ENNReal.ofReal (t ^ j))
    have mf : Measurable F := (powM.comp ((overM s d X A).comp measurable_fst)).mul
      (powM.comp (md.comp ((((advanceM X).prodMk (updateM s A X)).comp measurable_fst).prodMk
        measurable_snd)))
    have eq (w : Weather) : ENNReal.ofReal (t ^ surplus s d (k+1) X A w) = F (w 0,rest w) := by
      dsimp [surplus,F,D]
      rw [pow_add,ENNReal.ofReal_mul (pow_nonneg (by linarith : 0 ≤ t) _)]
    simp_rw [eq]
    rw [(weatherSplit v).lintegral_comp mf,lintegral_prod F mf.aemeasurable]
    calc
      _ ≤ ∫⁻ g, ENNReal.ofReal (t ^ over s d X A g) * 2^k ∂plane v := by
        apply lintegral_mono_ae
        filter_upwards [(actualLap V m).2] with g e
        dsimp only [F,D]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (ih e.2 (remember h e.1)) _
      _ ≤ _ := by
        rw [lintegral_mul_const' _ _ (by finiteness),pow_succ']
        exact mul_le_mul_left (u X A m h) _

theorem elapsedBound (s : Rotor) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (X : Mask) (A : Patch) (w : Weather) :
    elapsed k X w ≤ 8*k*d^k*(A.card + surplus s d k X A w) := by
  induction k generalizing X A w with
  | zero => simp [elapsed]
  | succ k ih =>
    let B := addArc s A (board X (w 0))
    let J := surplus s d k (advance X (w 0)) B (rest w)
    let N := A.card + surplus s d (k+1) X A w
    have v : B.card + J ≤ d*N := by
      change B.card + J ≤ d*(A.card + (B.card - d*A.card + J))
      rw [Nat.mul_add]
      have := Nat.le_mul_of_pos_left (B.card - d*A.card + J) hd
      omega
    have m : (arcCorners s (board X (w 0))).card ≤ B.card :=
      Finset.card_le_card Finset.subset_union_right
    have i := spanSize s (board X (w 0))
    have q : d*N ≤ d^k * (d*N) := Nat.le_mul_of_pos_left _ (by positivity)
    have first : 2*spanOf (board X (w 0)) ≤ 8*(d^k*(d*N)) := by omega
    have next := (ih (advance X (w 0)) B (rest w)).trans (Nat.mul_le_mul_left _ v)
    rw [elapsed]
    refine (Nat.add_le_add first next).trans_eq ?_
    unfold N;ring

end
end TurmiteLean.Redraw.Probability.Phase
