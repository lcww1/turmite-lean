import Bias.Sparse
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

/-- Split the transition at an arbitrary intermediate date. -/
theorem splitLaw (V : Both v) (m n : ℕ) (x y : Mask) :
    Home.law V (hereAt (m+n) x y) =
      ∑' z, Home.law V (hereAt m x z) * Home.law V (hereAt n z y) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add,tsum_eq_single x]
    · simp [hereAt,Escape.state]
    · intro z h; simp [hereAt,Escape.state,Ne.symm h]
  | succ m ih =>
    rw [Nat.succ_add,here_law]
    simp_rw [ih,← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => by rw [here_law,← ENNReal.tsum_mul_right];simp_rw [mul_assoc]

def back (V : Both v) (n : ℕ) (z : Mask) := (Home.law V (hereAt n z ∅)).toReal
def returns (V : Both v) (n : ℕ) := back V (n+n) ∅

theorem forward (V : Both v) (n : ℕ) (z : Mask) :
    (Home.law V (hereAt n ∅ z)).toReal = (weight v z).toReal * back V n z := by
  have t := backwards_balance V n ∅ z
  rw [weight_free,one_mul] at t
  rw [t,ENNReal.toReal_mul];rfl

theorem bridgeSum (V : Both v) (m n : ℕ) (s : Finset Mask) :
    ∑ z ∈ s, (weight v z).toReal * back V m z * back V n z ≤ back V (m+n) ∅ := by
  simp_rw [← forward]
  unfold back
  rw [splitLaw V m n]
  simp_rw [← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  apply ENNReal.toReal_mono _ (ENNReal.sum_le_tsum _)
  rw [← splitLaw V m n]
  exact measure_ne_top _ _

theorem convexReturn (V : Both v) (n : ℕ) :
    2 * returns V (n+1) ≤ returns V n + returns V (n+2) := by
  have h : ∀ s : Finset Mask, 2 * (∑ z ∈ s, (weight v z).toReal * back V n z * back V (n+2) z)
      ≤ returns V n + returns V (n+2) := by
    intro s
    refine le_trans ?_ (add_le_add (bridgeSum V n n s) (bridgeSum V (n+2) (n+2) s))
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_nonneg (show 0 ≤ (weight v i).toReal from ENNReal.toReal_nonneg)
        (sq_nonneg (back V n i - back V (n+2) i))]
  have eq := splitLaw V n (n+2) ∅ ∅
  have f := ENNReal.hasSum_toReal (eq ▸ measure_ne_top (Home.law V) (hereAt (n+(n+2)) ∅ ∅) :
    ∑' z, Home.law V (hereAt n ∅ z) * Home.law V (hereAt (n+2) z ∅) ≠ ∞)
  rw [← ENNReal.tsum_toReal_eq (f:=fun z => Home.law V (hereAt n ∅ z) * Home.law V (hereAt (n+2) z ∅)) (fun i => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),← eq] at f
  simp_rw [ENNReal.toReal_mul,forward V n] at f
  change Tendsto (fun s : Finset Mask => ∑ z ∈ s, (weight v z).toReal * back V n z * back V (n+2) z) atTop (𝓝 (back V (n+(n+2)) ∅)) at f
  rw [returns,show n+1+(n+1) = n+(n+2) by omega]
  exact le_of_tendsto (Filter.Tendsto.const_mul 2 f) (Eventually.of_forall h)

theorem decreasing (V : Both v) : Antitone (returns V) := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_contra! h
  let d := returns V (n+1) - returns V n
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  have p (i : ℕ) : i*d ≤ returns V (n+i) ∧ d ≤ returns V (n+i+1) - returns V (n+i) := by
    induction i with
    | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; exact ⟨ENNReal.toReal_nonneg,le_rfl⟩
    | succ i ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      constructor <;>linarith [ih.1,ih.2,convexReturn V (n+i)]
  have b : returns V (n+k) ≤ 1 := measureReal_le_one
  exact (not_lt_of_ge ((p k).1.trans b)) ((div_lt_iff₀ (by unfold d;linarith : 0 < d)).mp hk)

end
end TurmiteLean.Redraw.Probability.Bias
