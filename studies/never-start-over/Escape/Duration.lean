import Escape.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

/-- First positive hit on lap n + 1. -/
def firstAt (x : Mask) (n : ℕ) : Set Home.Stream :=
  {w | Home.visits n x w = 0} \ {w | Home.visits (n+1) x w = 0}

def after (v : Word) (n : ℕ) := avg v (hit v n)
def ever (v : Word) (x : Mask) := ∑' i, hit v (i+1) x

theorem step_hit (v : Word) (n : ℕ) : hit v (n+1) = kill (after v n) := rfl

theorem part (V : Both v) (n : ℕ) (x : Mask) :
    after v n x + tail v (n+1) x = tail v n x := by
  cases n with
  | zero =>
    change avg v (hit v 0) x + advance v (tail v 0) x = 1
    rw [avg,advance,← ENNReal.tsum_add,← rows V x]
    apply tsum_congr
    intro y
    by_cases h : y=∅ <;> simp [hit,tail,kill,h]
  | succ n =>
    rw [after,avg,tail,advance,← ENNReal.tsum_add,tail,advance]
    apply tsum_congr
    intro y
    rw [← mul_add]
    by_cases e : y = ∅
    · simp [hit,kill,e]
    · rw [step_hit]
      simp only [kill,ite_eq_right e]
      have d := split_pot V (n+1) y
      have b := split_pot V n y
      rw [pot,Finset.sum_range_succ,← pot,step_hit] at d
      simp only [kill,ite_eq_right e,add_assoc] at d b
      change kernel v x y * (after v n y + tail v (n+1) y) = _
      rw [show after v n y + tail v (n+1) y = tail v n y from
        (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (pot_le V n y))).mp
          (d.trans b.symm)]

theorem first_mass (V : Both v) (x : Mask) (n : ℕ) :
    Home.law V (firstAt x n) = after v n x := by
  have sub : {w | Home.visits (n+1) x w = 0} ⊆ {w | Home.visits n x w = 0} :=
    fun w a => Nat.eq_zero_of_le_zero ((visits_mono x w (Nat.le_succ n)).trans (le_of_eq a))
  apply (ENNReal.add_left_inj (measure_ne_top (Home.law V) {w | Home.visits (n+1) x w = 0})).mp
  rw [firstAt,measure_sdiff sub (count_meas _ x (fun i => i=0)).nullMeasurableSet
    (measure_ne_top _ _),tsub_add_cancel_of_le (measure_mono sub),survival V,survival V,part V]

theorem cover (x : Mask) : reaches x 1 = ⋃ n, firstAt x n := by
  ext w
  constructor
  · intro a
    obtain ⟨n,h⟩ := mem_iUnion.mp a
    change 1 ≤ Home.visits n x w at h
    induction n with
    | zero => simp [Home.visits] at h
    | succ n ih =>
      by_cases z : Home.visits n x w = 0
      · exact mem_iUnion.mpr ⟨n,z,show Home.visits (n+1) x w ≠ 0 by omega⟩
      exact ih (by omega)
  · intro a
    obtain ⟨n,_,h⟩ := mem_iUnion.mp a
    change Home.visits (n+1) x w ≠ 0 at h
    exact mem_iUnion.mpr ⟨n+1,show 1 ≤ Home.visits (n+1) x w by omega⟩

theorem reach_prob (V : Both v) (x : Mask) :
    Home.law V (reaches x 1) = ∑' n, after v n x := by
  have h (i j : ℕ) (l : i<j) : Disjoint (firstAt x i) (firstAt x j) := by
    refine disjoint_left.mpr fun w u t => u.2 ?_
    exact Nat.eq_zero_of_le_zero ((visits_mono x w l).trans (le_of_eq t.1))
  have d : Pairwise (Function.onFun Disjoint (firstAt x)) :=
    fun i j t => (lt_or_gt_of_ne t).elim (h i j) (fun a => (h j i a).symm)
  have m (n : ℕ) : MeasurableSet (firstAt x n) :=
    (count_meas n x (fun i => i=0)).diff (count_meas (n+1) x (fun i => i=0))
  rw [cover,measure_iUnion d m,tsum_congr (first_mass V x)]

theorem ever_eq (V : Both v) (x : Mask) :
    ever v x = kill (fun y => Home.law V (reaches y 1)) x := by
  by_cases e : x=∅
  · simp [ever,step_hit,kill,e]
  · simp only [ever,step_hit,kill,ite_eq_right e,reach_prob V]

end
end TurmiteLean.Redraw.Probability.Escape
