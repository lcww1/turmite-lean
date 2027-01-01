import Escape
import Home
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {v : Word}

/-- A finite subinvariant mass. -/
def Stable (v : Word) (a : Mask → ℝ≥0∞) :=
  (∑' x, a x) ≤ 1 ∧ ∀ y, (∑' x, a x * kernel v x y) ≤ a y

theorem pinpoint {α : Type} {f g : α → ℝ≥0∞}
    (d : ∀ i, f i ≤ g i) (fin : (∑' i, g i) ≠ ∞)
    (e : (∑' i, f i) = ∑' i, g i) (i : α) : f i = g i := by
  by_contra bad
  exact (ENNReal.tsum_lt_tsum (e.symm ▸ fin) d (lt_of_le_of_ne (d i) bad)).ne e

theorem exact_flow (V : Both v) {a : Mask → ℝ≥0∞} (h : Stable v a) (y : Mask) :
    (∑' x, a x * kernel v x y) = a y := by
  have total : (∑' y, ∑' x, a x * kernel v x y) = ∑' x, a x := by
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, rows V, mul_one]
  exact pinpoint h.2 (ne_top_of_le_ne_top ENNReal.one_ne_top h.1) total y

theorem equal_edge (V : Both v) {a : Mask → ℝ≥0∞} (h : Stable v a)
    {x y : Mask} (edge : kernel v x y ≠ 0) (u : weight v x ≠ 0)
    {c : ℝ≥0∞} (eq : a x = c * weight v x) :
    a y = c * weight v y := by
  let b := fun z => min (a z) (c * weight v z)
  have hb : Stable v b := by
    refine ⟨(ENNReal.tsum_le_tsum fun z => min_le_left _ _).trans h.1,fun z => le_min ?_ ?_⟩
    · exact (ENNReal.tsum_le_tsum fun i => mul_le_mul_left (min_le_left _ _) _).trans (h.2 z)
    · calc
        _ ≤ ∑' i, c * (weight v i * kernel v i z) := ENNReal.tsum_le_tsum fun i => by
          rw [← mul_assoc]
          exact mul_le_mul_left (min_le_right _ _) _
        _ = _ := by rw [ENNReal.tsum_mul_left,invariant V]
  have bx : b x = a x := by simp [b,eq]
  have by' : b y = a y := by
    have e := exact_flow V hb x
    rw [bx,← exact_flow V h x] at e
    have py : kernel v y x ≠ 0 := by
      have k := mul_ne_zero u edge
      rw [balance] at k
      exact right_ne_zero_of_mul k
    have fy : kernel v y x ≠ ∞ := by rw [← atom V];exact measure_ne_top _ _
    have fin : (∑' i, a i * kernel v i x) ≠ ∞ := by
      rw [exact_flow V h]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := a) x).trans h.1)
    apply (ENNReal.mul_left_inj py fy).mp
    exact pinpoint (f := fun i => b i * kernel v i x)
      (g := fun i => a i * kernel v i x) (fun i => mul_le_mul_left (min_le_left _ _) _) fin e y
  have rt : b y = c * weight v y := by
    have e := exact_flow V hb x
    rw [bx,eq,← invariant V x,← ENNReal.tsum_mul_left] at e
    have fin : (∑' i, c * (weight v i * kernel v i x)) ≠ ∞ := by
      rw [← e,exact_flow V hb]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := b) x).trans hb.1)
    have d := (pinpoint (f := fun i => b i * kernel v i x)
      (g := fun i => c * (weight v i * kernel v i x)) (fun i => by
        rw [← mul_assoc];exact mul_le_mul_left (min_le_right _ _) _) fin e y)
    have py : kernel v y x ≠ 0 := by
      have k := mul_ne_zero u edge
      rw [balance] at k
      exact right_ne_zero_of_mul k
    rw [← mul_assoc] at d
    exact (ENNReal.mul_left_inj py (by rw [← atom V];exact measure_ne_top _ _)).mp d
  exact by'.symm.trans rt

end
end TurmiteLean.Redraw.Probability.Locks
