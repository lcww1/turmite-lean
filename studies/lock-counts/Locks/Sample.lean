import Locks.Smooth
import Locks.Thin
import Locks.Deviation
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

def predict (V : Both v) (f : Mask → Mask → ℝ) (x : Mask) := P V (f x) x
def pay (w : Home.Stream) (n : ℕ) (f : Mask → Mask → ℝ) :=
  ∑ i ∈ Finset.range n, f (atLap w i) (atLap w (i+1))
def tally (w : Home.Stream) (n : ℕ) (g : Mask → ℝ) :=
  ∑ i ∈ Finset.range n, g (atLap w i)
def empirical (w : Home.Stream) (n : ℕ) : Stat := fun g => tally w n g / n

theorem noise_sum (d : Mask → Mask → ℝ) (n : ℕ) (x : Mask) (w : Home.Stream) :
    noise d n x w = ∑ i ∈ Finset.range n, d (Escape.state i x w) (Escape.state (i+1) x w) := by
  induction n generalizing x w with
  | zero => simp [noise]
  | succ n ih =>
    rw [noise,ih,Finset.sum_range_succ',add_comm]
    rfl

theorem forecasts (V : Both v) {f : Mask → Mask → ℝ} (h : ∀ x, UnitF (f x)) :
    ∀ᵐ w ∂Home.law V, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      tally w n (predict V f) < pay w n f + ε * n := by
  let d := fun x y => predict V f x - f x y
  have b (x y) : |d x y| ≤ 1 := by
    obtain ⟨a,c⟩ := upP V (h x) x
    obtain ⟨i,j⟩ := h x y
    unfold d predict
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have z (x) : P V (d x) x = 0 := by
    unfold d P
    rw [integral_sub (integrable_const _) (integr (h x))]
    simp [predict,P]
  filter_upwards [small_noise V b z ∅] with w hw
  intro ε e
  filter_upwards [hw ε e] with n hn
  simp only [noise_sum,location,d,Finset.sum_sub_distrib] at hn
  exact (sub_lt_iff_lt_add'.mp hn)

theorem sampleFair {w} (hw : Legal v w) {n : ℕ} (hn : 0 < n) : Fair v (empirical w n) := by
  have p : (0:ℝ) < n := by positivity
  constructor
  · intro f h
    unfold empirical tally
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (h _).1) p.le,
      (div_le_iff₀ p).mpr ((Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
        (h (atLap w i)).2).trans (by simp))⟩
  intro α s f a g h b c _ _ _ le
  unfold empirical tally
  simp only [← mul_div_assoc,← Finset.sum_div,← add_div]
  apply div_le_div_of_nonneg_right _ p.le
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => le _ (legal_key hw _)

theorem bank (V : Both v) {f : Mask → ℝ} (h : UnitF f) :
    ∀ᵐ w ∂Home.law V, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      empirical w n (P V f) ≤ empirical w n f + ε := by
  filter_upwards [forecasts V (f := fun _ => f) (fun _ => h)] with w hw
  intro ε e
  filter_upwards [hw (ε/2) (by linarith),eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2/ε))] with n u p b
  have eq : pay w n (fun _ => f) + f (atLap w 0) =
      tally w n f + f (atLap w n) :=
    (Finset.sum_range_succ' (fun i => f (atLap w i)) n).symm.trans (Finset.sum_range_succ _ _)
  have i : (0:ℝ) < n := by positivity
  rw [div_lt_iff₀ e] at b
  unfold empirical
  rw [div_le_iff₀ i,add_mul,div_mul_cancel₀ _ i.ne']
  change tally w n (P V f) < _ at u
  linarith [(h (atLap w 0)).1,(h (atLap w n)).2]

theorem density_start (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ k, Tendsto (fun n => empirical w n (few ∅ k)) atTop (𝓝 0) := by
  have a : ∀ᵐ w ∂Home.law V, ∀ x D, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      empirical w n (P V (cp x D)) ≤ empirical w n (cp x D) + ε :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun D => bank V (cp01 x D)
  filter_upwards [a,allowed V] with w b h
  exact disappear V (empirical w) ((eventually_gt_atTop 0).mono fun _ p => sampleFair h p) b

/-- Pathwise density using the ending masks of the first n laps. -/
theorem in_density (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ k : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
        if (atLap w (i+1)).card ≤ k then (1:ℝ) else 0) / n) atTop (𝓝 0) := by
  filter_upwards [density_start V] with w h
  intro k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h k)
  · intro n;positivity
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f := few ∅ k
  have eq : (∑ i ∈ Finset.range n, f (atLap w (i+1))) + f (atLap w 0) =
      tally w n f + f (atLap w n) :=
    (Finset.sum_range_succ' (fun i => f (atLap w i)) n).symm.trans (Finset.sum_range_succ _ _)
  have z : f (atLap w 0) = 1 := by simp [f,few,atLap]
  have l : (∑ i ∈ Finset.range n, f (atLap w (i+1))) ≤ tally w n f := by
    linarith [(few01 ∅ k (atLap w n)).2]
  simpa only [f,few,Finset.empty_subset,true_and,Finset.card_empty,zero_add] using l

end
end TurmiteLean.Redraw.Probability.Locks
