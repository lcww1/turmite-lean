import Bias.Half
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

theorem noiseMean (V : Both v) {d : Mask → Mask → ℝ} (b : ∀ x y, |d x y| ≤ 1)
    (zero : ∀ x, P V (d x) x = 0) (n : ℕ) (x : Mask) :
    (∫ w, noise d n x w ∂Home.law V) = 0 := by
  induction n generalizing x with
  | zero => simp [noise]
  | succ n ih =>
    let g := fun y w => d x y + noise d n y w
    have gm (y) : Measurable (g y) := measurable_const.add (noise_meas _ _ _)
    have gb (y w) : |g y w| ≤ 1+n :=
      (abs_add_le _ _).trans (add_le_add (b _ _) (noise_bound b n _ _))
    rw [show noise d (n+1) x = fun w => g (w 0 x) (skip w) from rfl,step_int V x g gm gb]
    have e (y) : (∫ w, g y w ∂Home.law V) = d x y := by
      unfold g
      rw [integral_add (integrable_const _) (real_int (noise_meas _ _ _) (noise_bound b n y)),ih]
      simp
    simp_rw [e]
    exact zero x

theorem unbiased (V : Both v) {f : Mask → Mask → ℝ} (h : ∀ x, UnitF (f x)) (n : ℕ) :
    let D := fun w => Locks.tally w n (predict V f) - pay w n f
    Integrable D (Home.law V) ∧ (∫ w, D w ∂Home.law V) = 0 := by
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
  have eq : (fun w => Locks.tally w n (predict V f) - pay w n f) = noise d n ∅ := by
    funext w
    simp only [noise_sum,location,d,Finset.sum_sub_distrib,pay,Locks.tally]
  dsimp only
  rw [eq]
  exact ⟨real_int (noise_meas _ _ _) (noise_bound b n ∅),noiseMean V b z n ∅⟩

theorem halfMean (V : Both v) (B : Balanced v) (m : ℕ) :
    (m:ℝ) ≤ ∫ w, pay w (2*m) short ∂Home.law V := by
  obtain ⟨a,i⟩ := unbiased V sh01 (2*m)
  obtain ⟨b,j⟩ := unbiased V (credit01 V) (2*m)
  obtain ⟨c,k⟩ := unbiased V levy01 (2*m)
  have f : Integrable (fun w => pay w (2*m) short) (Home.law V) := by
    rw [show (fun w => pay w (2*m) short) = noise short (2*m) ∅ by
      funext w;simp only [noise_sum,location,pay]]
    exact real_int (noise_meas _ _ _) (noise_bound (fun x y => small (sh01 x) y) _ _)
  have t := integral_mono_ae (integrable_const (μ:=Home.law V) (m:ℝ))
    (((f.add a).add b).add (c.div_const 2)) (by
      filter_upwards [allowed V] with w hw
      simp only [Pi.add_apply]
      linarith only [halfLedger V B hw m,(free01 (atLap w (2*m))).2])
  rw [integral_add' ((f.add a).add b) (c.div_const 2),integral_add' (f.add a) b,
    integral_add' f a,integral_div,i,j,k] at t
  simpa using t

end
end TurmiteLean.Redraw.Probability.Bias
