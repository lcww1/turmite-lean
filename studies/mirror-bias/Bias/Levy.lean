import Bias.Swap
import Bias.Drift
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

def levy (x y : Mask) : ℝ := if (number x : ℤ)%2 = 0 then (1-free y)/2 else free y

theorem levy01 (x : Mask) : UnitF (levy x) := by
  intro y
  have h := free01 y
  unfold levy
  split
  · exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact h

theorem cutRefund (V : Both v) (B : Balanced v) {x} (k : AnyKey v x) (p : OddPort x)
    (o : (number x : ℤ)%2 ≠ 0) :
    1-free x/2 ≤ predict V levy x := by
  rw [predict,show levy x = free by funext y;exact ite_eq_right o]
  by_cases h : (0,0) ∈ x.image Prod.fst
  · have e : free =ᵐ[trans V x] fun _ => 1 := by
      apply ae_iff_of_countable.mpr
      intro y hy
      rw [atom] at hy
      exact ite_eq_right (released k hy h)
    rw [P,integral_congr_ae e];simp [free,h]
  obtain ⟨f,a⟩ := nonempty_of_measure_ne_zero k.1
  rw [free,ite_eq_right h,show (1:ℝ)-1/2 = P V (fun _ => 1/2) x by norm_num [P]]
  refine pairIntegral V a (invertMP B (0,0)) _ _ (by intro;norm_num) free01 ?_
  intro g i j
  have c := cut p h i j (by
    simp [force,weave,invert,h]
    cases g (0,0) <;>decide) (by intro t nt; simp [force,weave,invert,nt])
  rcases c with c|c <;> unfold free <;> rw [ite_eq_right c] <;> split <;> norm_num

theorem levyEven (V : Both v) {x} (e : (number x : ℤ)%2 = 0) :
    predict V levy x = (1-P V free x)/2 := by
  unfold predict levy P
  simp only [ite_eq_left e]
  rw [integral_div,integral_sub (integrable_const _) (integr free01)]
  simp

end
end TurmiteLean.Redraw.Probability.Bias
