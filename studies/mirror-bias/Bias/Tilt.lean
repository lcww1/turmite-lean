import Bias.Extend
import Bias.Stack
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


def signed (r z : Rotor) : ℝ := if z = r then 1 else -1

theorem integrateTurn (v : Word) (c : Cell) (Y : Rotor → ℝ) :
    (∫ f : Tiles, Y (f c) ∂plane v) =
      chance v .right * Y .right + chance v .left * Y .left := by
  let S (z : Rotor) := {f : Tiles | f c = z}
  have m (z) : MeasurableSet (S z) :=
    (measurable_pi_apply (X:=fun _ : Cell => Rotor) c) (measurableSet_singleton z)
  have p (z) : (plane v).real (S z) = chance v z := by
    have q := measurePreserving_eval_infinitePi (fun _ : Cell => mass v) c
    exact congrArg ENNReal.toReal (q.measure_preimage (measurableSet_singleton z).nullMeasurableSet)
  let I (z) := (S z).indicator (fun _ => Y z)
  have e (f : Tiles) : Y (f c) = I .right f + I .left f := by
    cases h : f c <;>simp [I,S,h]
  have i (z) : Integrable (I z) (plane v) := (integrable_const _).indicator (m z)
  simp_rw [e]
  rw [integral_add (i _) (i _)]
  unfold I
  rw [integral_indicator_const _ (m _),integral_indicator_const _ (m _),p,p]
  rfl

theorem tiltExists {d : ℝ} {r l : Rotor} (ne : r ≠ l)
    (dr : chance v r - chance v l = d) (hd : 0 < d) :
    ∃ (Y : Rotor → ℝ) (B : ℝ), 1 ≤ B ∧ (∀ z, Y z ∈ Icc (0:ℝ) B) ∧
      (∀ c, (∫ g : Tiles, Y (g c) ∂plane v) = 1) ∧
      ∀ z, Real.exp (d/64 * (d-2*signed r z)) ≤ Y z := by
  let X := fun z => Real.exp (d/64 * (d-2*signed r z))
  let a := chance v r * X r + chance v l * X l
  have w := bothWeights ne v
  have h : a ≤ 1 := by
    have t := (oneDraw (ch01 v r).1 (ch01 v l).1 w dr hd).trans
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg d]))
    simpa [a,X,signed,Ne.symm ne,sub_neg_eq_add] using t
  let Y := fun z => X z + (1-a)
  have p (z) : X z ≤ Y z := le_add_of_nonneg_right (by linarith)
  refine ⟨Y,max 1 (max (Y .left) (Y .right)),le_max_left _ _,?_,?_,p⟩
  · intro z
    refine ⟨(Real.exp_pos _).le.trans (p z),le_trans ?_ (le_max_right _ _)⟩
    cases z <;> first | exact le_max_left _ _ | exact le_max_right _ _
  intro c
  rw [integrateTurn]
  have eq : chance v r * Y r + chance v l * Y l = 1 := by
    unfold Y
    have t := congrArg (fun u => u*(1-a)) w
    unfold a at *
    linarith only [t]
  cases r <;> cases l <;> first | contradiction | exact eq | rwa [add_comm]

def receipt (r : Rotor) (d : ℝ) (S : Finset Cell) (x : Mask) (f : Tiles) :=
  ∑ c ∈ S, if freshHit x c f then d-2*signed r (f c) else 0

theorem coverReceipt {Y : Rotor → ℝ} {r : Rotor} {d : ℝ}
    (h : ∀ z, Real.exp (d/64*(d-2*signed r z)) ≤ Y z)
    (S : Finset Cell) (x : Mask) (f : Tiles) :
    Real.exp (d/64 * receipt r d S x f) ≤ gain Y x S ∅ f := by
  unfold receipt gain
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro c _
  by_cases b : freshHit x c f
  · simpa [b,multiplier] using h (f c)
  simp [b,multiplier]

theorem receiptM (r : Rotor) (d : ℝ) (S : Finset Cell) (x : Mask) :
    Measurable (receipt r d S x) := by
  unfold receipt
  refine Finset.measurable_fun_sum _ fun c _ => Measurable.ite (freshM x c) ?_ measurable_const
  exact (Measurable.of_discrete (f:=fun z => d-2*signed r z)).comp
    (measurable_pi_apply (X:=fun _ : Cell => Rotor) c)

end
end TurmiteLean.Redraw.Probability.Bias
