import Phase.Biased
import Phase.Landing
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


/-- Index zero denotes the first lap. -/
def lap : ℕ → Mask → Weather → ℕ
  | 0,X,w => 2*spanOf (board X (w 0))
  | k+1,X,w => lap k (advance X (w 0)) (rest w)

theorem lapM (k : ℕ) (X : Mask) : Measurable (lap k X) := by
  induction k generalizing X with
  | zero => exact measurable_const.mul (spanMeas.comp ((boardM X).comp (measurable_pi_apply 0)))
  | succ k ih =>
    have m : Measurable (fun p : Mask × Weather => lap k p.1 p.2) :=
      measurable_from_prod_countable_right fun y => ih y
    exact m.comp (((advanceM X).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (i+1)))

theorem lapLe (k : ℕ) (X : Mask) (w : Weather) : lap k X w ≤ elapsed (k+1) X w := by
  induction k generalizing X w with
  | zero => simp [lap,elapsed]
  | succ k ih =>
    rw [lap,elapsed]
    exact le_add_left (ih _ _)

def expectation (v : Word) (X : Mask) (k : ℕ) := ∫⁻ w, (lap k X w : ℝ≥0∞) ∂weather v

theorem byPlane (v : Word) (X : Mask) :
    expectation v X 0 = ∫⁻ g, ((2*spanOf (board X g) : ℕ) : ℝ≥0∞) ∂plane v := by
  have p : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
  exact p.lintegral_comp ((measurable_of_countable (fun i : ℕ => ((2*i : ℕ) : ℝ≥0∞))).comp
    (spanMeas.comp (boardM X)))

theorem byLap (v : Word) (X : Mask) (k : ℕ) :
    expectation v X (k+1) = ∫⁻ g, expectation v (advance X g) k ∂plane v := by
  let F := fun z : Tiles × Weather => (lap k (advance X z.1) z.2 : ℝ≥0∞)
  have m : Measurable (fun p : Mask × Weather => lap k p.1 p.2) :=
    measurable_from_prod_countable_right fun y => lapM k y
  have mf : Measurable F := (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
    (m.comp (((advanceM X).comp measurable_fst).prodMk measurable_snd))
  exact ((weatherSplit v).lintegral_comp mf).trans (lintegral_prod F mf.aemeasurable)

theorem finiteLap (V : Both v) (a : chance v .right ≠ chance v .left) (k : ℕ) :
    (∃ b : ℝ, 1 < b ∧ (∫⁻ w, ENNReal.ofReal (b ^ lap k ∅ w) ∂weather v) < ∞) ∧
    expectation v ∅ k < ∞ := by
  obtain ⟨b,l,h⟩ := biased V a (k+1)
  have m : (∫⁻ w, ENNReal.ofReal (b ^ lap k ∅ w) ∂weather v) < ∞ :=
    lt_of_le_of_lt (lintegral_mono (fun w => ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ l.le (lapLe k ∅ w)))) h
  refine ⟨⟨b,l,m⟩,?_⟩
  have z : 0 < b-1 := by linarith
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (b-1)⁻¹ * ENNReal.ofReal (b ^ lap k ∅ w) ∂weather v := by
      refine lintegral_mono fun w => ?_
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_inv_mul,le_div_iff₀ z]
      have u := one_add_mul_le_pow (show -2 ≤ b-1 by linarith) (lap k ∅ w)
      rw [show 1 + (b-1) = b by ring] at u
      linarith
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top m

end
end TurmiteLean.Redraw.Probability.Phase
