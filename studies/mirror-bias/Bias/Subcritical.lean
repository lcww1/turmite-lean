import Bias.Perimeter
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- Static two-point decay on either diagonal lattice, for arbitrary
independent identically distributed signs of subcritical frequency. -/
theorem subcriticalDecay (μ : Measure Rotor) [IsProbabilityMeasure μ] (s : Rotor)
    (h : μ.real {s} < 1/2) :
    ∃ C D : ℝ, 0 < C ∧ 1 < D ∧ ∀ x y : Cell,
      (bondLaw μ).real {g | Joined s g x y} ≤ C / D ^ taxicab (y-x) :=
  decayOfDiscount (finiteDiscount measureReal_nonneg h)

theorem twoPointBiased {s : Rotor} (h : chance v s < 1/2) : TwoPoint v s :=
  subcriticalDecay (mass v) s h

/-- Both logarithmic inclusions and the inner visit count, for either
strict bias in the free-start, independent-plane redraw process. -/
theorem rangeAnyBias (V : Both v) {r s : Rotor} (ne : r ≠ s)
    (bias : chance v s < chance v r) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) :=
  rangeFromTwoPoint V ne bias (twoPointBiased (by linarith [bothWeights ne v]))

theorem rangeUnequal (V : Both v) (bias : chance v .right ≠ chance v .left) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) := by
  rcases lt_or_gt_of_ne bias with a | a
  · exact rangeAnyBias V (by decide : Rotor.left ≠ .right) a
  · exact rangeAnyBias V (by decide : Rotor.right ≠ .left) a

end
end TurmiteLean.Redraw.Probability.Bias
