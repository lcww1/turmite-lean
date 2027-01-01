import Bias.Explored
import Bias.OpenPaths
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- The range theorem for strong bias, with no percolation hypothesis. -/
theorem rangeStrongBias (V : Both v) {s : Rotor}
    (low : 25*chance v s^3 < 1) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) := by
  obtain ⟨r,ne⟩ : ∃ r : Rotor, r ≠ s := by
    cases s
    · exact ⟨.right,by decide⟩
    · exact ⟨.left,by decide⟩
  refine rangeFromTwoPoint V ne ?_ (twoPointSmall low)
  by_contra! h
  have u : (1:ℝ)/2 ≤ chance v s := by linarith [bothWeights ne v]
  linarith [pow_le_pow_left₀ (by norm_num) u 3]

theorem rangeThird (V : Both v) {s : Rotor}
    (low : chance v s ≤ 1/3) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) := by
  apply rangeStrongBias V (s:=s)
  linarith [pow_le_pow_left₀ (ch01 v s).1 low 3]

end
end TurmiteLean.Redraw.Probability.Bias
