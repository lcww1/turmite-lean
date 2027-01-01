import Bias.Iteration
import Bias.SeedBound
import Bias.FarCorner
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- With the static connection estimate, the weights required for
the exterior proof are the actual accumulated corner weights. -/
theorem explorationOfTwoPoint (V : Both v) {s : Rotor} (t : TwoPoint v s) : Exploration v := by
  obtain ⟨L,M,l,m,c⟩ := exponentialMoment t
  intro q
  obtain ⟨B,b,a⟩ := seedBound s q l
  refine ⟨B,M,L,b,m,l,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro i hi
  let A := baseCorners s i
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have h : Stored s i ∅ A := ⟨Finset.Subset.refl _,by simp⟩
  refine ⟨fun j w => worth L (footprint s j ∅ A w),?_,?_,?_,?_,?_⟩
  · simpa [footprint,departures] using a n hn i hi
  · exact fun j _ => weightStep V l m c j k h
  · exact Eventually.of_forall fun w => worthPos l _
  · exact fun j _ => weightIntegrable V l m c j k h
  · intro R
    filter_upwards [farWeight V s A l (2^n)] with w u
    exact fun t => (pow_le_pow_right₀ l.le (Nat.sub_le R 1)).trans (u R t)

/-- All dynamic inputs to the upper inclusion have been discharged. -/
theorem rangeFromTwoPoint (V : Both v) {r s : Rotor} (ne : r ≠ s)
    (bias : chance v s < chance v r) (t : TwoPoint v s) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) :=
  rangeFromExploration V ne bias (explorationOfTwoPoint V t)

end
end TurmiteLean.Redraw.Probability.Bias
