import Rate.Criterion
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}
open scoped CompactlySupported
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]
  {J : Word → Mask → Tiles → K} {M : TestFn → ℝ}

/-- Integrate first over the conditionally fresh field at a fixed mask. -/
def observe (J : Word → Mask → Tiles → K) (f : K → ℝ) : TestFn :=
  fun v y => ∫ g, f (J v y g) ∂plane v

omit [T2Space K] in
theorem observedBound {f : K → ℝ} (hf : Continuous f) (hJ : ∀ v y, Measurable (J v y)) :
    ∃ B, limited (observe J f) B ∧
      ∀ v y, Integrable (fun g => f (J v y g)) (plane v) := by
  obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B,fun v y => ?_,fun v y => ?_⟩
  · rw [observe,← Real.norm_eq_abs]
    simpa using (norm_integral_le_of_norm_le_const (μ := plane v) (f := fun g => f (J v y g))
      (Eventually.of_forall fun g => h _ (mem_univ _)))
  · exact Integrable.of_bound (hf.measurable.comp (hJ v y)).aestronglyMeasurable B
      (Eventually.of_forall fun g => h _ (mem_univ _))

/-- The charge on words and masks need not be countably additive.
Every compact observation of a mask and its next field, however, has
an ordinary Borel probability law for all continuous tests at once. -/
theorem compactLaw (h : obstruction A M) (hJ : ∀ v y, Measurable (J v y)) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      ∀ f : K → ℝ, Continuous f → (∫ z, f z ∂μ) = M (observe J f) := by
  let L : C_c(K,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => M (observe J f)
    map_add' := by
      intro f g
      obtain ⟨B,b,i⟩ := observedBound f.continuous hJ
      obtain ⟨D,d,j⟩ := observedBound g.continuous hJ
      have e : observe J (f+g) = fun v y => observe J f v y + observe J g v y := by
        funext v y
        exact integral_add (i v y) (j v y)
      refine (congrArg M e).trans ?_
      exact h.2.1 _ _ _ _ b d
    map_smul' := by
      intro r f
      obtain ⟨B,b,_⟩ := observedBound f.continuous hJ
      have e : observe J (r • f) = fun v y => r * observe J f v y := by
        funext v y
        exact integral_const_mul r (fun g => f (J v y g))
      refine (congrArg M e).trans ?_
      exact h.2.2.1 _ _ _ b }
  have pos : ∀ f, 0 ≤ f → 0 ≤ L f := by
    intro f hf
    obtain ⟨B,b,_⟩ := observedBound f.continuous hJ
    exact h.2.2.2.1 _ _ 1 b zero_lt_one (fun v _ _ y _ =>
      integral_nonneg (fun g => hf (J v y g)))
  let Λ := PositiveLinearMap.mk₀ L pos
  let μ := RealRMK.rieszMeasure Λ
  have r (f : K → ℝ) (hf : Continuous f) :
      (∫ z, f z ∂μ) = M (observe J f) :=
    RealRMK.integral_rieszMeasure Λ ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,r⟩
  have e : observe J (fun _ => 1) = fun _ _ => 1 := by
    funext v y
    simp [observe]
  have u := r (fun _ => 1) continuous_const
  rw [e,h.1,integral_const,smul_eq_mul,mul_one] at u
  exact (ENNReal.toReal_eq_one_iff _).mp u

end
end TurmiteLean.Redraw.Probability.Rate

