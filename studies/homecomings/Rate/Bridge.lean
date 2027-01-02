import Rate.Reverse
import Rate.Boundary
import Rate.Compact
import Rate.Span
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

open TurmiteLean.Highways Ports

/-- Common coupling of the two extremal pairing fields and the proposed
middle law. A common deterministic padding is used below the mirror.
The two-shift zero-one rule for the plus law is a separate input. -/
def sandwich (μ : Measure Tiles) : Prop :=
  ∃ (ν : Measure (Tiles × Tiles × Tiles)) (lo mid hi : Tiles × Tiles × Tiles → Tiles),
    IsProbabilityMeasure ν ∧ μ = ν.map mid ∧
    (∀ᵐ x ∂ν, ∀ i, lo x i = hi x i → mid x i = hi x i) ∧
    (∀ i, boundaryData (ν.real {x | lo x i ≠ hi x i})) ∧
    (∀ i : ℤ, MeasurePreserving (shift i) (ν.map hi)
      (if i%2 = 0 then ν.map hi else ν.map lo)) ∧
    ∀ A : Set Tiles, MeasurableSet A → (shift 2 ⁻¹' A =ᵐ[ν.map hi] A) →
       (ν.map hi).real A = 0 ∨ (ν.map hi).real A = 1

theorem collapse {μ : Measure Tiles} (cmp : sandwich μ) : spatial μ := by
  obtain ⟨ν,lo,mid,hi,prob,rfl,btw,cost,sh,er⟩ := cmp
  have : IsProbabilityMeasure ν := prob
  have eq : ∀ᵐ x ∂ν, ∀ i, lo x i = hi x i := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    have h := uniqueness measureReal_nonneg (cost i)
    change ν {x | lo x i ≠ hi x i} = 0
    exact (ENNReal.toReal_eq_zero_iff _ |>.mp h).resolve_right (measure_ne_top _ _)
  have same : ν.map lo = ν.map hi := by
    apply Measure.map_congr
    filter_upwards [eq] with x h
    exact funext h
  have same' : ν.map mid = ν.map hi := by
    apply Measure.map_congr
    filter_upwards [eq,btw] with x h b
    exact funext fun i => b i (h i)
  rw [same']
  exact ⟨fun i => by simpa only [same,ite_self] using sh i, er⟩

/-- The missing model-specific constructions are exposed here. For each
limiting empirical record the arc law has finite rightward span. Forward
and flipped cylinder masses have the two projected flow descriptions.
The switching argument must supply the comparison under equality. -/
def limitData (μ : Measure Tiles) (P Q : ℕ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ∃ j, Arc x 0 j) ∧
  (∑' n, μ (rightTail n)) ≠ ∞ ∧
  (∀ i, 0 ≤ P i ∧ 0 ≤ Q i ∧ tables (P i) (Q i) ∧ tables (Q i) (P i)) ∧
  (P = Q → sandwich μ)

theorem exclude {μ : Measure Tiles} {P Q : ℕ → ℝ} (h : limitData μ P Q) : False := by
  obtain ⟨prob,one,fin,flux,cmp⟩ := h
  have eq : P = Q := by
    funext i
    obtain ⟨hp,hq,a,b⟩ := flux i
    exact reversal hp hq a b
  have inv := collapse (cmp eq)
  apply fin
  apply divergent μ inv
  filter_upwards [(inv.1 1).quasiMeasurePreserving.ae one] with x hx
  obtain ⟨j,a⟩ := hx
  exact ⟨j+1,by simpa using a.slide⟩

theorem uniformBound {Z : Type*} [TopologicalSpace Z] [SeqCompactSpace Z]
    (test : ℕ → Z → ℝ) (cont : ∀ j, Continuous (test j))
    (bridge : ∀ z, (∀ j, test j z ≤ 0) → ∃ μ P Q, limitData μ P Q) :
    ∃ (J : ℕ) (a : ℝ), 0 < a ∧ ∀ (k : ℕ) (b m : ℝ), b ≤ a →
      1/(k:ℝ) ≤ a → sample test J k b m → m ≤ J * exp (-(k:ℝ)*a^2) := by
  apply rare test cont
  intro z hz
  obtain ⟨_,_,_,h⟩ := bridge z hz
  exact exclude h

end
end TurmiteLean.Redraw.Probability.Rate

