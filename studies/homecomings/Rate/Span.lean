import Paired.Span
/-! The crossing parity obstruction needs no product law. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

open TurmiteLean.Highways Ports

def spatial (μ : Measure Tiles) : Prop :=
  (∀ i : ℤ, MeasurePreserving (shift i) μ μ) ∧
  ∀ A : Set Tiles, MeasurableSet A → (shift 2 ⁻¹' A =ᵐ[μ] A) →
    μ.real A = 0 ∨ μ.real A = 1

theorem divergent (μ : Measure Tiles) [IsProbabilityMeasure μ]
    (inv : spatial μ) (one : ∀ᵐ x ∂μ, ∃ j, Arc x 1 j) :
    ∑' n, μ (rightTail n) = ∞ := by
  by_contra finite
  let S := fun n : ℕ => shift (-(n:ℤ)) ⁻¹' rightTail n
  have total : ∑' n, μ (S n) ≠ ∞ := by
    have eq (n : ℕ) : μ (S n) = μ (rightTail n) :=
      (inv.1 _).measure_preimage (rightTail_meas n).nullMeasurableSet
    simpa only [eq] using finite
  have normal : ∀ᵐ x ∂μ, Normal x := by
    filter_upwards [one, ae_eventually_notMem total] with x hx eventual
    refine ⟨hx, ?_⟩
    filter_upwards [eventual] with n hn
    rintro ⟨j,hj,a⟩
    apply hn
    exact ⟨j+n, by omega, (arc_move x 0 (j+n) (-(n:ℤ))).mpr (by simpa using a)⟩
  have h1 := (inv.1 1).quasiMeasurePreserving.ae normal
  have h2 := (inv.1 2).quasiMeasurePreserving.ae normal
  have alt : shift 1 ⁻¹' EVEN =ᵐ[μ] EVENᶜ := by
    filter_upwards [normal,h1] with x h i
    exact propext (flips h i)
  have two : shift 2 ⁻¹' EVEN =ᵐ[μ] EVEN := by
    filter_upwards [normal,h1,h2] with x h i j
    change (shift 2 x ∈ EVEN) = (x ∈ EVEN)
    rw [show (2:ℤ) = 1+1 by decide, ← shift_add]
    rw [flips i (by rw [shift_add]; exact j), flips h i, not_not]
  have eq : μ.real (shift 1 ⁻¹' EVEN) = μ.real EVEN :=
    congrArg ENNReal.toReal ((inv.1 1).measure_preimage even_meas.nullMeasurableSet)
  rw [measureReal_congr alt,measureReal_compl even_meas,
    show μ.real univ = 1 by simp [measureReal_def]] at eq
  rcases inv.2 _ even_meas two with a|a <;> linarith

end
end TurmiteLean.Redraw.Probability.Rate

