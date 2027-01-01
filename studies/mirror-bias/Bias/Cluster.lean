import Bias.Observe
import Bias.Decay
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {L M : ℝ}

def bondCost (s : Rotor) (L : ℝ) (x y : Cell) : Tiles → ℝ≥0∞ :=
  {g | Joined s g x y}.indicator (fun _ => ENNReal.ofReal (priceAt L y))

theorem bondCostM (s : Rotor) (L : ℝ) (x y : Cell) : Measurable (bondCost s L x y) :=
  measurable_const.indicator (joinedM s x y)

theorem unionCost (A B : Finset Cell) (g : Tiles)
    (l : 1 < L) (h : ∀ y ∈ B, ∃ x ∈ A, Joined s g x y) :
    ENNReal.ofReal (worth L B) ≤ ∑ x ∈ A, ∑' y : Cell, bondCost s L x y g := by
  rw [worth,ENNReal.ofReal_sum_of_nonneg (fun y _ => pricePos l y)]
  calc
    _ ≤ ∑ y ∈ B, ∑ x ∈ A, bondCost s L x y g := by
      refine Finset.sum_le_sum fun y u => ?_
      obtain ⟨x,a,b⟩ := h y u
      have t : bondCost s L x y g = ENNReal.ofReal (priceAt L y) :=
        indicator_of_mem (show g ∈ {z | Joined s z x y} from b) _
      rw [← t]
      exact Finset.single_le_sum (f:=fun x => bondCost s L x y g) (fun _ _ => bot_le) a
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun _ _ => ENNReal.sum_le_tsum _

theorem freshMean (l : 1 < L) (m : 1 ≤ M) (c : Susceptible v s L M)
    (A : Finset Cell) (B : Tiles → Finset Cell)
    (h : ∀ᵐ g ∂plane v, ∀ y ∈ B g, ∃ x ∈ A, Joined s g x y) :
    (∫⁻ g, ENNReal.ofReal (worth L (B g)) ∂plane v) ≤ ENNReal.ofReal (M * worth L A) := by
  let H := fun x g => ∑' y, bondCost s L x y g
  have d (x) : Measurable (H x) := Measurable.tsum (bondCostM s L x)
  have e (x) : (∫⁻ g, H x g ∂plane v) ≤ ENNReal.ofReal (M * priceAt L x) := by
    unfold H
    rw [lintegral_tsum (fun y => (bondCostM s L x y).aemeasurable)]
    simp only [bondCost,lintegral_indicator_const (joinedM s _ _)]
    exact c x
  calc
    _ ≤ ∫⁻ g, ∑ x ∈ A, H x g ∂plane v :=
      lintegral_mono_ae (h.mono fun g a => unionCost _ _ _ l a)
    _ ≤ _ := by
      rw [lintegral_finsetSum A (fun x _ => d x),worth,Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (by linarith) (pricePos l x))]
      exact Finset.sum_le_sum fun x _ => e x

end
end TurmiteLean.Redraw.Probability.Bias
