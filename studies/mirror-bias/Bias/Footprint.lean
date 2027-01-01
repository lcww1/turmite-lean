import Bias.Exterior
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

def footprint (s : Rotor) : ℕ → Mask → Finset Cell → Weather → Finset Cell
  | 0,_,A,_ => A
  | n+1,x,A,w => footprint s n (advance x (w 0))
      (addArc s A (board x (w 0))) (rest w)

theorem updateM (s : Rotor) (A : Finset Cell) (x : Mask) :
    Measurable (fun g => addArc s A (board x g)) :=
  (measurable_of_countable (fun B : Finset Cell => A ∪ B)).comp ((arcM s).comp (boardM x))

theorem footprintM (s : Rotor) (n : ℕ) (x : Mask) (A : Finset Cell) :
    Measurable (footprint s n x A) := by
  induction n generalizing x A with
  | zero => exact measurable_const
  | succ n ih =>
    have m : Measurable (fun p : (Mask × Finset Cell) × Weather =>
        footprint s n p.1.1 p.1.2 p.2) := measurable_from_prod_countable_right fun p => ih p.1 p.2
    exact m.comp ((((advanceM x).comp (measurable_pi_apply 0)).prodMk
      ((updateM s A x).comp (measurable_pi_apply 0))).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (i+1)))

theorem departM (i : ℕ) (x : Mask) : Measurable (fun g => ind (leaves i (board x g))) := by
  unfold ind
  exact Measurable.ite ((boardM x) (leavesMeas i)) measurable_const measurable_const

theorem departuresM (i n : ℕ) (x : Mask) : Measurable (departures i n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have m : Measurable (fun p : Mask × Weather => departures i n p.1 p.2) :=
      measurable_from_prod_countable_right ih
    exact ((departM i x).comp (measurable_pi_apply 0)).add
      (m.comp (((advanceM x).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun j => measurable_pi_apply (j+1))))

def discountedWeight (s : Rotor) (i : ℕ) (L M : ℝ) (n : ℕ) (x : Mask) (A : Finset Cell)
    (w : Weather) := worth L (footprint s n x A w) / M ^ departures i n x w

theorem discountM (s : Rotor) (i : ℕ) (L M : ℝ) (n : ℕ) (x : Mask) (A : Finset Cell) :
    Measurable (discountedWeight s i L M n x A) :=
  ((measurable_of_countable (worth L)).comp (footprintM s n x A)).div
    ((measurable_of_countable (fun j : ℕ => M ^ j)).comp (departuresM i n x))

theorem discountPos {L M : ℝ} (l : 1 < L) (m : 1 ≤ M) (s : Rotor) (i n : ℕ)
    (x : Mask) (A : Finset Cell) (w : Weather) : 0 ≤ discountedWeight s i L M n x A w :=
  div_nonneg (worthPos l _) (pow_nonneg (by linarith) _)

end
end TurmiteLean.Redraw.Probability.Bias
