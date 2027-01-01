import Bias.Unlock
import Bias.Draw
import Bias.Drift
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


def fixedLocks (x : Mask) : Tiles :=
  if h : ∃ f, f ∈ fits x then h.choose else fun _ => .right

def board (x : Mask) := force x (fixedLocks x)
def advance (x : Mask) := draw x (fixedLocks x)

theorem boardM (x : Mask) : Measurable (board x) :=
  (weave_mp (v:=⟨[.right],by simp⟩) (x.image Prod.fst)).measurable.comp
    (measurable_id.prodMk (measurable_const (a:=fixedLocks x)))

theorem advanceM (x : Mask) : Measurable (advance x) :=
  (outcomeMeas x).comp (boardM x)

theorem actualLap (V : Both v) {x : Mask} (k : AnyKey v x) :
    MeasurePreserving (advance x) (plane v) (trans V x) ∧
    ∀ᵐ g ∂plane v, board x g ∈ event x (advance x g) ∧ AnyKey v (advance x g) := by
  have h : fixedLocks x ∈ fits x := by
    obtain ⟨f,a⟩ := nonempty_of_measure_ne_zero k.1
    rw [fixedLocks,dite_eq_left (show ∃ f, f ∈ fits x from ⟨f,a⟩)]
    exact Exists.choose_spec _
  obtain ⟨d,p⟩ := drawMP V h
  refine ⟨d,?_⟩
  filter_upwards [p,d.quasiMeasurePreserving.ae (on_step V x)] with g u t
  exact ⟨u,nextKey k t⟩

def factor (A : ℝ) (c d : Cell) (x : Mask) (g : Tiles) : ℝ :=
  if Hit (board x g) c ∧ ¬ pinned c x then
    if Hit (board x g) d then A^2/2 else A^2
  else 1

theorem factorM (A : ℝ) (c d : Cell) (x : Mask) : Measurable (factor A c d x) := by
  unfold factor
  by_cases p : pinned c x
  · simp only [p,not_true_eq_false,and_false,ite_false];exact measurable_const
  simp only [p,not_false_eq_true,and_true]
  exact Measurable.ite ((boardM x) (hitMeas c))
    (Measurable.ite ((boardM x) (hitMeas d)) measurable_const measurable_const) measurable_const

theorem factorB {A : ℝ} (ha : 1 ≤ A) (c d : Cell) (x : Mask) (g : Tiles) :
    factor A c d x g ∈ Icc (0:ℝ) (A^2) := by
  have j := one_le_pow₀ ha (n:=2)
  unfold factor
  split
  · split <;> exact ⟨by linarith,by linarith⟩
  · exact ⟨by norm_num,j⟩

theorem baseRate (V : Both v) :
    ∃ A : ℝ, 1 < A ∧ ∀ z, A^2*(1-chance v z/2) ≤ 1 := by
  let t := Locks.q v
  have p : 0 < t := qpos V
  have m (z) : t ≤ chance v z := ENNReal.toReal_mono (measure_ne_top _ _) (oneTurn v z)
  have b := (m .left).trans (ch01 v .left).2
  refine ⟨1+t/8,by linarith,fun z => ?_⟩
  have s : (1+t/8)^2 ≤ 1+t/2 := by nlinarith
  have e := mul_le_mul_of_nonneg_left (m z) (show 0 ≤ (1+t/8)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ 1-t/2),sq_nonneg t]

end
end TurmiteLean.Redraw.Probability.Bias
