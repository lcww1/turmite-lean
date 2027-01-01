import Locks.Smooth
import Locks.Thin
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

def mix (V : Both v) (n : ℕ) : Stat :=
  fun f => (E V (2*n) f ∅ + E V (2*n+1) f ∅)/2

theorem dayFair (V : Both v) (n : ℕ) : Fair v (fun f => E V n f ∅) := by
  apply integralFair (μ := Home.law V) (ms _ _)
  filter_upwards [allowed V] with w hw
  rw [location]
  exact legal_key hw _

theorem mixFair (V : Both v) (n : ℕ) : Fair v (mix V n) := by
  have A := dayFair V (2*n)
  have B := dayFair V (2*n+1)
  constructor
  · intro f hf
    obtain ⟨a,b⟩ := A.1 _ hf
    obtain ⟨c,d⟩ := B.1 _ hf
    unfold mix
    constructor <;> linarith
  intro α s f a g h b c hf hg hh le
  have j := A.2 _ s f a g h b c hf hg hh le
  have k := B.2 _ s f a g h b c hf hg hh le
  unfold mix
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  linarith

theorem paired_limit (V : Both v) (k : ℕ) :
    Tendsto (fun n => mix V n (few ∅ k)) atTop (𝓝 0) := by
  apply disappear V _ (Eventually.of_forall (mixFair V))
  intro x D ε e
  filter_upwards [smooth V (cp01 x D) e] with n a
  unfold mix
  rw [← ER V (2*n) (cp01 x D),← ER V (2*n+1) (cp01 x D)]
  linarith

theorem prob_eq (V : Both v) (n k : ℕ) :
    (Home.law V).real {w | (atLap w n).card ≤ k} = E V n (few ∅ k) ∅ := by
  have m : MeasurableSet {w | (atLap w n).card ≤ k} := by
    simp_rw [← location]
    exact ms n ∅ (show MeasurableSet {x : Mask | x.card ≤ k} from
      Set.Countable.measurableSet (Set.to_countable _))
  rw [← integral_indicator_one m]
  unfold E
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp [few,Set.indicator,location]

/-- At a prescribed late lap the chance of at most k locks tends to zero. -/
theorem in_probability (V : Both v) (k : ℕ) :
    Tendsto (fun n => (Home.law V).real {w | (atLap w n).card ≤ k}) atTop (𝓝 0) := by
  simp_rw [prob_eq]
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => Eventually.of_forall fun n => h.trans_le (upE V n (few01 ∅ k) ∅).1
  intro ε e
  obtain ⟨N,b⟩ := eventually_atTop.1 ((paired_limit V k).eventually (gt_mem_nhds (half_pos e)))
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  have l := b (n/2) (by omega)
  unfold mix at l
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · conv_lhs => rw [h]
    linarith [(upE V (2*(n/2)+1) (few01 ∅ k) ∅).1]
  · conv_lhs => rw [h]
    linarith [(upE V (2*(n/2)) (few01 ∅ k) ∅).1]

end
end TurmiteLean.Redraw.Probability.Locks
