import Bias.Budget
import Bias.Inside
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


/-- The remaining geometric input. S is the signed turn beyond a ring.
The factor 8 is per paid read, so this allows two reads per fresh sign. -/
def Turning (v : Word) (r : Rotor) : Prop :=
  ∀ K : ℕ, ∀ᵐ w ∂weather v, ∃ S : ℕ → ℝ, ∀ i,
    |S i| ≤ 8 * volume (rim i) K ∅ w ∧
    S i - S (i+1) = ringTurn r (rim (i+1)) K w

def crowded (q h n : ℕ) : Set Weather :=
  {w | ∀ i ≤ 2*(q*n), (↑(h*n) : ℝ) < volume (rim i) (2^n) ∅ w}

/-- No percolation or departure assumptions enter this implication. -/
theorem quietRings {r l : Rotor} (ne : r ≠ l)
    (bias : chance v l < chance v r) (geometry : Turning v r) :
    ∃ q h : ℕ, ∀ n : ℕ, 1 ≤ n →
      (weather v).real (crowded q h n) ≤ (2*q+1:ℝ)*(1/2:ℝ)^n := by
  let d := chance v r - chance v l
  have hd : 0 < d := sub_pos.mpr bias
  obtain ⟨q,dep⟩ := depth hd
  obtain ⟨h,cap,scale⟩ := chooseHeight hd q
  refine ⟨q,h,?_⟩
  intro n hn
  let D (w : Weather) (i : ℕ) := receipts r d (rim i) (2^n) ∅ w + (rim i).card
  let U (i : ℕ) := {w | d/4 * (↑(h*n):ℝ) < D w i}
  have c : (↑(h*n) : ℝ) ≥ 4*(2*(q:ℝ)+1)^2 :=
    cap.trans (by exact_mod_cast Nat.le_mul_of_pos_right h hn)
  have sub : crowded q h n ≤ᵐ[weather v] ⋃ i ∈ Finset.range (2*(q*n)+1), U i := by
    filter_upwards [geometry (2^n)] with w p hw
    obtain ⟨S,s⟩ := p
    have a (i) (_ : i ≤ 2*(q*n)) : |S i| ≤ 8 * visits (totalIn (2^n) w) i := by
      rw [traffic];exact (s i).1
    have b (i) (_ : i < 2*(q*n)) :
        d/2 * visits (totalIn (2^n) w) (i+1) ≤ S i - S (i+1) + D w (i+1) := by
      rw [traffic,(s i).2]
      exact paidLower r d _ _ _
    by_contra e
    have g (i) (hi : i ≤ 2*(q*n)) : D w i ≤ d/4 * (↑(h*n):ℝ) :=
      le_of_not_gt fun t => e (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),t⟩)
    obtain ⟨i,u,k⟩ := quiet hd a b g (startCost hd (by positivity) dep (boxBudget q n w) c)
    rw [traffic] at k
    exact (hw i u).not_ge k
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans ?_
  apply unionRate U
  intro i hi
  have e := errors ne (show chance v r-chance v l = d from rfl) hd hn hi scale (2^n)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (d/64 * (d/4 * (↑(h*n):ℝ))))
  refine (rare (Real.exp_pos _) (Eventually.of_forall (fun w => (Real.exp_pos _).le))
    e.1 ?_).trans e.2
  exact Eventually.of_forall fun w t => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_of_lt t) (by positivity : 0 ≤ d/64))

end
end TurmiteLean.Redraw.Probability.Bias
