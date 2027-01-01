import Phase.Witness
import Paired.Corollaries
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


/-- A string of short resets followed by either member of the first pair. -/
theorem floorMean (V : Both v) (k : ℕ) :
    ((mass v {Rotor.right})^2)^(k/2) * spread v ≤ expectation v ∅ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using (pairLower V).1
    | 1 => simpa using (pairLower V).2
    | k+2 =>
      rw [show (k+2)/2 = k/2+1 by omega,pow_succ',mul_assoc]
      exact (mul_le_mul_right (ih k (by omega)) _).trans (restart v .right k)

theorem balanced (V : Both v) (b : Balanced v) (k : ℕ) : expectation v ∅ k = ∞ := by
  have g := floorMean V k
  rw [show spread v = ∞ from first_right_span V b, ENNReal.mul_top
    (pow_ne_zero _ (pow_ne_zero _ (mass_pos V _).ne'))] at g
  exact top_unique g

def coin : Word := ⟨[.right,.left],by simp⟩

theorem coinBoth : Both coin := by
  intro r
  cases r
  · exact ⟨⟨1,by decide⟩,rfl⟩
  · exact ⟨⟨0,by decide⟩,rfl⟩

theorem prizeTop : (⨆ I, ENNReal.ofReal (polynomial I (1/2))) = ∞ := by
  have b : Balanced coin := by rfl
  have h : chance coin .right = 1/2 := by
    rw [chance,fair_right b];simp
  rw [← h,← supPrize]
  exact first_right_span coinBoth b

/-- At balance finite observations alone witness arbitrarily large
expectation. The same lower bound continues throughout an open interval. -/
theorem singularity (k : ℕ) (M : ℝ≥0∞) (fin : M < ∞) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Word, Both v → |chance v .right - 1/2| < δ →
      M < expectation v ∅ k := by
  let F (I : Window) (p : ℝ) := (ENNReal.ofReal p ^ 2)^(k/2) * ENNReal.ofReal (polynomial I p)
  have pos : (ENNReal.ofReal (1/2)^2)^(k/2) ≠ 0 := by positivity
  have u : M < ⨆ I, F I (1/2) := by
    unfold F
    rw [← ENNReal.mul_iSup,prizeTop, ENNReal.mul_top pos]
    exact fin
  obtain ⟨I,w⟩ := lt_iSup_iff.mp u
  have cont : Continuous (F I) := by
    have c := continuousPrize I
    unfold F
    have a : Continuous (fun p : ℝ => ENNReal.ofReal (((max p 0)^2)^(k/2)*polynomial I p)) :=
      ENNReal.continuous_ofReal.comp ((((continuous_id.max continuous_const).pow 2).pow _).mul c)
    convert a using 1
    ext1 p
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    by_cases d : 0 ≤ p
    · rw [max_eq_left d]
    · rw [max_eq_right (le_of_not_ge d),ENNReal.ofReal_of_nonpos (le_of_not_ge d),ENNReal.ofReal_zero]
  obtain ⟨δ,d,o⟩ := Metric.eventually_nhds_iff.mp ((cont.tendsto _).eventually (lt_mem_nhds w))
  refine ⟨δ,d,?_⟩
  intro v V e
  have l : M < F I (chance v .right) := o (by rwa [Real.dist_eq])
  apply lt_of_lt_of_le l
  refine le_trans ?_ (floorMean V k)
  unfold F
  rw [show ENNReal.ofReal (chance v .right) = mass v {Rotor.right} by unfold chance;rw [ENNReal.ofReal_toReal (measure_ne_top _ _)],
    supPrize]
  exact mul_le_mul_right (le_iSup (fun J => ENNReal.ofReal (polynomial J (chance v .right))) I) _

end
end TurmiteLean.Redraw.Probability.Phase
