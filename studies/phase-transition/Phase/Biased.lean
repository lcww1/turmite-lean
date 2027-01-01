import Phase.Iteration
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


theorem smallBase (t : ℝ) (h : 1 < t) (n : ℕ) : ∃ b : ℝ, 1 < b ∧ b^n ≤ t := by
  have c : Continuous (fun b : ℝ => b^n) := by fun_prop
  have a : ∀ᶠ b : ℝ in 𝓝[>] 1, b^n < t :=
    ((c.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using h))
  obtain ⟨b,l,d⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and a).exists
  exact ⟨b,l,d.le⟩

theorem horizon (V : Both v) (a : chance v s < 1/2) (k : ℕ) :
    ∃ b : ℝ, 1 < b ∧ (∫⁻ w, ENNReal.ofReal (b ^ elapsed k ∅ w) ∂weather v) < ∞ := by
  obtain ⟨d,t,h,j,u⟩ := excess V a
  let A := baseCorners s 0
  have key : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have st : Stored s 0 ∅ A := ⟨Finset.Subset.refl _,by simp⟩
  obtain ⟨b,l,c⟩ := smallBase t j (8*k*d^k)
  refine ⟨b,l,?_⟩
  have z : 0 < t := by linarith
  have q : 0 < b := by linarith
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (t^A.card) * ENNReal.ofReal (t ^ surplus s d k ∅ A w) ∂weather v := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity),← pow_add]
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_right₀ l.le (elapsedBound s h k ∅ A w)).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) c _
    _ ≤ ENNReal.ofReal (t^A.card) * 2^k := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (accumulate V j u k key st) _
    _ < ∞ := by finiteness

/-- The exponential base may depend on the bias and on the lap horizon. -/
theorem biased (V : Both v) (a : chance v .right ≠ chance v .left) (k : ℕ) :
    ∃ b : ℝ, 1 < b ∧ (∫⁻ w, ENNReal.ofReal (b ^ elapsed k ∅ w) ∂weather v) < ∞ := by
  have u := bothWeights (by decide : Rotor.right ≠ .left) v
  rcases lt_or_gt_of_ne a with h|h
  · exact horizon V (s:=.right) (by linarith) k
  · exact horizon V (s:=.left) (by linarith) k

end
end TurmiteLean.Redraw.Probability.Phase
