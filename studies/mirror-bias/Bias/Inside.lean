import Bias.Spread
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


/-- Free-start redraw with a new independent plane each lap. Neither
a percolation estimate nor a local propagation assumption is needed. -/
theorem innerRedraw (V : Both v) :
    ∃ b : ℕ, 0 < b ∧ ∀ᵐ w ∂weather v, ∀ᶠ k : ℕ in atTop, ∀ x y,
      inside (k.log2/(8*b)) x y → k.log2/(8*b)+1 ≤ countAt w k x y := by
  obtain ⟨A,h,r⟩ := baseRate V
  obtain ⟨m,t⟩ := pow_unbounded_of_one_lt (64:ℝ) h
  let b := m+1
  have l : 0 < b := Nat.succ_pos _
  have u : 64 ≤ A^(2^b) := t.le.trans (pow_le_pow_right₀ h.le
    (by have := Nat.lt_two_pow_self (n:=b);unfold b at *;omega))
  refine ⟨b,l,innerAll l countAt (Eventually.of_forall fun w x y => countsMono _ _ _)
    (Eventually.of_forall fun w k => startCount k _ _) (exceptions (2^b))
    (Eventually.of_forall (feedTail V h.le r u)) ?_⟩
  intro n w hw x y j i t e z zn c
  have p (d : Cell) (a : Adj (x,y) d) :
      z ≤ countLaps d ((2^b)^(4*n)) ∅ w := by
    by_contra! lt
    exact hw (mem_iUnion₂.mpr ⟨_,tested j i t e a,z,zn,c,lt⟩)
  constructor
  · intro par f m
    exact p (f,y) ⟨t,.inl ⟨par,rfl,m⟩⟩
  · intro par f pos m
    exact p (x,f) ⟨pos,.inr ⟨par,rfl,m⟩⟩

theorem unboundedReads (V : Both v) :
    ∀ᵐ w ∂weather v, ∀ x y : ℤ, 0 ≤ y →
      Tendsto (fun k => countAt w k x y) atTop atTop := by
  obtain ⟨b,h,p⟩ := innerRedraw V
  filter_upwards [p] with w t
  intro x y a
  refine tendsto_atTop.2 fun n => ?_
  let m := n+x.natAbs+y.natAbs
  filter_upwards [t,eventually_ge_atTop (2^(m*(8*b)))] with k i hk
  have j : m ≤ k.log2/(8*b) := by
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.le_log2 (ne_of_gt (lt_of_lt_of_le (by positivity) hk))]
    exact hk
  unfold m at j
  exact le_trans (by omega) (i x y (by unfold inside;omega))

end
end TurmiteLean.Redraw.Probability.Bias
