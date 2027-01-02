import Rate.Converse
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- Uniform in the word and the accessible starting mask. -/
def fastTail :=
  ∀ r : ℝ, 0 < r → ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
    ∀ v, Both v → |chance v .right - 1/2| ≤ δ →
      ∀ x, accessible v x → ∀ t : ℕ, 0 < t →
        (weather v).real (frequent (homeCount x) r t) ≤ C*exp (-c*t)

/-- A fixed probability threshold with no prescribed decay. -/
def halfTest :=
  ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
    ∀ v, Both v → |chance v .right - 1/2| ≤ δ →
      ∀ x, accessible v x → (weather v).real (frequent (homeCount x) r t) ≤ 1/2

theorem richTail (b : ∀ A : ℝ, 0 < A → neighbourhoodBlock A) : fastTail := by
  intro r hr
  obtain ⟨n,hn,δ,d,u⟩ := b r⁻¹ (by positivity)
  exact ⟨δ,_,_,d,by positivity,exp_pos _,fun v V g x hx t _ => clockTail V hn hr (u v V g) hx t⟩

theorem toHalf (h : fastTail) : halfTest := by
  intro r hr
  obtain ⟨δ,c,C,d,hc,_,u⟩ := h r hr
  have l : Tendsto (fun n : ℕ => C*exp (-c*n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  refine ⟨δ,d,?_⟩
  filter_upwards [l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop 0] with t e a
  exact fun v V g x hx => (u v V g x hx t a).trans (le_of_lt e)

theorem fromHalf (h : halfTest) (A : ℝ) (ha : 0 < A) : neighbourhoodBlock A := by
  obtain ⟨L,l⟩ := exists_nat_gt (8*A)
  have p : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith)
  obtain ⟨δ,d,u⟩ := h (L:ℝ)⁻¹ (by positivity)
  obtain ⟨N,g⟩ := eventually_atTop.1 u
  let n := N+L
  have hn : 0 < n := by unfold n;omega
  have le : n ≤ L*n := Nat.le_mul_of_pos_left n p
  have cap : L*n ≤ n^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ (by unfold n;omega)
  refine ⟨n,hn,δ,d,fun v V hv x hx => ?_⟩
  let S := {w | elapsed n x w ≤ L*n}
  have ms : MeasurableSet S := measurableSet_le (elapsedM n x) measurable_const
  have sub : S ⊆ frequent (homeCount x) (L:ℝ)⁻¹ (L*n) := by
    intro w hw
    have b : n ≤ homeCount x (L*n) w := Nat.le_findGreatest le hw
    change (L:ℝ)⁻¹ * ↑(L*n) ≤ _
    rw [Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]
    exact_mod_cast b
  have sm := (measureReal_mono sub).trans (g _ (le_trans (Nat.le_add_right N L) le) v V hv x hx)
  have q : (weather v).real Sᶜ ≥ 1/2 := by
    rw [measureReal_compl ms,probReal_univ];linarith
  have j := (integrable_const (μ := weather v) ((L*n : ℕ) : ℝ)).indicator ms.compl
  have e : (Sᶜ.indicator (fun _ => ((L*n : ℕ) : ℝ))) ≤ capped n x := by
    intro w
    by_cases a : w ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr a)]
      unfold capped;positivity
    · rw [indicator_of_mem (mem_compl a)]
      exact Nat.cast_le.mpr (le_min (le_of_not_ge a) cap)
  have i := integral_mono j (capI v n x) e
  rw [integral_indicator_const _ ms.compl,smul_eq_mul,Nat.cast_mul] at i
  refine le_trans ?_ i
  nlinarith [mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ L*n),
    mul_lt_mul_of_pos_right l (show (0:ℝ) < n by positivity)]

theorem thresholdCriterion : halfTest ↔ fastTail := ⟨fun h => richTail (fromHalf h),toHalf⟩

theorem stationaryCriterion :
    fastTail ↔ (∀ A : ℝ, 0 < A → ∀ M, ¬obstruction A M) :=
  ⟨fun h => blockCriterion.mp (fromHalf (toHalf h)),fun h => richTail (blockCriterion.mpr h)⟩

theorem fairClock (h : fastTail) (V : Both v) (fair : chance v .right = 1/2)
    (hx : accessible v x) :
    ∀ᵐ w ∂weather v,
      Tendsto (fun t : ℕ => (homeCount x t w : ℝ)/t) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (elapsed k x w : ℝ)/k) atTop atTop ∧
      ∀ B, Tendsto (fun t : ℕ => (shortMoves B x w t : ℝ)/t) atTop (𝓝 0) := by
  apply actualClock V hx
  intro A a
  obtain ⟨n,hn,δ,d,b⟩ := fromHalf (toHalf h) A a
  exact ⟨n,hn,b v V (by rw [fair,sub_self,abs_zero];exact d.le)⟩

end
end TurmiteLean.Redraw.Probability.Rate

