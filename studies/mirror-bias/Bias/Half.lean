import Bias.Return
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

theorem halfLedger (V : Both v) (B : Balanced v)
    {w} (hw : Legal v w) (m : ℕ) :
    (m:ℝ) + (1-free (atLap w (2*m)))/2 ≤
      Locks.tally w (2*m) (predict V short) + Locks.tally w (2*m) (predict V (credit V)) -
      pay w (2*m) (credit V) +
      (Locks.tally w (2*m) (predict V levy) - pay w (2*m) levy)/2 := by
  induction m with
  | zero => simp [pay,Locks.tally,atLap,free]
  | succ m ih =>
    have e : (number (atLap w (2*m)) : ℤ)%2 = 0 := by rw [evenIndex hw];omega
    have o : (number (atLap w (2*m+1)) : ℤ)%2 ≠ 0 := by rw [evenIndex hw];omega
    have h := halfReward V B (legal_even hw m) e
    have t := cutRefund V B (legal_key hw (2*m+1)) (onePort (legal_even hw m) (hw _ _)) o
    have y := levyEven V e
    have c : credit V (atLap w (2*m)) (atLap w (2*m+1)) = predict V short (atLap w (2*m+1)) :=
      ite_eq_left e
    have g : credit V (atLap w (2*m+1)) (atLap w (2*m+1+1)) = 0 := ite_eq_right o
    have j : 0 ≤ predict V (credit V) (atLap w (2*m+1)) := (upP V (credit01 V _) _).1
    have i : levy (atLap w (2*m)) (atLap w (2*m+1)) =
        (1-free (atLap w (2*m+1)))/2 := ite_eq_left e
    have u : levy (atLap w (2*m+1)) (atLap w (2*m+1+1)) =
        free (atLap w (2*m+1+1)) := ite_eq_right o
    unfold pay Locks.tally at *
    rw [Nat.mul_succ,Nat.cast_succ]
    simp only [Finset.sum_range_succ,c,g,i,u]
    linarith only [t,ih,h,j,y]

theorem halfPairRate (V : Both v) (B : Balanced v) :
    ∀ᵐ w ∂Home.law V, ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      m * (1:ℝ) ≤ pay w (2*m) short + δ*m := by
  filter_upwards [forecasts V sh01,forecasts V (credit01 V),forecasts V levy01,allowed V]
    with w a b c hw
  intro δ d
  obtain ⟨i,u⟩ := eventually_atTop.1 (a (δ/8) (by linarith))
  obtain ⟨j,t⟩ := eventually_atTop.1 (b (δ/8) (by linarith))
  obtain ⟨k,z⟩ := eventually_atTop.1 (c (δ/8) (by linarith))
  filter_upwards [eventually_ge_atTop (i+j+k)] with m g
  have L := u (2*m) (by omega)
  have R := t (2*m) (by omega)
  have C := z (2*m) (by omega)
  push_cast at L R C
  have s := halfLedger V B hw m
  linarith only [L,R,C,s,mul_nonneg d.le (Nat.cast_nonneg m : (0:ℝ) ≤ _),(free01 (atLap w (2*m))).2]

/-- Uriel's bound on the balanced finite-word redraw chain, in completed laps. -/
theorem balancedHalf (V : Both v) (B : Balanced v) :
    ∀ᵐ w ∂Home.law V, ∀ a : ℝ, a < (1:ℝ)/2 →
      ∀ᶠ n : ℕ in atTop, a < pay w n short / n := by
  filter_upwards [halfPairRate V B] with w h
  intro a b
  let δ := (1:ℝ)/2 - a
  have d : 0 < δ := by unfold δ;linarith
  obtain ⟨i,u⟩ := eventually_atTop.1 (h δ d)
  obtain ⟨j,t⟩ := exists_nat_gt (a / δ)
  filter_upwards [eventually_gt_atTop (2*(i+j)+2)] with n hn
  let m := n/2
  have k := u m (by unfold m;omega)
  have y : a < (m:ℝ)*δ := (div_lt_iff₀ d).mp (t.trans_le (by exact_mod_cast (show j ≤ m by unfold m;omega)))
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ p]
  have s : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m;omega)
  have L : 2*(m:ℝ)*a + (m:ℝ)*δ ≤ pay w (2*m) short := by
    unfold δ at *
    linarith
  have a1 : 0 < (m:ℝ)*δ := mul_pos s d
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m;omega) with r|r
  · rw [r];push_cast;linarith
  · have ext : pay w (2*m) short ≤ pay w (2*m+1) short := by
      unfold pay
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sh01 _ _).1
    rw [r];push_cast;linarith



def above (k : ℕ) (x y : Mask) : ℝ := if k < y.card then short x y else 0

/-- The numerator may exclude *all* laps ending with at most k locks. -/
theorem aboveHalf (V : Both v) (B : Balanced v) :
    ∀ᵐ w ∂Home.law V, ∀ k : ℕ, ∀ a : ℝ, a < 1/2 →
      ∀ᶠ n : ℕ in atTop, a < pay w n (above k) / n := by
  filter_upwards [balancedHalf V B,in_density V] with w u t
  intro k a h
  let b : ℝ := (a+1/2)/2
  filter_upwards [u b (by unfold b;linarith), (t k).eventually
    (gt_mem_nhds (show 0 < b-a by unfold b;linarith))] with n p q
  have e : pay w n short ≤ pay w n (above k) + ∑ i ∈ Finset.range n,
      if (atLap w (i+1)).card ≤ k then (1:ℝ) else 0 := by
    unfold pay
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases g : k < (atLap w (i+1)).card
    · simp [above,g,not_le.mpr g]
    · simpa [above,g,not_lt.mp g] using (sh01 (atLap w i) (atLap w (i+1))).2
  have r := div_le_div_of_nonneg_right e (Nat.cast_nonneg n : (0:ℝ) ≤ _)
  rw [add_div] at r
  change _ < b-a at q
  linarith

end
end TurmiteLean.Redraw.Probability.Bias
