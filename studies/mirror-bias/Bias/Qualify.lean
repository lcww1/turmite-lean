import Bias.Mean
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

def qualifies (k : ℕ) (_x y : Mask) : ℝ := if k < y.card then 1 else 0

theorem qualifyingHalf (V : Both v) (B : Balanced v) :
    ∀ᵐ w ∂Home.law V, ∀ k : ℕ, ∀ a : ℝ, a < 1/2 →
      ∀ᶠ n : ℕ in atTop, 0 < pay w n (qualifies k) ∧
        a < pay w n (above k) / pay w n (qualifies k) := by
  filter_upwards [aboveHalf V B] with w s
  intro k a h
  filter_upwards [s k (max 0 a) (max_lt (by norm_num) h),eventually_gt_atTop 0] with n p t
  have hn : (0:ℝ) < n := by exact_mod_cast t
  have b : pay w n (above k) ≤ pay w n (qualifies k) := by
    exact Finset.sum_le_sum fun i _ => by
      unfold above qualifies
      split
      · exact (sh01 _ _).2
      · exact le_rfl
  have c : pay w n (qualifies k) ≤ n := by
    unfold pay
    exact (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => by unfold qualifies;split <;> norm_num)).trans
      (by simp)
  have j := (lt_div_iff₀ hn).mp p
  have o : 0 < pay w n (above k) := lt_of_le_of_lt (mul_nonneg (le_max_left _ _) hn.le) j
  exact ⟨o.trans_le b, ((le_max_right 0 a).trans_lt p).trans_le
    (div_le_div_of_nonneg_left o.le (o.trans_le b) c)⟩

end
end TurmiteLean.Redraw.Probability.Bias
