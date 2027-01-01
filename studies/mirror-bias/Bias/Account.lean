import Bias.Fair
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


theorem debit {A : ℝ} (ha : 1 ≤ A) (c d : Cell) {x y : Mask} (k : AnyKey v x)
    {g : Tiles} (e : board x g ∈ event x y) :
    A ^ ind (Hit (board x g) c) * A ^ ind (pinned c y) ≤
      A ^ ind (pinned c x) * (2:ℝ)^ind (Hit (board x g) d) * factor A c d x g := by
  have l : 0 ≤ A := by linarith
  have p : 1 ≤ (2:ℝ)^ind (Hit (board x g) d) := one_le_pow₀ (by norm_num)
  by_cases t : Hit (board x g) c
  · by_cases u : pinned c x
    · rw [ind_true t,ind_true u,ind_false (unlock k e t u),
        factor,ite_eq_right (fun h => h.2 u),pow_zero,pow_one,mul_one,mul_one]
      exact le_mul_of_one_le_right l p
    rw [ind_true t,ind_false u,pow_one,pow_zero,one_mul,factor,ite_eq_left ⟨t,u⟩]
    have j : A * A ^ ind (pinned c y) ≤ A^2 := by
      rw [_root_.sq]
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ ha (ind_le (pinned c y))) l
    refine j.trans ?_
    split
    next z => rw [ind_true z];linarith
    next z => rw [ind_false z];simp
  have r : ind (pinned c y) ≤ ind (pinned c x) :=
    ind_mono fun b => Classical.byContradiction fun m => t (pinChange e b m)
  rw [ind_false t,pow_zero,one_mul,factor,ite_eq_right (fun h => t h.1),mul_one]
  exact (pow_le_pow_right₀ ha r).trans (le_mul_of_one_le_right (by positivity) p)

theorem account (V : Both v) {A : ℝ} (ha : 1 ≤ A) (c d : Cell) (n : ℕ)
    (x : Mask) (k : AnyKey v x) :
    ∀ᵐ w ∂weather v, A^countLaps c n x w ≤ A ^ ind (pinned c x) *
      (2:ℝ)^countLaps d n x w * capital A c d n x w := by
  have l : 0 ≤ A := by linarith
  induction n generalizing x with
  | zero =>
    filter_upwards with w
    simp only [countLaps,capital,pow_zero,mul_one]
    exact one_le_pow₀ ha
  | succ n ih =>
    have mp : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [mp.quasiMeasurePreserving.ae (actualLap V k).2,
      future v x ih] with w u t
    have a := t u.2
    have b := debit ha c d k u.1
    rw [countLaps,countLaps,capital,pow_add,pow_add]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans ?_
    have j := mul_le_mul_of_nonneg_right b
      (mul_nonneg (show 0 ≤ (2:ℝ)^countLaps d n (advance x (w 0)) (rest w) by positivity)
        (capitalB ha c d n (advance x (w 0)) (rest w)).1)
    convert j using 1 <;> ring

end
end TurmiteLean.Redraw.Probability.Bias
