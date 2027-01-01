import Bias.Gamble
import Bias.Weather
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


/-- Count once per lap, including double visits. -/
def countLaps (c : Cell) : ℕ → Mask → Weather → ℕ
  | 0,_,_ => 0
  | n+1,x,w => ind (Hit (board x (w 0)) c) + countLaps c n (advance x (w 0)) (rest w)

def countAt (w : Weather) (n : ℕ) (x y : ℤ) := countLaps (x,y) n ∅ w

theorem countsMono (c : Cell) (x : Mask) (w : Weather) :
    Monotone (fun n => countLaps c n x w) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x w with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [countLaps];exact Nat.add_le_add_left (ih _ _) _

theorem startCount (n : ℕ) (x : Mask) (w : Weather) : n ≤ countLaps (0,0) n x w := by
  induction n generalizing x w with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have t : Hit (board x (w 0)) (0,0) := ⟨0,rfl,by simp [follow,home]⟩
    rw [countLaps,ind_true t,add_comm]
    exact Nat.add_le_add_left (ih _ _) 1

def capital (A : ℝ) (c d : Cell) : ℕ → Mask → Weather → ℝ
  | 0,_,_ => 1
  | n+1,x,w => factor A c d x (w 0) * capital A c d n (advance x (w 0)) (rest w)

theorem capitalM (A : ℝ) (c d : Cell) (n : ℕ) (x : Mask) :
    Measurable (capital A c d n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have m : Measurable (fun z : Mask × Weather => capital A c d n z.1 z.2) :=
      measurable_from_prod_countable_right ih
    exact ((factorM A c d x).comp (measurable_pi_apply 0)).mul
      (m.comp (((advanceM x).comp (measurable_pi_apply 0)).prodMk
        (Measurable.of_eval fun i => measurable_pi_apply (i+1))))

theorem capitalB {A : ℝ} (ha : 1 ≤ A) (c d : Cell) (n : ℕ) (x : Mask) (w : Weather) :
    capital A c d n x w ∈ Icc (0:ℝ) ((A^2)^n) := by
  induction n generalizing x w with
  | zero => simp [capital]
  | succ n ih =>
    rw [capital,pow_succ']
    have p := ih (advance x (w 0)) (rest w)
    have q := factorB ha c d x (w 0)
    exact ⟨mul_nonneg q.1 p.1,mul_le_mul q.2 p.2 p.1 (sq_nonneg _)⟩

theorem capitalI {A : ℝ} (ha : 1 ≤ A) (c d : Cell) (n : ℕ) (x : Mask) :
    Integrable (capital A c d n x) (weather v) :=
  real_int (capitalM A c d n x) fun w =>
    (abs_of_nonneg (capitalB ha c d n x w).1).trans_le (capitalB ha c d n x w).2

end
end TurmiteLean.Redraw.Probability.Bias
