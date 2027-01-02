import Rate.Blocks
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

theorem repeatBound (V : Both v) (hs : 0 ≤ s) (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    (b : ∀ y, accessible v y → transform v s n y ≤ exp (-(d*n)))
    (hx : accessible v x) (k : ℕ) :
    transform v s k x ≤ exp (d*n - d*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases c : k < n
    · exact (transformB v hs k x).trans (one_le_exp_iff.mpr
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast c.le) hd.le)))
    have f := ih (k-n) (by omega)
    have e := appendBlock V hs b (k-n) hx
    rw [Nat.add_sub_of_le (le_of_not_gt c)] at e
    refine e.trans ((mul_le_mul_of_nonneg_left f (exp_pos _).le).trans ?_)
    rw [← exp_add,Nat.cast_sub (le_of_not_gt c)]
    exact le_of_eq (by congr 1;ring)

/-- Completion count in the physical clock, capped at one lap per move. -/
def homeCount (x : Mask) (t : ℕ) (w : Weather) :=
  Nat.findGreatest (fun k => elapsed k x w ≤ t) t

theorem ticks (x w) : Monotone (fun k => elapsed k x w) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j generalizing x w with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.add_le_add_left (ih _ _) _

theorem clockEvent {r : ℝ} {t : ℕ} {w : Weather}
    (h : w ∈ frequent (homeCount x) r t) : elapsed ⌈r*t⌉₊ x w ≤ t := by
  have a : elapsed (homeCount x t w) x w ≤ t := Nat.findGreatest_spec
    (Nat.zero_le t) (P := fun k => elapsed k x w ≤ t) (Nat.zero_le _)
  exact (ticks x w (Nat.ceil_le.mpr h)).trans a

theorem clockTail (V : Both v) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (b : block v r⁻¹ n) (hx : accessible v x) (t : ℕ) :
    (weather v).real (frequent (homeCount x) r t) ≤
      exp (2*((n:ℝ)^2)⁻¹*r⁻¹*n) * exp (-((n:ℝ)^2)⁻¹*t) := by
  let k := ⌈r*t⌉₊
  let s := ((n:ℝ)^2)⁻¹
  have hs : 0 < s := by unfold s;positivity
  let d := 2*s*r⁻¹
  have hd : 0 < d := by unfold d;positivity
  have u := repeatBound V hs.le hn hd (fun _ => oneBlock hn b) hx k
  have m := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => (exp_pos _).le) (discI v hs.le k x) (exp (-(s*t)))
  have g : frequent (homeCount x) r t ⊆ {w | exp (-(s*t)) ≤ discount s k x w} := by
    intro w h
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (clockEvent h)) hs.le))
  apply le_of_mul_le_mul_left _ (exp_pos (-(s*t)))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono g) (exp_pos _).le).trans
    (m.trans (u.trans ?_))
  change exp (d*n-d*k) ≤ exp (-(s*t)) * (exp (d*n) * exp (-s*t))
  rw [← exp_add,← exp_add,exp_le_exp]
  have a : 2*s*t ≤ d*k := by
    unfold d
    rw [mul_assoc (2*s)]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hr).mpr (Nat.le_ceil _)) (by positivity)
  linarith

end
end TurmiteLean.Redraw.Probability.Rate

