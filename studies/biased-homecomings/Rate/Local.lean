import Rate.Ladder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- At a cut tile, a return from the side selected by b gives two turns.
A return on the unused side closes a loop and doubles the weight. -/
def visits (b : Bool) : ℝ := if b then 2 else 1

theorem cancellation (r l : Bool) (w : ℝ) :
    w * visits l * visits r + w * visits r * (-visits l) = 0 := by ring

/-- Signed entries of an ordered list of four ports. The R pairing sends
each incoming leg to the next leg cyclically, L to the preceding leg. -/
def nextSign (i : Fin 4) : ℤ := if i.val = 3 then -1 else 1
def prevSign (i : Fin 4) : ℤ := if i.val = 0 then 1 else -1
theorem fourLegs : ∀ i : Fin 4, prevSign i ≤ nextSign i := by decide

/-- Unmarked probability in the even sector. Joining two passages into a
single strand removes a fair comparison if a closed strand was involved. -/
def freeChance (distinct closed : Bool) : ℝ := if distinct && closed then 1/2 else 1

theorem fairOdds {p q : ℝ} (d c e f : Bool)
    (bal : p * freeChance d c = q * freeChance e f) :
    p = q * (if d && c then 2 else 1) / (if e && f then 2 else 1) := by
  unfold freeChance at bal
  split_ifs at * <;> linarith

/-- The sign computed in the remaining field agrees with any finite terminating trace. -/
def readsExit (w : Field) (s : ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℤ), walk w n 0 0 0 1 = some x → s = if x > 0 then 1 else -1

theorem forceGap (h : ℕ) (odd : Bool) (lo hi : Field) (l r : ℝ)
    (a : strip lo h) (b : strip hi h) (c : cap lo h odd) (d : cap hi h odd)
    (e : markedTurn lo h odd = false) (f : markedTurn hi h odd = true)
    (g : readsExit lo l) (k : readsExit hi r) : r - l = 2 := by
  have x := g _ _ (pivotal lo h odd a c)
  have y := k _ _ (pivotal hi h odd b d)
  rw [x,y,e,f]
  norm_num [dir]

theorem transmit {δ : ℝ} (loss : ℕ → ℝ)
    (start : δ ≤ loss 0) (survives : ∀ i, loss i / 3 ≤ loss (i+1)) (n : ℕ) :
    δ * (1/3 : ℝ)^n ≤ loss n := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    linarith [survives n]

/-- Expectation gap for any coupling with nonnegative gap and a forced event.
'loss' records the probability of keeping the target discrepancy and
forcing the first i other tiles. It may be held fixed after the final update. -/
theorem coupling {ι : Type*} [Fintype ι] (m l r : ι → ℝ) (hit : ι → Bool)
    (hm : ∀ i, 0 ≤ m i) (order : ∀ i, l i ≤ r i)
    (success : ∀ i, hit i = true → r i - l i = 2)
    (loss : ℕ → ℝ) {δ : ℝ} (start : δ ≤ loss 0)
    (survive : ∀ i, loss i / 3 ≤ loss (i+1)) (n : ℕ)
    (fin : loss n ≤ ∑ i, if hit i then m i else 0) :
    2 * (δ * (1/3 : ℝ)^n) ≤ (∑ i, m i * r i) - ∑ i, m i * l i := by
  apply le_trans (mul_le_mul_of_nonneg_left ((transmit loss start survive n).trans fin)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  by_cases e : hit i = true
  · rw [ite_eq_left e,success i e,mul_comm]
  · rw [ite_eq_right e,mul_zero]
    exact mul_nonneg (hm i) (sub_nonneg.mpr (order i))

end
end TurmiteLean.Redraw.Probability.Rate

