import Bias.DriftSum
import Bias.Radius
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


def rect (i : ℕ) : Finset Cell :=
  Finset.Icc (-(i:ℤ)) ((i:ℤ)+1) ×ˢ Finset.Icc 0 (i:ℤ)

def rim : ℕ → Finset Cell
  | 0 => rect 0
  | i+1 => rect (i+1) \ rect i

theorem rectCard (i : ℕ) : (rect i).card = 2*(i+1)^2 := by
  rw [rect,Finset.card_product,Int.card_Icc,Int.card_Icc]
  rw [show (↑i+1+1- -(↑i : ℤ)).toNat = 2*i+2 by omega,
    show ((i:ℤ)+1-0).toNat = i+1 by omega]
  ring

theorem rimCard (i : ℕ) : (rim i).card = 4*i+2 := by
  cases i with
  | zero => simp [rim,rectCard]
  | succ n =>
    have s : rect n ⊆ rect (n+1) := by
      intro p
      simp only [rect,Finset.mem_product,Finset.mem_Icc];omega
    rw [rim,Finset.card_sdiff_of_subset s,rectCard,rectCard]
    have e : 2*(n+1+1)^2 = 2*(n+1)^2 + (4*(n+1)+2) := by ring
    omega

/-- Two credits for each fresh sign on this ring. Any unused turn is
subtracted at the terminal mask when calculating the signed rotation. -/
def volume (S : Finset Cell) : ℕ → Mask → Weather → ℝ
  | 0,_,_ => 0
  | n+1,x,w => (∑ c ∈ S, if freshHit x c (w 0) then (2:ℝ) else 0) +
      volume S n (advance x (w 0)) (rest w)

def paidTurns (r : Rotor) (S : Finset Cell) : ℕ → Mask → Weather → ℝ
  | 0,_,_ => 0
  | n+1,x,w => (∑ c ∈ S, if freshHit x c (w 0) then 2*signed r (w 0 c) else 0) +
      paidTurns r S n (advance x (w 0)) (rest w)

def stopMask : ℕ → Mask → Weather → Mask
  | 0,x,_ => x
  | n+1,x,w => stopMask n (advance x (w 0)) (rest w)

def leftOver (r : Rotor) (S : Finset Cell) (x : Mask) : ℝ :=
  ∑ c ∈ S, if pinned c x then signed r (fixedLocks x c) else 0

def ringTurn (r : Rotor) (S : Finset Cell) (n : ℕ) (w : Weather) :=
  paidTurns r S n ∅ w - leftOver r S (stopMask n ∅ w)

def totalIn (k : ℕ) (w : Weather) (i : ℕ) :=
  ∑ j ∈ Finset.range i, volume (rim j) k ∅ w

theorem traffic (k : ℕ) (w : Weather) (i : ℕ) :
    visits (totalIn k w) i = volume (rim i) k ∅ w := by
  simp [visits,totalIn,Finset.sum_range_succ]

theorem turnSum (r : Rotor) (d : ℝ) (S : Finset Cell) (k : ℕ) (x : Mask) (w : Weather) :
    d/2 * volume S k x w = paidTurns r S k x w + receipts r d S k x w := by
  induction k generalizing x w with
  | zero => simp [volume,paidTurns,receipts]
  | succ n ih =>
    rw [volume,paidTurns,receipts,mul_add,ih,add_add_add_comm
      (∑ c ∈ S, if freshHit x c (w 0) then 2*signed r (w 0 c) else 0) _ _ _]
    congr 1
    rw [receipt,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split <;> ring

theorem paidLower (r : Rotor) (d : ℝ) (S : Finset Cell) (k : ℕ) (w : Weather) :
    d/2 * volume S k ∅ w ≤ ringTurn r S k w + (receipts r d S k ∅ w + S.card) := by
  have b (x) : leftOver r S x ≤ S.card := by
    unfold leftOver
    refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
    intro c _
    unfold signed
    split_ifs <;>norm_num
  rw [turnSum r,ringTurn]
  linarith [b (stopMask k ∅ w)]

end
end TurmiteLean.Redraw.Probability.Bias
