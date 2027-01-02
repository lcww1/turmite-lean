import Result194
import Rate

open WordAnt
namespace RoomBound
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Every table entry controls both displacements for the full prefix. -/
def Bounds (moves r : ℕ) : Prop := ∀ (x : Site) (d : Dir),
    reach RRRLL (blank 5 x d) moves ≤ r ∧
    ∀ t ≤ moves, distInf (run RRRLL (blank 5 x d) t).site x ≤ r + 1

theorem fromDeadline (m r : ℕ) (h : m < Horizon.deadline (r+2)) : Bounds m (r+1) :=
  fun x d => allHorizons r x d m h

theorem examples :
    Bounds (10^6) 68 ∧ Bounds (10^9) 131 ∧ Bounds (10^12) 194 ∧
    Bounds (10^15) 258 ∧ Bounds (10^18) 321 ∧ Bounds (10^21) 384 ∧ Bounds (10^30) 574 := by
  refine ⟨fromDeadline _ 67 ?_, fromDeadline _ 130 ?_, fromDeadline _ 193 ?_,
    fromDeadline _ 257 ?_, fromDeadline _ 320 ?_, fromDeadline _ 383 ?_, fromDeadline _ 573 ?_⟩ <;>
    decide +kernel

theorem previousDeadline : Horizon.deadline 194 = 921740780459 := by decide +kernel
end RoomBound

#check RoomBound.allHorizons
#check RoomBound.examples
#check WordAnt.Horizon.deadlineGrowth
#print axioms RoomBound.examples
#print axioms RoomBound.previousDeadline
