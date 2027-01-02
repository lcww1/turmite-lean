import Result193

open WordAnt
namespace RoomBound

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def TileBounds (moves r : ℕ) : Prop := ∀ (x : Site) (d : Dir),
    reach RRRLL (blank 5 x d) moves ≤ r ∧
    ∀ t ≤ moves, distInf (run RRRLL (blank 5 x d) t).site x ≤ r + 1

theorem tileDeadline (m r : ℕ) (h : m < Ridge.deadline (r+2)) : TileBounds m (r+1) :=
  fun x d => tileHorizons r x d m h

theorem tileExamples :
    TileBounds (10^6) 67 ∧ TileBounds (10^9) 130 ∧ TileBounds (10^12) 193 ∧
    TileBounds (10^15) 256 ∧ TileBounds (10^18) 320 ∧ TileBounds (10^21) 383 ∧ TileBounds (10^30) 573 := by
  refine ⟨tileDeadline _ 66 ?_, tileDeadline _ 129 ?_, tileDeadline _ 192 ?_,
    tileDeadline _ 255 ?_, tileDeadline _ 319 ?_, tileDeadline _ 382 ?_, tileDeadline _ 572 ?_⟩ <;>
    decide +kernel

theorem deadline193 : Ridge.deadline 193 = 948453371855 := by decide +kernel
end RoomBound

#check RoomBound.room193
#check RoomBound.head194
#check RoomBound.longer193
#check RoomBound.tileExamples
#print axioms WordAnt.Ridge.twoLines
#print axioms RoomBound.tileExamples
#print axioms RoomBound.deadline193
