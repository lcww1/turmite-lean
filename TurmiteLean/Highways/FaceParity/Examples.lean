import TurmiteLean.Highways.FaceParity.Record
import TurmiteLean.Highways.FaceParity.Witnesses

/- Generated from literal words by studies/face-parity/decay.py.
   The kernel checks the spelling, reflection and prefix test for each pair. -/
namespace TurmiteLean.Highways.FaceParity.LocalDecay
open TurmiteLean TurmiteLean.Highways Credit
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def Checked (l r : String) (a d : Nat) : Prop :=
  ∃ w v, Witnesses.spelling w = l ∧ Witnesses.spelling v = r ∧ Bounds w v a d

theorem pair_LLLLLLRR : Checked "LLLLLLRR" "RRRRRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRR : Checked "LLLLLLLRR" "RRRRRRRLL" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRL : Checked "LLLLLLRRL" "RRRRRRLLR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRR : Checked "LLLLLLLLRR" "RRRRRRRRLL" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRL : Checked "LLLLLLLRRL" "RRRRRRRLLR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLL : Checked "LLLLLLRRLL" "RRRRRRLLRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRR : Checked "LLLLLLLLLRR" "RRRRRRRRRLL" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRL : Checked "LLLLLLLLRRL" "RRRRRRRRLLR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLL : Checked "LLLLLLLRRLL" "RRRRRRRLLRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLL : Checked "LLLLLLRRLLL" "RRRRRRLLRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRR : Checked "LLLLLLLLLLRR" "RRRRRRRRRRLL" 7 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRLR : Checked "LLLLLLLLLRLR" "RRRRRRRRRLRL" 11 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRL : Checked "LLLLLLLLLRRL" "RRRRRRRRRLLR" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLL : Checked "LLLLLLLLRRLL" "RRRRRRRRLLRR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLL : Checked "LLLLLLLRRLLL" "RRRRRRRLLRRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLL : Checked "LLLLLLRRLLLL" "RRRRRRLLRRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRR : Checked "LLLLLLLLLLLRR" "RRRRRRRRRRRLL" 7 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRLR : Checked "LLLLLLLLLLRLR" "RRRRRRRRRRLRL" 11 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRL : Checked "LLLLLLLLLLRRL" "RRRRRRRRRRLLR" 7 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRLRL : Checked "LLLLLLLLLRLRL" "RRRRRRRRRLRLR" 11 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLL : Checked "LLLLLLLLLRRLL" "RRRRRRRRRLLRR" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLL : Checked "LLLLLLLLRRLLL" "RRRRRRRRLLRRR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLL : Checked "LLLLLLLRRLLLL" "RRRRRRRLLRRRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLL : Checked "LLLLLLRRLLLLL" "RRRRRRLLRRRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRR : Checked "LLLLLLLLLLLLRR" "RRRRRRRRRRRRLL" 1 2 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRLR : Checked "LLLLLLLLLLLRLR" "RRRRRRRRRRRLRL" 11 14 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRL : Checked "LLLLLLLLLLLRRL" "RRRRRRRRRRRLLR" 7 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRLRL : Checked "LLLLLLLLLLRLRL" "RRRRRRRRRRLRLR" 11 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLL : Checked "LLLLLLLLLLRRLL" "RRRRRRRRRRLLRR" 7 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRLRLL : Checked "LLLLLLLLLRLRLL" "RRRRRRRRRLRLRR" 11 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLL : Checked "LLLLLLLLLRRLLL" "RRRRRRRRRLLRRR" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLL : Checked "LLLLLLLLRRLLLL" "RRRRRRRRLLRRRR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLL : Checked "LLLLLLLRRLLLLL" "RRRRRRRLLRRRRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLL : Checked "LLLLLLRRLLLLLL" "RRRRRRLLRRRRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLLRR : Checked "LLLLLLLLLLLLLRR" "RRRRRRRRRRRRRLL" 7 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRLR : Checked "LLLLLLLLLLLLRLR" "RRRRRRRRRRRRLRL" 11 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRRL : Checked "LLLLLLLLLLLLRRL" "RRRRRRRRRRRRLLR" 1 2 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRLRL : Checked "LLLLLLLLLLLRLRL" "RRRRRRRRRRRLRLR" 11 14 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRLL : Checked "LLLLLLLLLLLRRLL" "RRRRRRRRRRRLLRR" 7 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRRR : Checked "LLLLLLLLLLLRRRR" "RRRRRRRRRRRLLLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRLRLL : Checked "LLLLLLLLLLRLRLL" "RRRRRRRRRRLRLRR" 11 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLLL : Checked "LLLLLLLLLLRRLLL" "RRRRRRRRRRLLRRR" 7 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLRR : Checked "LLLLLLLLLLRRLRR" "RRRRRRRRRRLLRLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRLRLLL : Checked "LLLLLLLLLRLRLLL" "RRRRRRRRRLRLRRR" 11 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLLL : Checked "LLLLLLLLLRRLLLL" "RRRRRRRRRLLRRRR" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLRR : Checked "LLLLLLLLLRRLLRR" "RRRRRRRRRLLRRLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLLL : Checked "LLLLLLLLRRLLLLL" "RRRRRRRRLLRRRRR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLRR : Checked "LLLLLLLLRRLLLRR" "RRRRRRRRLLRRRLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLLL : Checked "LLLLLLLRRLLLLLL" "RRRRRRRLLRRRRRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLRR : Checked "LLLLLLLRRLLLLRR" "RRRRRRRLLRRRRLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLLL : Checked "LLLLLLRRLLLLLLL" "RRRRRRLLRRRRRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLRR : Checked "LLLLLLRRLLLLLRR" "RRRRRRLLRRRRRLL" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLLLRR : Checked "LLLLLLLLLLLLLLRR" "RRRRRRRRRRRRRRLL" 7 16 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLLRLR : Checked "LLLLLLLLLLLLLRLR" "RRRRRRRRRRRRRLRL" 11 16 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLLRRL : Checked "LLLLLLLLLLLLLRRL" "RRRRRRRRRRRRRLLR" 7 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRLLR : Checked "LLLLLLLLLLLLRLLR" "RRRRRRRRRRRRLRRL" 15 16 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .left, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .right, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRLRL : Checked "LLLLLLLLLLLLRLRL" "RRRRRRRRRRRRLRLR" 11 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRRLL : Checked "LLLLLLLLLLLLRRLL" "RRRRRRRRRRRRLLRR" 1 2 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLLRRRR : Checked "LLLLLLLLLLLLRRRR" "RRRRRRRRRRRRLLLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRLRLL : Checked "LLLLLLLLLLLRLRLL" "RRRRRRRRRRRLRLRR" 11 14 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRLLL : Checked "LLLLLLLLLLLRRLLL" "RRRRRRRRRRRLLRRR" 7 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRLRR : Checked "LLLLLLLLLLLRRLRR" "RRRRRRRRRRRLLRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLLRRRRL : Checked "LLLLLLLLLLLRRRRL" "RRRRRRRRRRRLLLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRLRLLL : Checked "LLLLLLLLLLRLRLLL" "RRRRRRRRRRLRLRRR" 11 13 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLLLL : Checked "LLLLLLLLLLRRLLLL" "RRRRRRRRRRLLRRRR" 7 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLLRR : Checked "LLLLLLLLLLRRLLRR" "RRRRRRRRRRLLRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLLRRLRRL : Checked "LLLLLLLLLLRRLRRL" "RRRRRRRRRRLLRLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRLRLLLL : Checked "LLLLLLLLLRLRLLLL" "RRRRRRRRRLRLRRRR" 11 12 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLLLL : Checked "LLLLLLLLLRRLLLLL" "RRRRRRRRRLLRRRRR" 7 11 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLLRR : Checked "LLLLLLLLLRRLLLRR" "RRRRRRRRRLLRRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLLRRLLRRL : Checked "LLLLLLLLLRRLLRRL" "RRRRRRRRRLLRRLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLLLL : Checked "LLLLLLLLRRLLLLLL" "RRRRRRRRLLRRRRRR" 7 10 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLLRR : Checked "LLLLLLLLRRLLLLRR" "RRRRRRRRLLRRRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLLRRLLLRRL : Checked "LLLLLLLLRRLLLRRL" "RRRRRRRRLLRRRLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLLLL : Checked "LLLLLLLRRLLLLLLL" "RRRRRRRLLRRRRRRR" 7 9 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLLRR : Checked "LLLLLLLRRLLLLLRR" "RRRRRRRLLRRRRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLLRRLLLLRRL : Checked "LLLLLLLRRLLLLRRL" "RRRRRRRLLRRRRLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLLLL : Checked "LLLLLLRRLLLLLLLL" "RRRRRRLLRRRRRRRR" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left, .left, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right, .right, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLLRR : Checked "LLLLLLRRLLLLLLRR" "RRRRRRLLRRRRRRLL" 7 8 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .left, .right, .right], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .right, .left, .left], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem pair_LLLLLLRRLLLLLRRL : Checked "LLLLLLRRLLLLLRRL" "RRRRRRLLRRRRRLLR" 14 15 := by
  let w : Word := ⟨[.left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .left, .left, .left, .right, .right, .left], by decide⟩
  let v : Word := ⟨[.right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .right, .right, .right, .left, .left, .right], by decide⟩
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

theorem allEighty :
    Checked "LLLLLLRR" "RRRRRRLL" 7 8 ∧
    Checked "LLLLLLLRR" "RRRRRRRLL" 7 9 ∧
    Checked "LLLLLLRRL" "RRRRRRLLR" 7 8 ∧
    Checked "LLLLLLLLRR" "RRRRRRRRLL" 7 10 ∧
    Checked "LLLLLLLRRL" "RRRRRRRLLR" 7 9 ∧
    Checked "LLLLLLRRLL" "RRRRRRLLRR" 7 8 ∧
    Checked "LLLLLLLLLRR" "RRRRRRRRRLL" 7 11 ∧
    Checked "LLLLLLLLRRL" "RRRRRRRRLLR" 7 10 ∧
    Checked "LLLLLLLRRLL" "RRRRRRRLLRR" 7 9 ∧
    Checked "LLLLLLRRLLL" "RRRRRRLLRRR" 7 8 ∧
    Checked "LLLLLLLLLLRR" "RRRRRRRRRRLL" 7 12 ∧
    Checked "LLLLLLLLLRLR" "RRRRRRRRRLRL" 11 12 ∧
    Checked "LLLLLLLLLRRL" "RRRRRRRRRLLR" 7 11 ∧
    Checked "LLLLLLLLRRLL" "RRRRRRRRLLRR" 7 10 ∧
    Checked "LLLLLLLRRLLL" "RRRRRRRLLRRR" 7 9 ∧
    Checked "LLLLLLRRLLLL" "RRRRRRLLRRRR" 7 8 ∧
    Checked "LLLLLLLLLLLRR" "RRRRRRRRRRRLL" 7 13 ∧
    Checked "LLLLLLLLLLRLR" "RRRRRRRRRRLRL" 11 13 ∧
    Checked "LLLLLLLLLLRRL" "RRRRRRRRRRLLR" 7 12 ∧
    Checked "LLLLLLLLLRLRL" "RRRRRRRRRLRLR" 11 12 ∧
    Checked "LLLLLLLLLRRLL" "RRRRRRRRRLLRR" 7 11 ∧
    Checked "LLLLLLLLRRLLL" "RRRRRRRRLLRRR" 7 10 ∧
    Checked "LLLLLLLRRLLLL" "RRRRRRRLLRRRR" 7 9 ∧
    Checked "LLLLLLRRLLLLL" "RRRRRRLLRRRRR" 7 8 ∧
    Checked "LLLLLLLLLLLLRR" "RRRRRRRRRRRRLL" 1 2 ∧
    Checked "LLLLLLLLLLLRLR" "RRRRRRRRRRRLRL" 11 14 ∧
    Checked "LLLLLLLLLLLRRL" "RRRRRRRRRRRLLR" 7 13 ∧
    Checked "LLLLLLLLLLRLRL" "RRRRRRRRRRLRLR" 11 13 ∧
    Checked "LLLLLLLLLLRRLL" "RRRRRRRRRRLLRR" 7 12 ∧
    Checked "LLLLLLLLLRLRLL" "RRRRRRRRRLRLRR" 11 12 ∧
    Checked "LLLLLLLLLRRLLL" "RRRRRRRRRLLRRR" 7 11 ∧
    Checked "LLLLLLLLRRLLLL" "RRRRRRRRLLRRRR" 7 10 ∧
    Checked "LLLLLLLRRLLLLL" "RRRRRRRLLRRRRR" 7 9 ∧
    Checked "LLLLLLRRLLLLLL" "RRRRRRLLRRRRRR" 7 8 ∧
    Checked "LLLLLLLLLLLLLRR" "RRRRRRRRRRRRRLL" 7 15 ∧
    Checked "LLLLLLLLLLLLRLR" "RRRRRRRRRRRRLRL" 11 15 ∧
    Checked "LLLLLLLLLLLLRRL" "RRRRRRRRRRRRLLR" 1 2 ∧
    Checked "LLLLLLLLLLLRLRL" "RRRRRRRRRRRLRLR" 11 14 ∧
    Checked "LLLLLLLLLLLRRLL" "RRRRRRRRRRRLLRR" 7 13 ∧
    Checked "LLLLLLLLLLLRRRR" "RRRRRRRRRRRLLLL" 14 15 ∧
    Checked "LLLLLLLLLLRLRLL" "RRRRRRRRRRLRLRR" 11 13 ∧
    Checked "LLLLLLLLLLRRLLL" "RRRRRRRRRRLLRRR" 7 12 ∧
    Checked "LLLLLLLLLLRRLRR" "RRRRRRRRRRLLRLL" 14 15 ∧
    Checked "LLLLLLLLLRLRLLL" "RRRRRRRRRLRLRRR" 11 12 ∧
    Checked "LLLLLLLLLRRLLLL" "RRRRRRRRRLLRRRR" 7 11 ∧
    Checked "LLLLLLLLLRRLLRR" "RRRRRRRRRLLRRLL" 14 15 ∧
    Checked "LLLLLLLLRRLLLLL" "RRRRRRRRLLRRRRR" 7 10 ∧
    Checked "LLLLLLLLRRLLLRR" "RRRRRRRRLLRRRLL" 14 15 ∧
    Checked "LLLLLLLRRLLLLLL" "RRRRRRRLLRRRRRR" 7 9 ∧
    Checked "LLLLLLLRRLLLLRR" "RRRRRRRLLRRRRLL" 14 15 ∧
    Checked "LLLLLLRRLLLLLLL" "RRRRRRLLRRRRRRR" 7 8 ∧
    Checked "LLLLLLRRLLLLLRR" "RRRRRRLLRRRRRLL" 14 15 ∧
    Checked "LLLLLLLLLLLLLLRR" "RRRRRRRRRRRRRRLL" 7 16 ∧
    Checked "LLLLLLLLLLLLLRLR" "RRRRRRRRRRRRRLRL" 11 16 ∧
    Checked "LLLLLLLLLLLLLRRL" "RRRRRRRRRRRRRLLR" 7 15 ∧
    Checked "LLLLLLLLLLLLRLLR" "RRRRRRRRRRRRLRRL" 15 16 ∧
    Checked "LLLLLLLLLLLLRLRL" "RRRRRRRRRRRRLRLR" 11 15 ∧
    Checked "LLLLLLLLLLLLRRLL" "RRRRRRRRRRRRLLRR" 1 2 ∧
    Checked "LLLLLLLLLLLLRRRR" "RRRRRRRRRRRRLLLL" 7 8 ∧
    Checked "LLLLLLLLLLLRLRLL" "RRRRRRRRRRRLRLRR" 11 14 ∧
    Checked "LLLLLLLLLLLRRLLL" "RRRRRRRRRRRLLRRR" 7 13 ∧
    Checked "LLLLLLLLLLLRRLRR" "RRRRRRRRRRRLLRLL" 7 8 ∧
    Checked "LLLLLLLLLLLRRRRL" "RRRRRRRRRRRLLLLR" 14 15 ∧
    Checked "LLLLLLLLLLRLRLLL" "RRRRRRRRRRLRLRRR" 11 13 ∧
    Checked "LLLLLLLLLLRRLLLL" "RRRRRRRRRRLLRRRR" 7 12 ∧
    Checked "LLLLLLLLLLRRLLRR" "RRRRRRRRRRLLRRLL" 7 8 ∧
    Checked "LLLLLLLLLLRRLRRL" "RRRRRRRRRRLLRLLR" 14 15 ∧
    Checked "LLLLLLLLLRLRLLLL" "RRRRRRRRRLRLRRRR" 11 12 ∧
    Checked "LLLLLLLLLRRLLLLL" "RRRRRRRRRLLRRRRR" 7 11 ∧
    Checked "LLLLLLLLLRRLLLRR" "RRRRRRRRRLLRRRLL" 7 8 ∧
    Checked "LLLLLLLLLRRLLRRL" "RRRRRRRRRLLRRLLR" 14 15 ∧
    Checked "LLLLLLLLRRLLLLLL" "RRRRRRRRLLRRRRRR" 7 10 ∧
    Checked "LLLLLLLLRRLLLLRR" "RRRRRRRRLLRRRRLL" 7 8 ∧
    Checked "LLLLLLLLRRLLLRRL" "RRRRRRRRLLRRRLLR" 14 15 ∧
    Checked "LLLLLLLRRLLLLLLL" "RRRRRRRLLRRRRRRR" 7 9 ∧
    Checked "LLLLLLLRRLLLLLRR" "RRRRRRRLLRRRRRLL" 7 8 ∧
    Checked "LLLLLLLRRLLLLRRL" "RRRRRRRLLRRRRLLR" 14 15 ∧
    Checked "LLLLLLRRLLLLLLLL" "RRRRRRLLRRRRRRRR" 7 8 ∧
    Checked "LLLLLLRRLLLLLLRR" "RRRRRRLLRRRRRRLL" 7 8 ∧
    Checked "LLLLLLRRLLLLLRRL" "RRRRRRLLRRRRRLLR" 14 15 :=
  ⟨pair_LLLLLLRR,
   pair_LLLLLLLRR,
   pair_LLLLLLRRL,
   pair_LLLLLLLLRR,
   pair_LLLLLLLRRL,
   pair_LLLLLLRRLL,
   pair_LLLLLLLLLRR,
   pair_LLLLLLLLRRL,
   pair_LLLLLLLRRLL,
   pair_LLLLLLRRLLL,
   pair_LLLLLLLLLLRR,
   pair_LLLLLLLLLRLR,
   pair_LLLLLLLLLRRL,
   pair_LLLLLLLLRRLL,
   pair_LLLLLLLRRLLL,
   pair_LLLLLLRRLLLL,
   pair_LLLLLLLLLLLRR,
   pair_LLLLLLLLLLRLR,
   pair_LLLLLLLLLLRRL,
   pair_LLLLLLLLLRLRL,
   pair_LLLLLLLLLRRLL,
   pair_LLLLLLLLRRLLL,
   pair_LLLLLLLRRLLLL,
   pair_LLLLLLRRLLLLL,
   pair_LLLLLLLLLLLLRR,
   pair_LLLLLLLLLLLRLR,
   pair_LLLLLLLLLLLRRL,
   pair_LLLLLLLLLLRLRL,
   pair_LLLLLLLLLLRRLL,
   pair_LLLLLLLLLRLRLL,
   pair_LLLLLLLLLRRLLL,
   pair_LLLLLLLLRRLLLL,
   pair_LLLLLLLRRLLLLL,
   pair_LLLLLLRRLLLLLL,
   pair_LLLLLLLLLLLLLRR,
   pair_LLLLLLLLLLLLRLR,
   pair_LLLLLLLLLLLLRRL,
   pair_LLLLLLLLLLLRLRL,
   pair_LLLLLLLLLLLRRLL,
   pair_LLLLLLLLLLLRRRR,
   pair_LLLLLLLLLLRLRLL,
   pair_LLLLLLLLLLRRLLL,
   pair_LLLLLLLLLLRRLRR,
   pair_LLLLLLLLLRLRLLL,
   pair_LLLLLLLLLRRLLLL,
   pair_LLLLLLLLLRRLLRR,
   pair_LLLLLLLLRRLLLLL,
   pair_LLLLLLLLRRLLLRR,
   pair_LLLLLLLRRLLLLLL,
   pair_LLLLLLLRRLLLLRR,
   pair_LLLLLLRRLLLLLLL,
   pair_LLLLLLRRLLLLLRR,
   pair_LLLLLLLLLLLLLLRR,
   pair_LLLLLLLLLLLLLRLR,
   pair_LLLLLLLLLLLLLRRL,
   pair_LLLLLLLLLLLLRLLR,
   pair_LLLLLLLLLLLLRLRL,
   pair_LLLLLLLLLLLLRRLL,
   pair_LLLLLLLLLLLLRRRR,
   pair_LLLLLLLLLLLRLRLL,
   pair_LLLLLLLLLLLRRLLL,
   pair_LLLLLLLLLLLRRLRR,
   pair_LLLLLLLLLLLRRRRL,
   pair_LLLLLLLLLLRLRLLL,
   pair_LLLLLLLLLLRRLLLL,
   pair_LLLLLLLLLLRRLLRR,
   pair_LLLLLLLLLLRRLRRL,
   pair_LLLLLLLLLRLRLLLL,
   pair_LLLLLLLLLRRLLLLL,
   pair_LLLLLLLLLRRLLLRR,
   pair_LLLLLLLLLRRLLRRL,
   pair_LLLLLLLLRRLLLLLL,
   pair_LLLLLLLLRRLLLLRR,
   pair_LLLLLLLLRRLLLRRL,
   pair_LLLLLLLRRLLLLLLL,
   pair_LLLLLLLRRLLLLLRR,
   pair_LLLLLLLRRLLLLRRL,
   pair_LLLLLLRRLLLLLLLL,
   pair_LLLLLLRRLLLLLLRR,
   pair_LLLLLLRRLLLLLRRL⟩

end TurmiteLean.Highways.FaceParity.LocalDecay
