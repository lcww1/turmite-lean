import TurmiteLean.Highways.FaceParity.Mirror
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways Credit
namespace Words
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def LLLLLLLLLLLLLRLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
def RRRRRRRRRRRRRLRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
private def plan_LLLLLLLLLLLLLRLR : Plan LLLLLLLLLLLLLRLR where
  rate := 4
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true][i]?.getD false
  bank := fun i => [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 26, 13][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLLLRLR : Verdict LLLLLLLLLLLLLRLR RRRRRRRRRRRRRLRL 4 :=
  certify plan_LLLLLLLLLLLLLRLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLLRLLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .left, .right], by decide⟩
def RRRRRRRRRRRRLRRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .right, .left], by decide⟩
private def plan_LLLLLLLLLLLLRLLR : Plan LLLLLLLLLLLLRLLR where
  rate := 16
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true][i]?.getD false
  bank := fun i => [0, 15, 30, 45, 60, 75, 90, 105, 120, 135, 150, 165, 180, 131, 82, 33][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLLRLLR : Verdict LLLLLLLLLLLLRLLR RRRRRRRRRRRRLRRL 16 :=
  certify plan_LLLLLLLLLLLLRLLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLLRLRL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
def RRRRRRRRRRRRLRLR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
private def plan_LLLLLLLLLLLLRLRL : Plan LLLLLLLLLLLLRLRL where
  rate := 4
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false][i]?.getD false
  bank := fun i => [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 23, 10, 1][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLLRLRL : Verdict LLLLLLLLLLLLRLRL RRRRRRRRRRRRLRLR 4 :=
  certify plan_LLLLLLLLLLLLRLRL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLRLRLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
def RRRRRRRRRRRLRLRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
private def plan_LLLLLLLLLLLRLRLL : Plan LLLLLLLLLLLRLRLL where
  rate := 5
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false][i]?.getD false
  bank := fun i => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 28, 12, 1, 5][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLRLRLL : Verdict LLLLLLLLLLLRLRLL RRRRRRRRRRRLRLRR 5 :=
  certify plan_LLLLLLLLLLLRLRLL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLRRLRR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right], by decide⟩
def RRRRRRRRRRRLLRLL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left], by decide⟩
private def plan_LLLLLLLLLLLRRLRR : Plan LLLLLLLLLLLRRLRR where
  rate := 8
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true][i]?.getD false
  bank := fun i => [0, 7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 52, 35, 42, 17][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLRRLRR : Verdict LLLLLLLLLLLRRLRR RRRRRRRRRRRLLRLL 8 :=
  certify plan_LLLLLLLLLLLRRLRR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRLRLLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left], by decide⟩
def RRRRRRRRRRLRLRRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right], by decide⟩
private def plan_LLLLLLLLLLRLRLLL : Plan LLLLLLLLLLRLRLLL where
  rate := 7
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false][i]?.getD false
  bank := fun i => [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 38, 16, 1, 7, 13][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRLRLLL : Verdict LLLLLLLLLLRLRLLL RRRRRRRRRRLRLRRR 7 :=
  certify plan_LLLLLLLLLLRLRLLL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRRLRRL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right, .left], by decide⟩
def RRRRRRRRRRLLRLLR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left, .right], by decide⟩
private def plan_LLLLLLLLLLRRLRRL : Plan LLLLLLLLLLRRLRRL where
  rate := 15
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false][i]?.getD false
  bank := fun i => [0, 14, 28, 42, 56, 70, 84, 98, 112, 126, 140, 94, 63, 77, 31, 0][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRRLRRL : Verdict LLLLLLLLLLRRLRRL RRRRRRRRRRLLRLLR 15 :=
  certify plan_LLLLLLLLLLRRLRRL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLRLRLLLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left, .left], by decide⟩
def RRRRRRRRRLRLRRRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right, .right], by decide⟩
private def plan_LLLLLLLLLRLRLLLL : Plan LLLLLLLLLRLRLLLL where
  rate := 12
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false][i]?.getD false
  bank := fun i => [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 62, 25, 0, 11, 22, 33][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRLRLLLL : Verdict LLLLLLLLLRLRLLLL RRRRRRRRRLRLRRRR 12 :=
  certify plan_LLLLLLLLLRLRLLLL ⟨rfl, by decide +kernel⟩
end Words
end TurmiteLean.Highways.FaceParity
