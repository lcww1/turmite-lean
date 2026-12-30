import TurmiteLean.Highways.FaceParity.Mirror
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways Credit
namespace Words
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def LLLLLLLLLRLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
def RRRRRRRRRLRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
private def plan_LLLLLLLLLRLR : Plan LLLLLLLLLRLR where
  rate := 12
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, true][i]?.getD false
  bank := fun i => [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 62, 25][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRLR : Verdict LLLLLLLLLRLR RRRRRRRRRLRL 12 :=
  certify plan_LLLLLLLLLRLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
def RRRRRRRRRRLRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
private def plan_LLLLLLLLLLRLR : Plan LLLLLLLLLLRLR where
  rate := 7
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, true][i]?.getD false
  bank := fun i => [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 38, 16][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRLR : Verdict LLLLLLLLLLRLR RRRRRRRRRRLRL 7 :=
  certify plan_LLLLLLLLLLRLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLRLRL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
def RRRRRRRRRLRLR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
private def plan_LLLLLLLLLRLRL : Plan LLLLLLLLLRLRL where
  rate := 12
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, true, false][i]?.getD false
  bank := fun i => [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 62, 25, 0][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRLRL : Verdict LLLLLLLLLRLRL RRRRRRRRRLRLR 12 :=
  certify plan_LLLLLLLLLRLRL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLRLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
def RRRRRRRRRRRLRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
private def plan_LLLLLLLLLLLRLR : Plan LLLLLLLLLLLRLR where
  rate := 5
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, true, true][i]?.getD false
  bank := fun i => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 28, 12][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLRLR : Verdict LLLLLLLLLLLRLR RRRRRRRRRRRLRL 5 :=
  certify plan_LLLLLLLLLLLRLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRLRL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
def RRRRRRRRRRLRLR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
private def plan_LLLLLLLLLLRLRL : Plan LLLLLLLLLLRLRL where
  rate := 7
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, true, false][i]?.getD false
  bank := fun i => [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 38, 16, 1][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRLRL : Verdict LLLLLLLLLLRLRL RRRRRRRRRRLRLR 7 :=
  certify plan_LLLLLLLLLLRLRL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLRLRLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
def RRRRRRRRRLRLRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
private def plan_LLLLLLLLLRLRLL : Plan LLLLLLLLLRLRLL where
  rate := 12
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, true, false, false][i]?.getD false
  bank := fun i => [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 62, 25, 0, 11][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRLRLL : Verdict LLLLLLLLLRLRLL RRRRRRRRRLRLRR 12 :=
  certify plan_LLLLLLLLLRLRLL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLLRLR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right], by decide⟩
def RRRRRRRRRRRRLRL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left], by decide⟩
private def plan_LLLLLLLLLLLLRLR : Plan LLLLLLLLLLLLRLR where
  rate := 4
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true][i]?.getD false
  bank := fun i => [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 23, 10][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLLRLR : Verdict LLLLLLLLLLLLRLR RRRRRRRRRRRRLRL 4 :=
  certify plan_LLLLLLLLLLLLRLR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLRLRL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left], by decide⟩
def RRRRRRRRRRRLRLR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right], by decide⟩
private def plan_LLLLLLLLLLLRLRL : Plan LLLLLLLLLLLRLRL where
  rate := 5
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, true, true, false][i]?.getD false
  bank := fun i => [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 28, 12, 1][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLRLRL : Verdict LLLLLLLLLLLRLRL RRRRRRRRRRRLRLR 5 :=
  certify plan_LLLLLLLLLLLRLRL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLLRRRR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .right, .right], by decide⟩
def RRRRRRRRRRRLLLL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .left, .left], by decide⟩
private def plan_LLLLLLLLLLLRRRR : Plan LLLLLLLLLLLRRRR where
  rate := 15
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true][i]?.getD false
  bank := fun i => [0, 14, 28, 42, 56, 70, 84, 98, 112, 126, 140, 154, 108, 77, 31][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLLRRRR : Verdict LLLLLLLLLLLRRRR RRRRRRRRRRRLLLL 15 :=
  certify plan_LLLLLLLLLLLRRRR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRLRLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left], by decide⟩
def RRRRRRRRRRLRLRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right], by decide⟩
private def plan_LLLLLLLLLLRLRLL : Plan LLLLLLLLLLRLRLL where
  rate := 7
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, true, false, false][i]?.getD false
  bank := fun i => [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 38, 16, 1, 7][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRLRLL : Verdict LLLLLLLLLLRLRLL RRRRRRRRRRLRLRR 7 :=
  certify plan_LLLLLLLLLLRLRLL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLLRRLRR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .right, .right], by decide⟩
def RRRRRRRRRRLLRLL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .left, .left], by decide⟩
private def plan_LLLLLLLLLLRRLRR : Plan LLLLLLLLLLRRLRR where
  rate := 15
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true][i]?.getD false
  bank := fun i => [0, 14, 28, 42, 56, 70, 84, 98, 112, 126, 140, 94, 63, 77, 31][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLLRRLRR : Verdict LLLLLLLLLLRRLRR RRRRRRRRRRLLRLL 15 :=
  certify plan_LLLLLLLLLLRRLRR ⟨rfl, by decide +kernel⟩

def LLLLLLLLLRLRLLL : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .left, .right, .left, .left, .left], by decide⟩
def RRRRRRRRRLRLRRR : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .right, .left, .right, .right, .right], by decide⟩
private def plan_LLLLLLLLLRLRLLL : Plan LLLLLLLLLRLRLLL where
  rate := 12
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false][i]?.getD false
  bank := fun i => [0, 11, 22, 33, 44, 55, 66, 77, 88, 99, 62, 25, 0, 11, 22][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRLRLLL : Verdict LLLLLLLLLRLRLLL RRRRRRRRRLRLRRR 12 :=
  certify plan_LLLLLLLLLRLRLLL ⟨rfl, by decide +kernel⟩

def LLLLLLLLLRRLLRR : Word := ⟨[.left, .left, .left, .left, .left, .left, .left, .left, .left, .right, .right, .left, .left, .right, .right], by decide⟩
def RRRRRRRRRLLRRLL : Word := ⟨[.right, .right, .right, .right, .right, .right, .right, .right, .right, .left, .left, .right, .right, .left, .left], by decide⟩
private def plan_LLLLLLLLLRRLLRR : Plan LLLLLLLLLRRLLRR where
  rate := 15
  mark := fun i => [false, false, false, false, false, false, false, false, false, false, true, false, false, false, true][i]?.getD false
  bank := fun i => [0, 14, 28, 42, 56, 70, 84, 98, 112, 126, 80, 49, 63, 77, 31][i]?.getD 0
  start := rfl
  zero := rfl
  flip := by decide +kernel
  price := by decide +kernel

theorem check_LLLLLLLLLRRLLRR : Verdict LLLLLLLLLRRLLRR RRRRRRRRRLLRRLL 15 :=
  certify plan_LLLLLLLLLRRLLRR ⟨rfl, by decide +kernel⟩
end Words
end TurmiteLean.Highways.FaceParity
