import Opposite
import SinglePrices
namespace Corners

def price (p t : Nat) :=
  let j := 3*p+t
  (costBlock (j/375) >>> (6*(j%375))) % 64
def extra (s : Run) := 2*s.x + 2*(s.g-s.e1) + s.y + (s.g-s.e3) + s.w1
def fee (c : Count) := 2*c.x + 2*c.m1 + c.y + c.m3 + c.w1
def checkOne (p t : Nat) : Bool :=
  let z := price p t
  z == 0 || entries.all fun i =>
    let s := run p i
    let v := price s.p (min 2 (t + bit (s.a=2)))
    v != 0 && v + bit (s.a≠0) ≤ z + extra s

def onePhase (p : Nat) := (List.range 3).all (checkOne p)
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem oneTable : (List.range 625).all onePhase = true := by decide +kernel

theorem pushSum (a : Nat) (u : List Nat) : (push a u).sum = u.sum + bit (a=2) := by
  by_cases h : a=0
  · subst a; simp [push,bit]
  · simp [push,h,Nat.add_comm]
theorem pushLen (a : Nat) (u : List Nat) :
    (push a u).length = u.length + bit (a≠0) := by
  by_cases h : a=0 <;> simp [h,push,bit]

def singleInv (p : Nat) (c : Count) :=
  let z := price p (min 2 c.u.sum)
  z ≠ 0 ∧ z + c.u.length ≤ 8 + fee c

theorem singleSafe {p c} (h : Path p c) : singleInv p c := by
  induction h with
  | nil => unfold singleInv; decide +kernel
  | @snoc p c i prev hi ih =>
    have a := List.all_eq_true.mp oneTable p (List.mem_range.mpr (safe prev).1)
    have b := List.all_eq_true.mp a (min 2 c.u.sum) (List.mem_range.mpr (by omega))
    simp only [singleInv] at ih ⊢
    simp only [checkOne,Bool.or_eq_true,beq_iff_eq,ih.1,false_or] at b
    have v := List.all_eq_true.mp b i hi
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at v
    rw [show min 2 (min 2 c.u.sum + bit ((run p i).a=2)) =
      min 2 (c.u.sum + bit ((run p i).a=2)) by omega] at v
    simp only [fee,add,pushSum,pushLen] at ih ⊢
    unfold extra at v
    exact ⟨v.1,by omega⟩

theorem single {c} (h : Path finish c) (two : 2 ≤ c.u.sum) :
    21+c.u.length ≤ fee c := by
  have a := singleSafe h
  simp only [singleInv, Nat.min_eq_left two, show price finish 2 = 29 by decide +kernel] at a
  omega

#print axioms single
end Corners
