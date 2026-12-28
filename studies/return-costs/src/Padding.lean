import Drive
/-!
Silent extension on three consecutive controller-column rows. In each
triple only the highest colour will be used by the next triple. Coordinates
are relative to the new even start. Each driver reset is external.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Padding
open Memory Short Drive

abbrev Triple := Nat × Nat × Nat
def input (s : Triple) : Option Triple :=
  let (a,b,c) := s
  let e := Parity.turn (letter LLRRL b) .east
  let v := neighbour (0,0) e
  if v = (0,1) ∧ Parity.turn (letter LLRRL c) e = .west then
    some (a,(b+1)%5,(c+1)%5)
  else if v = (0,-1) ∧ Parity.turn (letter LLRRL a) e = .west then
    some ((a+1)%5,(b+1)%5,c)
  else none

def four (z : Nat) : Option Triple := do
  let p ← input (z,0,0)
  let q ← input p
  let r ← input q
  input r

theorem tile : four 2 = some (4,4,2) := by decide +kernel

def neg (n : Nat) := max 0 (-charge n)
def extend : Nat → Option (Nat × Int × Int)
| 0 => some (2,-3,39)
| n+1 => do
  let (z,net,gross) ← extend n
  let (a,b,c) ← four z
  pure (c,net - charge z + charge a + charge b + charge c,
          gross - neg z + neg a + neg b + neg c)

theorem arbitrary (n : Nat) :
    extend n = some (2,4*(n:Int)-3,39) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [extend,ih]
    simp [bind,Option.bind,tile,pure,neg,charge]
    omega
end TurmiteLean.Highways.Padding
