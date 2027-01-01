import SharpRows

/- Refine the local test of SharpRows (adapted from Josh Miller's SepRows).
   An R does not count as an internal read if the opposite room is outside. -/
namespace WordAnt.Discount
open Sharp
set_option autoImplicit false

def debit (known : List ℕ) (k : Pos) : ℕ :=
  bif has known (across k + 5) then 0 else 13

def test (look : Nat → Option Row) (known : List Nat) : Nat → Pos → Corners → Nat → List Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, k, m, c, next =>
    match close m with
    | none => true
    | some m =>
      match turnL look known k m 1 2 c next with
      | none => false
      | some n1 =>
        match turnL look known k m 2 3 c n1 with
        | none => false
        | some n2 =>
          bif (m.get k).beq 2 then true else
          match close (m.set 1 k) with
          | none => true
          | some m => bif Nat.ble (debit known k) c then test look known fuel k.next m (c - debit known k) n2 else false


def valid (look : Nat → Option Row) (r : Row) : Bool := test look r.known 4 .a (corners r.known) r.c r.next

def validAll (look : Nat → Option Row) : List Row → Bool
  | [] => true
  | r :: l => bif valid look r then validAll look l else false


end WordAnt.Discount
