module

public import Mathlib.Tactic
public import Stay
@[expose] public section

/- Adapted from Josh Miller, SepRows.lean (MIT). The score is in
   thirteenths. On an ordinary step consume 13, on an L receive 31.
   The table stores the budget plus 78. -/

set_option autoImplicit false

namespace WordAnt.Sharp

/-- `next` names the rows to go on with after each possible L, in the order in which `go` asks for them. -/
structure Row where
  c : Nat
  known : List Nat
  next : List Nat

/-- What is known of the four corners: 0 nothing, 1 not ajar, 2 ajar, 3 owes an R. -/
structure Corners where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Corners.get (m : Corners) : Pos → Nat | .a => m.a | .b => m.b | .c => m.c | .d => m.d

def Corners.set (m : Corners) (v : Nat) : Pos → Corners
  | .a => ⟨v, m.b, m.c, m.d⟩ | .b => ⟨m.a, v, m.c, m.d⟩
  | .c => ⟨m.a, m.b, v, m.d⟩ | .d => ⟨m.a, m.b, m.c, v⟩

def bit (v : Nat) : Bool := v.beq 2

/-- The mark of the last corner, if the others have an odd number of ajar ones or an even number. -/
def lab (odd : Bool) : Nat := bif odd then 1 else 2

/-- An odd number of corners are ajar. If three are known the fourth is known too, and if all four are known
with an even number ajar the case cannot occur. -/
def close (m : Corners) : Option Corners :=
  let p := bit m.a ^^ bit m.b ^^ bit m.c ^^ bit m.d
  bif m.a.beq 0 then bif m.b.beq 0 || m.c.beq 0 || m.d.beq 0 then some m else some (m.set (lab p) .a)
  else bif m.b.beq 0 then bif m.c.beq 0 || m.d.beq 0 then some m else some (m.set (lab p) .b)
  else bif m.c.beq 0 then bif m.d.beq 0 then some m else some (m.set (lab p) .c)
  else bif m.d.beq 0 then some (m.set (lab p) .d)
  else bif p then some m else none

def has : List Nat → Nat → Bool
  | [], _ => false
  | y :: l, x => bif x.beq y then true else has l x

/-- A corner marked `w` serves for the mark `v`. A site that owes an R is not ajar. -/
def serves (w v : Nat) : Bool := w.beq v || (v.beq 1 && w.beq 3)

/-- Is the site in the slot `(x − 32, y − 32)` known to have the mark `v`? -/
def siteKnown (known : List Nat) (m : Corners) (v x y : Nat) : Bool :=
  let c := x * 64 + y
  bif c.beq 2080 then serves m.a v else bif c.beq 2144 then serves m.b v
  else bif c.beq 2145 then serves m.c v else bif c.beq 2081 then serves m.d v
  else has known (c * 8 + v) || (v.beq 1 && has known (c * 8 + 3))

/-- The same for the room in that slot. The ant's own room is in `S`. -/
def roomKnown (known : List Nat) (v x y : Nat) : Bool :=
  (v.beq 4 && (x * 64 + y).beq 2080) || has known ((x * 64 + y) * 8 + v)

def inner (i : Nat) : Bool := Nat.ble 3 i && Nat.ble i 61

/-- The mark `w` is seen after an L at the corner `k`. Is it known, in terms of the room before? -/
def holds (known : List Nat) (m : Corners) (k : Pos) (w : Nat) : Bool :=
  let v := w % 8
  let j := w / 8 % 64
  let i := w / 512
  bif inner i && inner j then
    bif v.ble 3 then
      match k with
      | .a => siteKnown known m v (j - 1) (64 - i)
      | .b => siteKnown known m v (i + 1) (j - 1)
      | .c => siteKnown known m v (66 - j) (i + 1)
      | .d => siteKnown known m v (64 - i) (66 - j)
    else
      match k with
      | .a => roomKnown known v (j - 1) (63 - i)
      | .b => roomKnown known v (i + 1) (j - 1)
      | .c => roomKnown known v (65 - j) (i + 1)
      | .d => roomKnown known v (63 - i) (65 - j)
  else false

def allHold (known : List Nat) (m : Corners) (k : Pos) : List Nat → Bool
  | [] => true
  | w :: l => bif holds known m k w then allHold known m k l else false

/-- The slot of the room across the corner `k`, times 8. -/
def across : Pos → Nat
  | .a => (31 * 64 + 31) * 8 | .b => (33 * 64 + 31) * 8 | .c => (33 * 64 + 33) * 8 | .d => (31 * 64 + 33) * 8

/-- An L at the corner `k`, whose mark is `want` before and `new` after. If the ant may leave `S` by it, the
gain must be allowed. If it may stay in `S`, the next row must hold and allow enough. The result is what is
left of the list `next`. -/
def turnL (look : Nat → Option Row) (known : List Nat) (k : Pos) (m : Corners) (want new c : Nat)
    (next : List Nat) : Option (List Nat) :=
  bif (m.get k).beq 0 || (m.get k).beq want then
    match close (m.set want k) with
    | none => some next
    | some m1 =>
      bif has known (across k + 4) || Nat.ble 78 (c + 18) then
        bif has known (across k + 5) then some next else
        match next with
        | [] => none
        | i :: rest =>
          match look i with
          | none => none
          | some r =>
            bif r.c.ble (c + 18) && allHold known (m1.set new k) k r.known then some rest else none
      else none
  else some next

/-- The ant is at the corner `k`. It may read the first L of a pair, the second, or an R. An ajar site is read
as L, and an R brings the ant to the next corner. The first argument bounds the reads of the stay. -/
def go (look : Nat → Option Row) (known : List Nat) : Nat → Pos → Corners → Nat → List Nat → Bool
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
          | some m => bif Nat.ble 13 c then go look known fuel k.next m (c - 13) n2 else false

/-- The mark of a corner in the list. -/
def first (known : List Nat) (x : Nat) : Nat :=
  bif has known (x * 8 + 1) then 1 else bif has known (x * 8 + 2) then 2
  else bif has known (x * 8 + 3) then 3 else 0

def corners (known : List Nat) : Corners :=
  ⟨first known 2080, first known 2144, first known 2145, first known 2081⟩

/-- The test of one row. -/
def good (look : Nat → Option Row) (r : Row) : Bool := go look r.known 4 .a (corners r.known) r.c r.next

def goodAll (look : Nat → Option Row) : List Row → Bool
  | [] => true
  | r :: l => bif good look r then goodAll look l else false

/-- The table, in blocks of 64 rows. -/
inductive Blocks
  | x
  | l (t : List Row)
  | n (u v : Blocks)

def Blocks.get : Blocks → Nat → Nat → List Row
  | .x, _, _ => []
  | .l t, _, _ => t
  | .n u v, h, b => bif Nat.blt b h then u.get (h / 2) b else v.get (h / 2) (b - h)

def Blocks.all (p : List Row → Bool) : Blocks → Bool
  | .x => true
  | .l t => p t
  | .n u v => u.all p && v.all p

def nth : List Row → Nat → Option Row
  | [], _ => none
  | r :: _, 0 => some r
  | _ :: l, i + 1 => nth l i

theorem nth_good {look : Nat → Option Row} {l : List Row} (h : goodAll look l = true) {i : Nat} {r : Row}
    (e : nth l i = some r) : good look r = true := by
  induction l generalizing i with
  | nil => simp [nth] at e
  | cons q l ih =>
    simp only [goodAll, cond_eq_ite] at h
    split at h
    · cases i with
      | zero => simp only [nth, Option.some.injEq] at e; subst e; assumption
      | succ i => exact ih h e
    · simp at h

theorem Blocks.get_all {p : List Row → Bool} (h0 : p [] = true) {t : Blocks} (h : t.all p = true)
    (a b : Nat) : p (t.get a b) = true := by
  induction t generalizing a b with
  | x => exact h0
  | l t => exact h
  | n u v hu hv =>
    simp only [Blocks.all, Bool.and_eq_true] at h
    simp only [Blocks.get, cond_eq_ite]
    split
    · exact hu h.1 _ _
    · exact hv h.2 _ _

end WordAnt.Sharp
