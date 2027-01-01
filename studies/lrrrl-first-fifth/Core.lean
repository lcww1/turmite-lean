import Std
namespace FirstFifth
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive Face | a | b | d deriving DecidableEq
def fa := Face.a
def fb := Face.b
def fd := Face.d

-- A charges both opposite corners to register 0. B and D keep separate totals.
def reg (f : Face) (i : Nat) := if f == fa && i == 2 then 0 else i
def cap (f : Face) (i : Nat) := if f == fd then 2 else if f == fa then (if i == 0 then 8 else 1) else if i == 0 then 5 else 1
def focus (f : Face) (i : Nat) := (f == fa && i == 2) || (f == fb && i == 0)
def left (t : Nat) := t%5 == 0 || t%5 == 4
def pay (f : Face) (m i t : Nat) : Nat :=
  if m != 4 && ((t == 4 && focus f i) ||
      (t == 0 && f != fa && (i == 1 || i == 3))) then 1 else 0
def turn (m i t : Nat) := if left t == (m == 4) then (i+1)%4 else 4
def cost (m t : Nat) : Nat := if m == 4 && !left t then 1 else 0
def diff (f : Face) (m i t : Nat) : Nat :=
  if focus f i && left t then (if m == 4 then 1 else 3) else 0
def addAt (v : Nat → Nat) (i a j : Nat) := v j + (if i = j then a else 0)

-- Mode 4 permits any exterior entry. Other modes force an interior arrival.
-- t and u are unbounded visit and exterior-R counters. d records outgoing
-- minus incoming crossings at the focus, modulo four. s is the score.
inductive Reach (f : Face) : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat → Prop
 | start : Reach f 4 (fun _ => 0) (fun _ => 0) 0 0
 | step {m t u d s i} : Reach f m t u d s → i < 4 → (m = 4 ∨ m = i) →
    Reach f (turn m i (t i)) (addAt t i 1) (addAt u (reg f i) (cost m (t i)))
      ((d+diff f m i (t i))%4) (s+pay f m i (t i))

def Target (f : Face) (t : Nat → Nat) (d : Nat) : Prop :=
  (∀ j, j < 4 → 6 ≤ t j ∧ t j % 5 = 1) ∧
  ((f = fa ∧ 11 ≤ t 2 ∧ d = 1) ∨ (f = fb ∧ d = 3) ∨ f = fd)
def Valid (f : Face) := ∀ t u d s, Reach f 4 t u d s →
  (∀ j, j < 4 → u j ≤ cap f j) → Target f t d → s = if f == fa then 0 else 1

def clip (v : Nat) := if v < 7 then v else 7+(v-7)%5
def advance (v : Nat) := if v == 11 then 7 else v+1
def mode (z : Nat) := z%8
def delta (z : Nat) := (z >>> 3)%4
def points (z : Nat) := (z >>> 5)%8
def clock (z j : Nat) := (z >>> (8+8*j))%16
def used (z j : Nat) := (z >>> (12+8*j))%16
def dest (z i : Nat) := (z >>> (40+16*i))%65536

def terminal (f : Face) (z : Nat) :=
  mode z == 4 && ((List.range 4).all fun j => clock z j == 6 || clock z j == 11) &&
   ((f == fa && clock z 2 == 11 && delta z == 1) || (f == fb && delta z == 3) || f == fd)

def edge (f : Face) (T : Nat → Nat) (n z i : Nat) :=
  let m := mode z
  let v := clock z i
  let a := cost m v
  let k := dest z i
  let y := T k
  !((m == 4 || m == i) && decide (used z (reg f i) + a ≤ cap f (reg f i))) ||
   (decide (k < n) && mode y == turn m i v &&
    delta y == (delta z + diff f m i v)%4 && points y == points z + pay f m i v &&
    (List.range 4).all fun j =>
      clock y j == (if i = j then advance (clock z j) else clock z j) &&
      used y j == addAt (used z) (reg f i) a j)

def test (f : Face) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (!terminal f z || points z == (if f == fa then 0 else 1)) &&
    (List.range 4).all (edge f T n z)
def initial (T : Nat → Nat) (n : Nat) :=
  decide (0 < n) && mode (T 0) == 4 && delta (T 0) == 0 && points (T 0) == 0 &&
  (List.range 4).all fun j => clock (T 0) j == 0 && used (T 0) j == 0
def Part (f : Face) (T : Nat → Nat) (n a b : Nat) :=
  ∀ j, a ≤ j → j < b → test f T n j = true

theorem part {f T n a b} (p : (List.range' a (b-a)).all (test f T n) = true) :
    Part f T n a b := by
  intro j x y
  exact List.all_eq_true.mp p j (by simp only [List.mem_range']; exact ⟨j-a,by omega,by omega⟩)

theorem combine {f T n a b c} (l : Part f T n a b) (r : Part f T n b c) :
    Part f T n a c := by
  intro j x y
  by_cases h : j < b
  · exact l j x h
  · exact r j (by omega) y

end FirstFifth
