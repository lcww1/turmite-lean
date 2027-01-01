import Std
namespace Nine

inductive Role | F | G | H | W deriving DecidableEq
open Role

def skips (f : Role) (i : Nat) := match f with
 | F => [0,1,6,1][i]!
 | G | W => [3,4,1,4][i]!
 | H => [0,5,6,5][i]!
def misses (f : Role) (i : Nat) := match f with
 | F => [3,4,5,2][i]!
 | G | W => [3,6,5,4][i]!
 | H => [5,6,7,4][i]!

-- At an exterior entry the current excursion has crossed r=0 edges.
-- During an interior run i is the next forced corner and r is the distance so far.
structure Cell where
  t : Nat
  u : Nat
  d : Nat
abbrev State := Nat → Cell

def left (t : Nat) := t%5 == 0 || t%5 == 4
def more (t r : Nat) := left t == (r == 0)
def main (f : Role) (i : Nat) := (f == F && i == 2) || ((f == G || f == W) && i == 0)
def side (f : Role) (i : Nat) := f != F && (i == 1 || i == 3)
def pay (f : Role) (i r t : Nat) : Nat :=
  let unit := if f == W && i == 0 then 2 else 1
  if r == 0 then
    if (main f i || side f i) && (t == 5 || t == 10) then unit else 0
  else if main f i && (t == 1 || t == 2 || t == 3) then unit else 0

def step (s : State) (i r j : Nat) : Cell :=
  let v := s j
  let x := (s i).t
  let skip := i == j && r == 0 && !left x
  let miss := r != 0 && left x && decide ((j+4-i)%4 < 4-r)
  ⟨v.t + (if i == j then 1 else 0), v.u + (if skip then 1 else 0),
   v.d + (if miss then 1 else 0)⟩

def within (f : Role) (s : State) :=
  (List.range 4).all fun j => decide ((s j).u ≤ skips f j ∧ (s j).d ≤ misses f j)
def clip (t : Nat) := if t < 11 then t else 11+(t-11)%5
def done (s : State) := (List.range 4).all fun j => clip (s j).t == 11

def conclusion (f : Role) (s : State) (q : Nat) : Bool := match f with
 | F => q == 0
 | W => decide (q ≤ 10)
 | G => decide (q ≤ 5) || (q == 6 && (s 1).u == 4 && (s 3).u == 2 &&
    (s 0).d == 3 && (s 1).d == 2 && (s 2).d == 5 && (s 3).d == 4)
 | H => decide (q ≤ 3) && (decide (q ≤ 2) || decide ((s 0).d < (s 2).d + 3))

-- Table words contain four cells, a bound on the accumulated score and four destinations.
def read (z j : Nat) : Cell :=
  let x := z >>> (12*j)
  ⟨x%16,(x >>> 4)%16,(x >>> 8)%16⟩
def price (z : Nat) := (z >>> 48)%16
def dest (z i : Nat) := (z >>> (52+17*i))%131072
def same (s : State) (z : Nat) :=
  (List.range 4).all fun j =>
    (read z j).t == clip (s j).t && (read z j).u == (s j).u && (read z j).d == (s j).d

def check (f : Role) (T : Nat → Nat) (n k : Nat) : Nat → State → Nat → Nat → Nat → Bool
 | 0, _, _, _, _ => false
 | gas+1, s, i, r, q =>
   let v := step s i r
   let b := q + pay f i r (s i).t
   !within f v ||
   (if more (s i).t r then check f T n k gas v ((i+1)%4) (r+1) b
    else decide (k < n) && same v (T k) && decide (b ≤ price (T k)))

def test (f : Role) (T : Nat → Nat) (n j : Nat) :=
  let z := T j
  (!done (read z) || conclusion f (read z) (price z)) &&
  (List.range 4).all fun i => check f T n (dest z i) 5 (read z) i 0 (price z)
def Part (f : Role) (T : Nat → Nat) (n a b : Nat) :=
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

end Nine
