import TurmiteLean.Highways.SingleRight.Moves

/-!
# A 21-right-turn block

The three pairs below partition the square counts shared between two
consecutive blocks. They can be chosen independently, including zero.
Coordinates refer to the first right turn of the 0,5,1,1 gap pattern,
at the origin with incoming heading west.
-/

namespace TurmiteLean.Highways.SingleRight

structure Split (m : Nat) where
  a : Nat
  b : Nat
  c : Nat
  A : Nat
  B : Nat
  C : Nat
  aa : a + A = m
  bb : b + B + 2 = m
  cc : c + C + 4 = m

variable {m : Nat}

def Split.flip (d : Split m) : Split m :=
  ⟨d.A, d.B, d.C, d.a, d.b, d.c, by rw [Nat.add_comm, d.aa],
    by rw [Nat.add_comm d.B, d.bb], by rw [Nat.add_comm d.C, d.cc]⟩

@[simp] theorem Split.flip_flip (d : Split m) : d.flip.flip = d := rfl

/-- Modular predecessor, including at a zero count. -/
def predColour (m x : Nat) := if x = 0 then m+1 else x-1

def paint (d : Split m) : Tape
  | (0,0) | (0,1) | (2,3) | (3,4) | (2,4) | (1,4) => m
  | (0,2) | (1,2) | (-1,5) | (0,5) => m-1
  | (2,2) | (0,3) => m+1
  | (-1,4) | (0,4) | (1,3) => m-2
  | (3,2) | (3,3) => predColour m d.A
  | (4,2) | (4,3) => d.A
  | (3,0) => predColour m d.B
  | (3,1) => d.B
  | (4,0) | (4,1) => d.B+1
  | (1,0) => predColour m d.C
  | (2,0) => d.C
  | (2,1) => d.C+1
  | (1,1) => d.C+2
  | _ => 0

/-- Only the finite patch carries paint. -/
def seed (d : Split m) : State :=
  ⟨(0,0), .west, fun p => if p ∈ patch then paint d p else 0⟩

def gaps (d : Split m) : List Nat :=
  [0, 5, 1, 1, 4*m, 4*d.a, 4*d.a, 1, 2, 8, 4, 4*(m-1), 4*(m-1),
   2, 4*m+1, 6, 0, 4*(d.b+1), 4*d.b, 4*(d.c+1)+2, 4*d.c]

def encode : List Nat → List Bool
  | [] => []
  | k :: ks => true :: (List.replicate k false ++ encode ks)

def block (d : Split m) := encode (gaps d)

def time (d : Split m) := (block d).length

/-- Complete unit squares in the left runs between successive right turns. -/
def circuits (d : Split m) : Nat := ((gaps d).map (· / 4)).sum

theorem circuits_eq (d : Split m) :
    circuits d = 4*m + 2*(d.a + d.b + d.c) + 5 := by
  have := d.cc
  have zero (x : Nat) : 4*x/4 = x := by omega
  have one (x : Nat) : (4*x+1)/4 = x := by omega
  have two (x : Nat) : (4*x+2)/4 = x := by omega
  simp only [circuits, gaps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zero, one, two, Nat.reduceDiv, Nat.zero_add, Nat.add_zero]
  clear zero one two
  omega

theorem total_circuits (d : Split m) :
    circuits d + circuits d.flip = 14*(m+2) - 30 := by
  have := d.aa
  have := d.bb
  have := d.cc
  rw [circuits_eq, circuits_eq]
  dsimp only [Split.flip]
  omega

theorem time_eq (d : Split m) :
    time d = 34 + 4*(4*m + 2*(d.a + d.b + d.c) + 5) := by
  have := d.cc
  simp only [time, block, gaps, encode, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  omega

theorem decomposition (d : Split m) :
    time d + time d.flip = 68 + 4*(circuits d + circuits d.flip) := by
  rw [time_eq, time_eq, circuits_eq, circuits_eq]
  omega

theorem period_eq (d : Split m) :
    time d + time d.flip = 56*(m+2) - 52 := by
  have := d.cc
  rw [decomposition, total_circuits]
  omega

/-- The next block starts one cell east and north. -/
def diag (p : Cell) : Cell := (p.1+1, p.2+1)

end TurmiteLean.Highways.SingleRight
