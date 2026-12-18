import TurmiteLean.Highways.SingleRight.Theorem

/-!
# The second diagonal highway

At a run of three consecutive rights, face east. A block has 29 rights
and displacement (1,1). The protected region is the union of thirteen
forward diagonal rays, including the gap between (-2,0) and (0,2).
-/

namespace TurmiteLean.Highways.SingleRight.Second

structure Split (m : Nat) where
  a : Nat
  b : Nat
  c : Nat
  A : Nat
  B : Nat
  C : Nat
  aa : a + A + 3 = m
  bb : b + B + 2 = m
  cc : c + C = m

variable {m : Nat}

def Split.flip (d : Split m) : Split m :=
  ⟨d.A,d.B,d.C,d.a,d.b,d.c,by rw [Nat.add_comm d.A, d.aa],
   by rw [Nat.add_comm d.B, d.bb],by rw [Nat.add_comm d.C, d.cc]⟩

def area : List Cell :=
  [(3,-3),(4,-2),
   (2,-3),(3,-2),(4,-1),
   (-1,-5),(0,-4),(1,-3),(2,-2),(3,-1),
   (-2,-5),(-1,-4),(0,-3),(1,-2),(2,-1),(3,0),
   (-2,-4),(-1,-3),(0,-2),(1,-1),(2,0),
   (-3,-4),(-2,-3),(-1,-2),(0,-1),(1,0),
   (-3,-3),(-2,-2),(-1,-1),(0,0),(1,1),
   (-4,-3),(-3,-2),(-2,-1),(-1,0),(0,1),(1,2),
   (-4,-2),(-3,-1),(-2,0),(-1,1),(0,2),
   (-4,-1),(-3,0),(-2,1),
   (-4,0),(-3,1),
   (-5,0),(-4,1),(-3,2),
   (-5,1),(-4,2)]

def lower (k : Int) : Int :=
  if k = -6 then 3 else if k = -5 then 2 else if k = -4 then -1 else
  if k ≤ -2 then -2 else if k ≤ 0 then -3 else if k ≤ 4 then -4 else -5

def zone (p : Cell) : Prop :=
  -6 ≤ p.2-p.1 ∧ p.2-p.1 ≤ 6 ∧ lower (p.2-p.1) ≤ p.1

instance (p : Cell) : Decidable (zone p) := by unfold zone; infer_instance

theorem inside : ∀ p ∈ area, zone p := by decide

theorem forward {p : Cell} (h : zone p) : zone (diag p) := by
  unfold zone diag at *
  dsimp at *
  rw [show p.2+1-(p.1+1) = p.2-p.1 by omega]
  omega

theorem outside {p : Cell} (hp : zone p) (hn : p ∉ area) : diag p ∉ area := by
  have back : ∀ q ∈ area, zone (q.1-1,q.2-1) → (q.1-1,q.2-1) ∈ area := by decide
  intro h
  have := back _ h
  simp [diag] at this
  exact hn (this hp)

def paint (d : Split m) : Tape
  | (0,0) | (0,-1) | (-1,-1) | (-2,0) | (-3,0) | (-2,-3)
  | (1,-2) | (2,-1) | (1,-1) | (0,1) | (-1,1) => m
  | (-1,0) | (-4,1) | (-5,1) => m-1
  | (-4,0) | (-3,-1) | (-5,0) | (-1,-3) | (-1,-2) | (0,-2) => m-2
  | (-4,-1) | (-2,-2) | (-2,-1) | (-3,-4) | (0,-3) | (1,-3) => m+1
  | (-3,-2) | (-4,-2) => d.A+1
  | (-4,-3) => predColour m d.A
  | (-3,-3) => d.A+3
  | (-1,-4) | (-2,-4) | (-1,-5) => d.B+1
  | (-2,-5) => predColour m d.B
  | (2,-2) | (2,-3) => predColour m d.C
  | (3,-2) | (3,-3) => d.C
  | _ => 0

def seed (d : Split m) : State :=
  ⟨(0,0),.east,fun p => if p ∈ area then paint d p else 0⟩

def gaps (d : Split m) : List Nat :=
  [0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(d.a+2),4*d.a+2,2,8,4*(d.b+1),4*d.b,
   4*(m-1),1,8,2,1,4*m,4*d.c,4*d.c,1,4*(m-1)+2,4*(m-1),0,1,4*m]

def block (d : Split m) := encode (gaps d)
def time (d : Split m) := (block d).length

theorem time_eq (d : Split m) :
    time d = 28*m + 8*(d.a + d.b + d.c) + 66 := by
  have := d.aa
  simp only [time, block, gaps, encode, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  omega

theorem period_eq (d : Split m) :
    time d + time d.flip = 80*(m+2) - 68 := by
  have := d.aa
  have := d.bb
  have := d.cc
  rw [time_eq, time_eq]
  dsimp only [Split.flip]
  omega

/-- Complete square laps between successive right turns. The remainders
and the 29 rights account for exactly 46 other moves per block. -/
def circuits (d : Split m) := ((gaps d).map (· / 4)).sum

theorem circuits_eq (d : Split m) :
    circuits d = 7*m + 2*(d.a+d.b+d.c) + 5 := by
  have := d.aa
  have zero (x : Nat) : 4*x/4 = x := by omega
  have two (x : Nat) : (4*x+2)/4 = x := by omega
  simp only [circuits,gaps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    zero,two,Nat.reduceDiv,Nat.zero_add,Nat.add_zero]
  clear zero two
  omega

theorem total_circuits (d : Split m) :
    circuits d + circuits d.flip = 20*(m+2) - 40 := by
  have := d.aa
  have := d.bb
  have := d.cc
  rw [circuits_eq,circuits_eq]
  dsimp only [Split.flip]
  omega

theorem decomposition (d : Split m) :
    time d + time d.flip = 92 + 4*(circuits d + circuits d.flip) := by
  rw [period_eq,total_circuits]
  omega

theorem unbalanced (d : Split m) : d ≠ d.flip := by
  intro h
  have : d.a = d.A := congrArg Split.a h
  have : d.c = d.C := congrArg Split.c h
  have := d.aa
  have := d.cc
  omega

end TurmiteLean.Highways.SingleRight.Second
