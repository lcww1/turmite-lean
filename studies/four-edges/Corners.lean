import Windows
import Block

/- Connection of the literal blank walker to the previously proved strip
duplication theorem. There is no assumption about the unknown future. -/
namespace TurmiteLean.Highways.Islands.Edge
open Memory
open StripGeometry (Plan span)
open StripMotion (Pose Section Corner Checked Certificate Aligned)

def vector : Side → Cell
  | .east => (1,0)
  | .north => (0,1)
  | .west => (-1,0)
  | .south => (0,-1)

def encode (s : State) : StripMotion.State Nat :=
  ⟨⟨s.cell,vector s.heading⟩,s.symbols⟩

def move : StripMotion.Rule Nat := fun c d =>
  ((c+1)%16,match letter rule c with
    | .left => (-d.2,d.1)
    | .right => (d.2,-d.1))

theorem single (s : State) : encode (step rule s) = StripMotion.step move (encode s) := by
  have changeDir (d : Side) (c : Nat) :
      vector (Parity.turn (letter rule c) d) = (move c (vector d)).2 := by
    unfold move
    cases d <;> cases letter rule c <;> rfl
  have changePos (d : Side) (z : Cell) :
      neighbour z d = StripMotion.add z (vector d) := by
    cases d <;> simp [StripMotion.add,vector,neighbour] <;> omega
  change StripMotion.State.mk
    ⟨neighbour s.cell (Parity.turn (letter rule s.read) s.heading),
      vector (Parity.turn (letter rule s.read) s.heading)⟩
    (StripMotion.write s.symbols s.cell ((s.read+1)%16)) = _
  rw [changePos,changeDir]
  rfl

def state (t : Nat) := encode (walk rule blank t)
abbrev head (t : Nat) := (state t).head
abbrev tape (t : Nat) := (state t).tape

theorem time_add (t n : Nat) : state (t+n)=StripMotion.run move (state t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : state (t+n+1)=StripMotion.step move (state (t+n)) := single _
    rw [←Nat.add_assoc,e,ih,StripMotion.run_add]
    rfl

def SE : StripMotion.Corner := ⟨true,false⟩
def NW : StripMotion.Corner := ⟨false,true⟩

/-- Unbounded projection implies arbitrarily late strict records. -/
theorem beyond {h : Side} (more : ∀ B : Int, ∃ t, B < level h (Z t)) (N : Nat) :
    ∃ t, N≤t ∧ RecordAt h t := by
  obtain ⟨t,u⟩ := more N
  have bound (j : Nat) (hj : j≤N) : level h (Z j) ≤ (N:Int) := by
    have b := many_bound (s:=blank) h 0 j
    rw [Nat.zero_add,show level h (pos rule blank 0)=0 by cases h <;> rfl] at b
    unfold Z;omega
  obtain ⟨i,late,rec⟩ := later_record bound u
  exact ⟨i,by omega,rec⟩

theorem from_opposite (x y u v : Int)
    (lower : ∀ n : Nat, ∃ t, Z t = (x+n,y-n))
    (upper : ∀ n : Nat, ∃ t, Z t = (u-n,v+n)) :
    BothSides .east ∧ BothSides .north := by
  have e : ∀ B : Int, ∃ t, B < level .east (Z t) := by
    intro B; obtain ⟨t,hit⟩ := lower (B+1-x).toNat
    exact ⟨t,by rw [hit];simp [level,view];omega⟩
  have w : ∀ B : Int, ∃ t, B < level .west (Z t) := by
    intro B; obtain ⟨t,hit⟩ := upper (B+1+u).toNat
    exact ⟨t,by rw [hit];simp [level,view];omega⟩
  have s : ∀ B : Int, ∃ t, B < level .south (Z t) := by
    intro B; obtain ⟨t,hit⟩ := lower (B+1+y).toNat
    exact ⟨t,by rw [hit];simp [level,view];omega⟩
  have n : ∀ B : Int, ∃ t, B < level .north (Z t) := by
    intro B; obtain ⟨t,hit⟩ := upper (B+1-v).toNat
    exact ⟨t,by rw [hit];simp [level,view];omega⟩
  constructor
  · intro N
    obtain ⟨t,ht,rt⟩ := beyond e N
    obtain ⟨u,hu,ru⟩ := beyond w N
    exact ⟨t,u,ht,hu,rt,ru⟩
  · intro N
    obtain ⟨t,ht,rt⟩ := beyond n N
    obtain ⟨u,hu,ru⟩ := beyond s N
    exact ⟨t,u,ht,hu,rt,ru⟩

end TurmiteLean.Highways.Islands.Edge
