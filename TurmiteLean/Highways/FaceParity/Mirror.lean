import TurmiteLean.Highways.FaceParity.Budget
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways
namespace Credit

def swap : Rotor → Rotor
  | .left => .right
  | .right => .left
def rev : Side → Side
  | .north => .north
  | .west => .east
  | .south => .south
  | .east => .west
def mirror (c : Cell) : Cell := (-c.1,c.2)

/-- Northwest corner in north-positive coordinates of the face on the right. -/
def rightFace (p : Cell) : Side → Cell
  | .north => p
  | .east => (p.1-1,p.2)
  | .south => (p.1-1,p.2+1)
  | .west => (p.1,p.2+1)

structure Swapped (w v : Word) : Prop where
  lengths : w.turns.length = v.turns.length
  letters : ∀ i : Fin w.turns.length, act v i = swap (act w i)

structure Symmetric (s t : State) : Prop where
  cell : t.cell = mirror s.cell
  dir : t.heading = rev s.heading
  tape : ∀ z, t.symbols (mirror z) = s.symbols z

variable {w v : Word}

theorem symmetry (g : Swapped w v) (n : Nat) : Symmetric (orbit w n) (orbit v n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    let s := orbit w n
    let t := orbit v n
    have read : t.read = s.read := by
      change (orbit v n).symbols (orbit v n).cell = _
      rw [ih.cell,ih.tape]; rfl
    have changeDir (r : Rotor) (a : Side) :
        Parity.turn (swap r) (rev a) = rev (Parity.turn r a) := by
      cases r <;> cases a <;> rfl
    have changePos (a : Side) : neighbour (mirror s.cell) (rev a) =
        mirror (neighbour s.cell a) := by
      cases a <;> simp [neighbour,mirror,rev] <;> omega
    have dir : (step v t).heading = rev (step w s).heading := by
      change Parity.turn (act v t.read) (orbit v n).heading = rev (Parity.turn (act w s.read) s.heading)
      have atIndex : act v s.read = swap (act w s.read) :=
        g.letters ⟨s.read,orbit_symbol_lt w n _⟩
      rw [read,atIndex,ih.dir,changeDir]
    have pos : t.cell = mirror s.cell := ih.cell
    change Symmetric (step w s) (step v t)
    constructor
    · change neighbour t.cell (step v t).heading = mirror (neighbour s.cell (step w s).heading)
      rw [pos,dir,changePos]
    · exact dir
    · intro z
      have iff : mirror z = mirror s.cell ↔ z = s.cell := by simp [mirror,Prod.ext_iff]
      have tape : t.symbols (mirror z) = s.symbols z := ih.tape z
      simp only [step,read,pos,iff,tape,g.lengths]

theorem corresponding (g : Swapped w v) (n : Nat) :
    rightFace (orbit v n).cell (orbit v n).heading = mirror (room (orbit w n)) := by
  have h := symmetry g n
  rw [h.cell,h.dir,room]
  cases (orbit w n).heading <;> simp [rightFace,mirror,face,rev] <;> omega

def rightVisits (v : Word) : Nat → Nat
  | 0 => 0
  | t+1 => rightVisits v t +
      flag (rightFace (orbit v t).cell (orbit v t).heading) (0,0)

theorem sameCount (g : Swapped w v) (n : Nat) : rightVisits v n = visits w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rightVisits,visits,ih,corresponding g,home,flag,mirror,Prod.ext_iff]

def rightRecurrent (v : Word) := ∀ b : Nat, ∃ t, b ≤ t ∧
    rightFace (orbit v t).cell (orbit v t).heading = (0,0)

theorem transfer (g : Swapped w v) (h : recurrent w) : rightRecurrent v := by
  intro b
  obtain ⟨t,ht,e⟩ := h b
  exact ⟨t,ht,by rw [corresponding g,e];rfl⟩

theorem excludesRight (h : rightRecurrent v) : excluded v := by
  intro bad
  obtain ⟨n₀,h₀⟩ := eventually_avoids _ bad (0,0)
  obtain ⟨n₁,h₁⟩ := eventually_avoids _ bad (1,0)
  obtain ⟨n₂,h₂⟩ := eventually_avoids _ bad (1,-1)
  obtain ⟨n₃,h₃⟩ := eventually_avoids _ bad (0,-1)
  obtain ⟨t,ht,e⟩ := h (n₀+n₁+n₂+n₃)
  have a := h₀ t (by omega)
  have b := h₁ t (by omega)
  have c := h₂ t (by omega)
  have d := h₃ t (by omega)
  generalize hh : (orbit v t).heading = k at e
  cases k <;> simp [rightFace,Prod.ext_iff] at e a b c d <;> omega

def Verdict (w v : Word) (r : Nat) : Prop :=
  Swapped w v ∧ (∀ T, T ≤ r * visits w T ∧ T ≤ r * rightVisits v T) ∧
  recurrent w ∧ rightRecurrent v ∧ excluded w ∧ excluded v

theorem certify (p : Plan w) (g : Swapped w v) : Verdict w v p.rate := by
  have h := returns p
  have t := transfer g h
  refine ⟨g,?_,h,t,noHighway p,excludesRight t⟩
  intro n
  rw [sameCount g]
  exact ⟨frequency p n,frequency p n⟩
end Credit
end TurmiteLean.Highways.FaceParity
