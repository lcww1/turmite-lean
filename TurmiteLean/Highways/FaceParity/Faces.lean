import TurmiteLean.Highways.Recurrence

/- Left face for an L-first literal in east/north coordinates. A right turn
   crosses to the opposite face. The parity device follows the face argument
   in Josh Miller's RRRLL proofs. This file uses the TurmiteLean walker. -/
namespace TurmiteLean.Highways.FaceParity
open TurmiteLean TurmiteLean.Highways
namespace Credit
abbrev L := Parity.turnLeft
abbrev R := Parity.turnRight

def face (p : Cell) : Side → Cell
  | .north => p
  | .west => (p.1+1,p.2)
  | .south => (p.1+1,p.2+1)
  | .east => (p.1,p.2+1)
def corner (f : Cell) : Side → Cell
  | .north => f
  | .west => (f.1-1,f.2)
  | .south => (f.1-1,f.2-1)
  | .east => (f.1,f.2-1)
def room (s : State) := face s.cell s.heading
def even (f : Cell) := (f.1+f.2)%2 = 0
def other (s : State) := face s.cell s.heading.opposite
def hit (p f : Cell) := ∃ h : Side, corner f h = p
def act (w : Word) (i : Nat) : Rotor := w.turns[i]?.getD .left
theorem old (s : State) : corner (room s) s.heading = s.cell := by
  unfold room; cases s.heading <;> simp [face,corner]
theorem moved (s : State) (w : Word) :
    room (step w s) = if act w s.read = .left then room s else other s := by
  change face (neighbour s.cell (Parity.turn (act w s.read) s.heading))
    (Parity.turn (act w s.read) s.heading) = _
  unfold room other
  cases act w s.read <;> cases s.heading <;>
    simp [Parity.turn, Parity.turnRight,Parity.turnLeft,neighbour,face,Side.opposite] <;> omega

theorem diagonal (s : State) (e : even (room s)) :
    even (other s) ∧ room s ≠ other s := by
  unfold even room other at *
  cases hh : s.heading <;> simp [hh,face,Side.opposite,Prod.ext_iff] at * <;> omega

theorem endpoints (s : State) (f : Cell) (e : even (room s)) (ef : even f) :
    hit s.cell f ↔ room s = f ∨ other s = f := by
  constructor
  · rintro ⟨h,he⟩
    unfold even room other at *
    cases h <;> cases hh : s.heading <;> simp [hh,face,corner,Side.opposite,Prod.ext_iff] at * <;> omega
  · rintro (rfl|rfl)
    · exact ⟨_,old s⟩
    · refine ⟨s.heading.opposite,?_⟩
      unfold other; cases s.heading.opposite <;> simp [corner,face]

def bit (b : Bool) : Nat := if b then 1 else 0
def flag (a b : Cell) : Nat := if a=b then 1 else 0
def marks (m : Nat → Bool) (s : State) (f : Cell) : Nat :=
  bit (m (s.symbols (corner f .north))) + bit (m (s.symbols (corner f .west))) +
  bit (m (s.symbols (corner f .south))) + bit (m (s.symbols (corner f .east)))
def OK (m : Nat → Bool) (s : State) : Prop :=
  even (room s) ∧ ∀ f, even f → (marks m s f + flag (room s) f)%2 = flag (0,0) f

def cost : Rotor → Bool → Nat
  | .left, false => 0
  | .right, true => 3
  | _,_ => 4

structure Plan (w : Word) where
  rate : Nat
  mark : Nat → Bool
  bank : Nat → Nat
  start : mark 0 = false
  zero : bank 0 = 0
  flip : ∀ i : Fin w.turns.length,
    mark ((i.val+1)%w.turns.length) =
      if act w i = .left then mark i else !(mark i)
  price : ∀ i : Fin w.turns.length,
    rate * cost (act w i) (mark i) + bank ((i.val+1)%w.turns.length) + 1 ≤ rate + bank i

variable {w : Word} (p : Plan w)

theorem stayMark (s : State) (v : s.read < w.turns.length) (a : act w s.read = .left) (z : Cell) :
    p.mark ((step w s).symbols z) = p.mark (s.symbols z) := by
  by_cases h : z = s.cell
  · subst z
    change p.mark (if s.cell=s.cell then (s.read+1)%w.turns.length else _) = p.mark s.read
    have hh := p.flip ⟨s.read,v⟩
    simpa only [a,ite_true] using hh
  · simp [step,h]

theorem crossMark (s : State) (v : s.read < w.turns.length) (a : act w s.read = .right) :
    p.mark ((step w s).symbols s.cell) = !(p.mark (s.symbols s.cell)) := by
  have h := p.flip ⟨s.read,v⟩
  simp only [a, reduceCtorEq, ite_false] at h
  simpa only [step, ite_true,State.read] using h

theorem crossed (s : State) (v : s.read < w.turns.length) (a : act w s.read = .right)
    (f : Cell) (hf : hit s.cell f) :
    (marks p.mark (step w s) f)%2 = (marks p.mark s f + 1)%2 := by
  have flip := crossMark p s v a
  have one (z : Cell) : p.mark ((step w s).symbols z) =
      if z=s.cell then !(p.mark (s.symbols s.cell)) else p.mark (s.symbols z) := by
    by_cases h : z=s.cell
    · subst z; simpa using flip
    · simp [step,h]
  obtain ⟨h,hh⟩ := hf
  unfold marks
  simp only [one,← hh]
  have q (b : Bool) : bit (!b) + bit b = 1 := by cases b <;> rfl
  have eq (j : Side) : corner f j = corner f h ↔ j = h := by
    cases h <;> cases j <;> simp [corner,Prod.ext_iff] <;> omega
  have k := q (p.mark (s.symbols (corner f h)))
  simp only [eq]
  cases h <;> simp only [ite_true,ite_false,reduceCtorEq] <;> omega

theorem preserve (s : State) (v : s.read < w.turns.length) (ok : OK p.mark s) :
    OK p.mark (step w s) := by
  obtain ⟨e,inv⟩ := ok
  obtain ⟨eo,ne⟩ := diagonal s e
  have mv := moved s w
  cases a : act w s.read with
  | left =>
    simp only [a,ite_true] at mv
    refine ⟨mv.symm ▸ e, ?_⟩
    intro f ef
    rw [mv]
    simpa only [marks,stayMark p s v a] using inv f ef
  | right =>
    simp only [a,reduceCtorEq,ite_false] at mv
    refine ⟨mv.symm ▸ eo, ?_⟩
    intro f ef
    rw [mv]
    have start := inv f ef
    by_cases h : hit s.cell f
    · have flip := crossed p s v a f h
      rcases (endpoints s f e ef).mp h with hold|hnew
      · have hn : other s ≠ f := fun g => ne (hold.trans g.symm)
        simp only [flag,hold,hn,ite_false,ite_true] at start ⊢
        omega
      · have hn : room s ≠ f := fun g => ne (g.trans hnew.symm)
        simp only [flag,hnew,hn,ite_false,ite_true] at start ⊢
        omega
    · have no (d : Side) : corner f d ≠ s.cell := fun g => h ⟨d,g⟩
      have n : room s ≠ f := fun g => h ((endpoints s f e ef).mpr (.inl g))
      have n' : other s ≠ f := fun g => h ((endpoints s f e ef).mpr (.inr g))
      simpa only [marks,step,no,flag,n,n',ite_false] using start

theorem invariant (t : Nat) : OK p.mark (orbit w t) := by
  induction t with
  | zero =>
    refine ⟨by change ((0:Int)+0)%2 = 0; decide, ?_⟩
    intro f _
    change (marks p.mark blank f + flag (0,0) f)%2 = flag (0,0) f
    simp [marks,blank,p.start,bit,flag]
    split <;> decide
  | succ t ih => exact preserve p _ (orbit_symbol_lt w t _) ih

def b (m : Nat → Bool) (s : State) (h : Side) := m (s.symbols (corner (room s) h))
def distance (q : Side → Bool) (h : Side) :=
  if q h then 1 else if q (L h) then 2 else if q (L (L h)) then 3 else 4
def reserve (m : Nat → Bool) (s : State) :=
  if room s = (0,0) then 0 else distance (b m s) s.heading
def home (s : State) := flag (room s) (0,0)

theorem someMark {m : Nat → Bool} {s : State} (ok : OK m s) (away : room s ≠ (0,0)) :
    let q := b m s
    let h := s.heading
    q h = true ∨ q (L h) = true ∨ q (L (L h)) = true ∨ q (L (L (L h))) = true := by
  have hh := ok.2 (room s) ok.1
  have hn := Ne.symm away
  simp only [flag,ite_true,hn,ite_false] at hh
  change (bit (b m s .north) + bit (b m s .west) + bit (b m s .south) +
    bit (b m s .east) + 1)%2 = 0 at hh
  suffices h : ∀ a : Side, b m s a = true ∨ b m s (L a) = true ∨
      b m s (L (L a)) = true ∨ b m s (L (L (L a))) = true from h _
  intro a
  apply Classical.byContradiction
  intro no
  cases a <;> simp [L,Parity.turnLeft] at no <;>
    simp [no.1,no.2.1,no.2.2.1,no.2.2.2,bit] at hh

theorem decDist (q : Side → Bool) (h : Side) (u : q h = false)
    (has : q h = true ∨ q (L h) = true ∨ q (L (L h)) = true ∨ q (L (L (L h))) = true) :
    1 + distance q (L h) ≤ distance q h := by
  simp [distance,u]
  split <;> simp_all <;> split <;> simp_all

theorem lastPort (s : State) (a : act w s.read = .right) :
    let z := step w s
    corner (room z) (L (L (L z.heading))) = s.cell := by
  have mv := moved s w
  simp only [a,reduceCtorEq,ite_false] at mv
  dsimp only
  rw [mv]
  change corner (other s) (L (L (L (Parity.turn (act w s.read) s.heading)))) = _
  rw [a]
  unfold other; cases s.heading <;>
    simp [L,Parity.turn,Parity.turnLeft,Parity.turnRight,Side.opposite,face,corner]

theorem bounds (m : Nat → Bool) (s : State) :
    1 ≤ reserve m s + home s ∧ reserve m s ≤ 4 := by
  unfold reserve home flag
  split
  · decide
  · unfold distance
    split <;> try decide
    split <;> try decide
    split <;> decide

theorem localTime (s : State) (v : s.read < w.turns.length) (ok : OK p.mark s) :
    1 + reserve p.mark (step w s) ≤
      home s + reserve p.mark s + cost (act w s.read) (p.mark s.read) := by
  have mv := moved s w
  have hlo := (bounds p.mark s).1
  have hhi := (bounds p.mark (step w s)).2
  cases a : act w s.read <;> cases c : p.mark s.read
  · simp only [a,ite_true] at mv
    have hb : b p.mark (step w s) = b p.mark s := by
      funext h
      simp only [b,mv,stayMark p s v a]
    have dir : (step w s).heading = L s.heading := by
      change Parity.turn (act w s.read) _ = _
      rw [a]; rfl
    by_cases z : room s = (0,0)
    · simp [reserve,mv,z,home,flag,cost]
    · have u : b p.mark s s.heading = false := by rw [b,old]; exact c
      simpa only [reserve,mv,z,ite_false,hb,dir,home,flag,cost,Nat.zero_add,Nat.add_zero]
        using decDist _ _ u (someMark ok z)
  · simp only [cost]; omega
  · simp only [cost]; omega
  · have h3 : reserve p.mark (step w s) ≤ 3 := by
      unfold reserve
      split
      · decide
      · next ha =>
        have hm := someMark (preserve p s v ok) ha
        have hx : b p.mark (step w s) (L (L (L (step w s).heading))) = false := by
          unfold b
          rw [lastPort s a,crossMark p s v a]
          exact congrArg Bool.not c
        unfold distance
        split <;> try decide
        split <;> try decide
        split <;> simp_all
    simp only [cost]; omega

end Credit
end TurmiteLean.Highways.FaceParity
