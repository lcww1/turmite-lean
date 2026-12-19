import Barrier

/-! An executable first-contact search in the physical lattice. The entry
direction is made east by taking coordinates along it and its left normal. -/
namespace TurmiteLean.Highways.Radius
open Memory

def frame (s : State) (z : Cell) : Cell :=
  let d := s.heading
  let e := Parity.turnLeft d
  (axis d z - axis d s.cell, axis e z - axis e s.cell)

def orient : Side → Side → Side
  | .east,d => d
  | .north,d => Parity.turnRight d
  | .west,d => d.opposite
  | .south,d => Parity.turnLeft d

private theorem turn_frame (d v : Side) (c : Rotor) :
    orient d (Parity.turn c v) = Parity.turn c (orient d v) := by
  cases d <;> cases v <;> cases c <;> rfl

private theorem move_frame (s : State) (z : Cell) (d : Side) :
    frame s (neighbour z d)=neighbour (frame s z) (orient s.heading d) := by
  unfold frame
  cases s.heading <;> cases d <;> apply Prod.ext <;>
    simp [Parity.turnLeft,Parity.turnRight,neighbour,orient,Side.opposite,axis] <;> omega

private theorem gap_frame (s : State) (z u : Cell) :
    gap (frame s z) (frame s u)=gap z u := by
  unfold frame gap
  cases s.heading <;> simp [axis,Parity.turnLeft] <;> omega

private theorem injective (s : State) {z u : Cell} (e : frame s z=frame s u) : z=u := by
  have h := gap_frame s z u
  rw [e] at h
  apply Prod.ext <;> unfold gap at h <;> omega

abbrev Trace := List (Cell × Nat)

def choices (w : Word) (r : Nat) (z : Cell) : Trace → List Nat
  | [] => if gap (-1,0) z ≤ r ∧ gap (0,0) z ≤ r then List.range w.turns.length else [0]
  | (p,c)::l => if p=z then [c] else
    if gap p z ≤ r then choices w r z l else (choices w r z l).filter (· == 0)

def close (w : Word) (r : Nat) : Nat → Cell → Side → Trace → Bool
  | 0,_,_,_ => false
  | k+1,z,d,l =>
    if z.1 < 0 then true else
    (choices w r z l).all fun c =>
      let v := Parity.turn (letter w c) d
      close w r k (neighbour z v) v ((z,(c+1)%w.turns.length)::l)

def check (w : Word) (r fuel : Nat) := close w r fuel (0,0) .east []

def trace (w : Word) (s : State) : Nat → Trace
  | 0 => []
  | i+1 => (frame s (pos w s i),(old w s i+1)%w.turns.length)::trace w s i

variable {w : Word} {s : State} {r : Nat}

private theorem frame_self (s : State) : frame s s.cell=(0,0) := by simp [frame]
private theorem frame_in (s : State) :
    frame s (neighbour s.cell s.heading.opposite)=(-1,0) := by
  rw [move_frame,frame_self]
  cases s.heading <;> rfl

theorem possible (valid : Valid w s) (rd : Ready r s) (q : Quiet w s r 0)
    (t i : Nat) (le : i≤t)
    (skip : ∀ k, i≤k → k<t → pos w s k≠pos w s t) :
    old w s t ∈ choices w r (frame s (pos w s t)) (trace w s i) := by
  induction i with
  | zero =>
    rw [trace,choices]
    split
    · exact List.mem_range.mpr (read_valid valid t)
    next h =>
      by_cases u : old w s t=0
      · simp [u]
      have nz : s.symbols (pos w s t)≠0 := by
        change ink w s t (pos w s t)≠0 at u
        rw [untouched le skip] at u
        exact u
      obtain ⟨_,a,b⟩ := rd _ nz
      apply False.elim; apply h
      rw [←frame_in s,←frame_self s,gap_frame,gap_frame]
      exact ⟨b,a⟩
  | succ i ih =>
    rw [trace,choices]
    split
    next eq =>
      have same := injective s eq
      have c : old w s t=(old w s i+1)%w.turns.length := by
        change ink w s t (pos w s t)=_
        rw [untouched le skip,next_ink,ite_eq_left same.symm]
      exact List.mem_singleton.mpr c
    next ne =>
      have all : ∀ k, i≤k → k<t → pos w s k≠pos w s t := by
        intro k l h
        by_cases e : k=i
        · subst k;exact fun u => ne (congrArg (frame s) u)
        exact skip k (by omega) h
      have found := ih (by omega) all
      split
      · exact found
      next far =>
        have zero : old w s t=0 := by
          apply Classical.byContradiction
          intro nz
          apply far
          rw [gap_frame]; exact q i t (by omega) (by omega) nz all
        exact List.mem_filter.mpr ⟨found,by simp [zero]⟩

theorem survives (valid : Valid w s) (rd : Ready r s) (a : Ahead w s)
    (q : Quiet w s r 0) (fuel t : Nat) :
    close w r fuel (frame s (pos w s t)) (orient s.heading (dir w s t)) (trace w s t) ≠ true := by
  induction fuel generalizing t with
  | zero => simp [close]
  | succ k ih =>
    intro ok
    rw [close,ite_eq_right (by have u := a t; simp only [frame]; omega)] at ok
    have hit := possible valid rd q t t (by omega) (fun _ _ _ => False.elim (by omega))
    have next := List.all_eq_true.mp ok (old w s t) hit
    apply ih (t+1)
    rw [next_pos,move_frame,next_dir,turn_frame,trace]
    exact next

theorem checked {fuel : Nat} (h : check w r fuel=true) : Barrier w r := by
  intro s valid rd a q
  apply survives valid rd a q fuel 0
  have orient0 : orient s.heading s.heading=.east := by cases s.heading <;> rfl
  change close w r fuel (frame s s.cell) (orient s.heading s.heading) []=true
  rw [orient0,frame_self]
  exact h

end TurmiteLean.Highways.Radius
