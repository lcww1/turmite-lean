import TurmiteLean.Parity.PairedDepartureBudget

/-! A concrete blank-walk plateau disproving the coefficient-one signed-pair bound. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.Example

private structure Cursor where
  cell : Cell
  heading : Side
  board : List (Cell × Symbol)

private def read (s : Cursor) (c : Cell) : Symbol := (s.board.lookup c).getD 0
private def exitDir (s : Cursor) := turn (rotorOf (read s s.cell)) s.heading
private def advance (s : Cursor) : Cursor :=
  ⟨neighbour s.cell (exitDir s), exitDir s, (s.cell, read s s.cell + 1) :: s.board⟩
private def start : Cursor := ⟨(0,0), .north, []⟩

private def after : Nat → Cursor → Cursor
  | 0, s => s
  | n+1, s => after n (advance s)

private def events : Nat → Cursor → List Event
  | 0, _ => []
  | n+1, s => (s.cell,exitDir s) :: events n (advance s)

private def Represents (s : Cursor) (w : WalkerState) : Prop :=
  s.cell = w.cell ∧ s.heading = w.heading ∧ ∀ c, read s c = w.symbols c

private theorem move_rep {s : Cursor} {w : WalkerState} (h : Represents s w) :
    Represents (advance s) (step w) := by
  obtain ⟨pos,dir,board⟩ := h
  have e : exitDir s = exitSide w := by simp [exitDir,exitSide,board,pos,dir]
  refine ⟨by simp [advance,step,pos,e], by simp [advance,step,e], ?_⟩
  intro c
  by_cases eq : c = w.cell
  · simp [advance,step,read,pos,eq,← board w.cell]
  · have ne : (c == w.cell) = false := beq_eq_false_iff_ne.mpr eq
    simp [advance,step,read,List.lookup_cons,pos,eq,ne,← board c]

private theorem after_rep {s : Cursor} (a n : Nat) (h : Represents s (W blank a)) :
    Represents (after n s) (W blank (a+n)) := by
  induction n generalizing a s with
  | zero => simpa [after] using h
  | succ n ih =>
    simpa [after,Nat.add_assoc,Nat.add_comm 1 n] using ih (a+1) (move_rep h)

private theorem events_eq {s : Cursor} (a n : Nat) (h : Represents s (W blank a)) :
    events n s = trace blank a n := by
  induction n generalizing a s with
  | zero => simp [events,trace]
  | succ n ih =>
    simp only [events,trace]
    rw [ih (a+1) (move_rep h)]
    simp [exitDir,exitSide,h.1,h.2.1,h.2.2]

private theorem initial_rep : Represents start (W blank 0) :=
  ⟨rfl,rfl,fun _ => rfl⟩

private def audit (opening block : List Event) (p q : Cell × Side) : Bool :=
  let sites := (opening.map Prod.fst).eraseDups
  sites.length == 64 && block.all (fun e => sites.contains e.1) &&
    p == ((0,0),.north) && q == ((0,0),.north) &&
    variation (failedEvents sites block) == 214 &&
    (sites.filter (fun c => c.1 == 1)).length == 8 &&
    net (.horizontal,1) (failedEvents sites block) == -34

private def pose (s : Cursor) : Cell × Side := (s.cell,s.heading)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem numeric :
    audit (events 332 start) (events 740 (after 332 start))
      (pose (after 332 start)) (pose (after 1072 start)) = true := by decide +kernel

/-- At clocks 332 and 1072 the blank walk returns to (0,N). Its opening
footprint has 64 cells, all 740 departures stay in it, and the failed pairs
have 214 units of signed traffic, or 107 pairs after line cancellation. Column 1 alone has a surplus of 17
west-going pairs across eight opening cells. -/
theorem plateau_64 :
    let L := ((trace blank 0 332).map Prod.fst).eraseDups
    L.length = 64 ∧ (∀ e ∈ trace blank 332 740, e.1 ∈ L) ∧
      AtOrigin (W blank 332) ∧ AtOrigin (W blank 1072) ∧
      variation (failedEvents L (trace blank 332 740)) = 214 ∧
      (L.filter (fun c => c.1 == 1)).length = 8 ∧
      net (.horizontal,1) (failedEvents L (trace blank 332 740)) = -34 := by
  have h := numeric
  have a := after_rep 0 332 initial_rep
  have b := after_rep 0 1072 initial_rep
  simp only [Nat.zero_add] at a b
  rw [events_eq 0 332 initial_rep, events_eq 332 740 a] at h
  simp [audit,pose,a.1,a.2.1,b.1,b.2.1,AtOrigin,and_assoc] at h ⊢
  exact h

end TurmiteLean.Parity.PairedDepartureBudget.Example
