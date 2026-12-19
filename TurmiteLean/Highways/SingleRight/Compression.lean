import TurmiteLean.Highways.SingleRight.SecondHighway

/-!
# Exact compression of the blank transient

At symbol c store the number of future left departures before the next
right, counting the current departure. A counter, clock or number of laps
can be affine in k. All guards below compare natural coefficients, so
one accepted computation works for every k simultaneously.
-/

namespace TurmiteLean.Highways.SingleRight.Compression

structure Line where
  base : Nat
  slope : Nat
  deriving DecidableEq

def Line.atK (a : Line) (k : Nat) := a.base + a.slope*k
def Line.fits (a b : Line) := a.base ≤ b.base ∧ a.slope ≤ b.slope
def Line.take (a q : Line) : Line := ⟨a.base-q.base,a.slope-q.slope⟩
def Line.tick (a : Line) : Line := ⟨a.base+1,a.slope⟩
def Line.addLaps (a q : Line) : Line := ⟨a.base+4*q.base,a.slope+4*q.slope⟩
def one : Line := ⟨1,0⟩

variable {a b : Line}

theorem Line.le (h : a.fits b) (k : Nat) : a.atK k ≤ b.atK k :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_right k h.2)

theorem Line.sub (h : a.fits b) (k : Nat) :
    (b.take a).atK k = b.atK k - a.atK k := by
  have hs := Nat.mul_le_mul_right k h.2
  have hb := h.1
  simp only [take,atK,Nat.sub_mul]
  omega

theorem Line.tick_eq (a : Line) (k : Nat) : a.tick.atK k = a.atK k+1 := by
  simp only [tick,atK]; omega

theorem Line.laps_eq (a q : Line) (k : Nat) :
    (a.addLaps q).atK k = a.atK k + 4*q.atK k := by
  simp only [addLaps,atK,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

theorem Line.ext01 (e₀ : a.atK 0 = b.atK 0) (e₁ : a.atK 1 = b.atK 1) : a = b := by
  cases a; cases b
  simp [atK] at *
  omega

def colour (m z : Nat) := if z = m+1 then m+1 else m-z

theorem subtract_laps {m z q : Nat} (hz : z ≤ m+1) (hq : q ≤ z) :
    Bump m q (colour m z) (colour m (z-q)) := by
  unfold Bump colour
  repeat' split <;> try omega

structure Board where
  cell : Cell
  heading : Side
  clock : Line
  tape : Cell → Line

def Board.state (s : Board) (m k : Nat) : State :=
  ⟨s.cell,s.heading,fun p => colour m ((s.tape p).atK k)⟩

def putLine (f : Cell → Line) (p : Cell) (v : Line) :=
  fun z => if z = p then v else f z

def initial (m : Line) : Board := ⟨(0,0),.north,⟨0,0⟩,fun _ => m⟩

def move (s : Board) (e : Side) (write : Line) : Board :=
  ⟨neighbour s.cell e,e,s.clock.tick,putLine s.tape s.cell write⟩

def square (s : Board) (x y z : Cell) (q : Line) : Board :=
  let f := s.tape
  let change := fun g p => putLine g p ((f p).take q)
  ⟨s.cell,s.heading,s.clock.addLaps q,change (change (change (change f s.cell) x) y) z⟩

/-- An inductive finite certificate. Each constructor is a local check.
The four corners in a square are named in physical departure order. -/
inductive Reached (m : Line) : Board → Prop where
  | start : Reached m (initial m)
  | right {s} (past : Reached m s) (zero : s.tape s.cell = ⟨0,0⟩) :
      Reached m (move s (Parity.turnRight s.heading) m.tick)
  | left {s} (past : Reached m s) (pos : one.fits (s.tape s.cell)) :
      Reached m (move s (Parity.turnLeft s.heading) ((s.tape s.cell).take one))
  | laps {s} (past : Reached m s) (x y z : Cell) (e g h : Side) (q : Line)
      (de : Parity.turnLeft s.heading = e) (eg : Parity.turnLeft e = g)
      (gh : Parity.turnLeft g = h) (hd : Parity.turnLeft h = s.heading)
      (px : neighbour s.cell e = x) (xy : neighbour x g = y)
      (yz : neighbour y h = z) (zp : neighbour z s.heading = s.cell)
      (distinct : s.cell ≠ x ∧ s.cell ≠ y ∧ s.cell ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
      (p₀ : q.fits (s.tape s.cell)) (p₁ : q.fits (s.tape x))
      (p₂ : q.fits (s.tape y)) (p₃ : q.fits (s.tape z)) :
      Reached m (square s x y z q)

variable {M : Line} {s : Board}

theorem Reached.bound (h : Reached M s) (k : Nat) (p : Cell) :
    (s.tape p).atK k ≤ M.atK k + 1 := by
  induction h generalizing p with
  | start => simp [initial]
  | right _ _ ih =>
    simp only [move,putLine]
    split
    · exact Nat.le_of_eq (Line.tick_eq _ _)
    · exact ih p
  | left _ pos ih =>
    simp only [move,putLine]
    split
    · rw [Line.sub pos]
      exact Nat.le_trans (Nat.sub_le _ _) (ih _)
    · exact ih p
  | laps _ x y z e g h q _ _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ ih =>
    simp only [square,putLine]
    repeat' split
    all_goals first
      | rw [Line.sub h₃]; exact Nat.le_trans (Nat.sub_le _ _) (ih _)
      | rw [Line.sub h₂]; exact Nat.le_trans (Nat.sub_le _ _) (ih _)
      | rw [Line.sub h₁]; exact Nat.le_trans (Nat.sub_le _ _) (ih _)
      | rw [Line.sub h₀]; exact Nat.le_trans (Nat.sub_le _ _) (ih _)
      | exact ih p

private theorem paint_put (m k : Nat) (f : Cell → Line) (p : Cell) (v : Line) :
    (fun z => colour m ((putLine f p v z).atK k)) =
    put (fun z => colour m ((f z).atK k)) p (colour m (v.atK k)) := by
  funext z
  simp only [putLine,put]
  split <;> rfl

theorem Reached.sound (h : Reached M s) (k : Nat) :
    orbit (word (M.atK k)) (s.clock.atK k) = s.state (M.atK k) k := by
  let m := M.atK k
  induction h with
  | start =>
    simp [Board.state, initial, colour, Line.atK, orbit, blank]
  | @right s _ zero ih =>
    have tr := single (area := [s.cell]) (p := s.cell) (d := s.heading) (m := m)
      (f := (s.state m k).symbols) (x := m) (y := m+1) (r := true) (by simp)
      (by simp [Board.state, zero, Line.atK, colour, m]) (by simp)
      (Nat.mod_eq_of_lt (by omega))
    change orbit _ (s.clock.tick.atK k) = _
    rw [Line.tick_eq, orbit, ih]
    change run m (s.state m k) 1 = _
    rw [show run m (s.state m k) 1 = _ from tr.finish]
    simp only [Board.state,move,paint_put,Line.tick_eq,m,↓reduceIte]
    simp [colour]
  | @left s past pos ih =>
    have ge : 1 ≤ (s.tape s.cell).atK k := by simpa [one,Line.atK] using Line.le pos k
    have ok := subtract_laps (past.bound k s.cell) ge
    obtain ⟨v,hv,wr,hz⟩ := Bump.next (k := 0) ok
    have tr := single (area := [s.cell]) (p := s.cell) (d := s.heading) (m := m)
      (f := (s.state m k).symbols) (by simp) rfl (decide_eq_false hv) wr
    change orbit _ (s.clock.tick.atK k) = _
    rw [Line.tick_eq, orbit, ih]
    change run m (s.state m k) 1 = _
    rw [show run m (s.state m k) 1 = _ from tr.finish]
    simp only [Board.state,move,paint_put,Line.sub pos,← hz.zero]
    simp [one, Line.atK, m]
  | @laps s past x y z e g h q de eg gh hd px xy yz zp dist h₀ h₁ h₂ h₃ ih =>
    have tr := SingleRight.laps (area := [s.cell,x,y,z]) (f := (s.state m k).symbols)
      de eg gh hd px xy yz zp (by simp) (by simp) (by simp) (by simp) dist
      (subtract_laps (past.bound k _) (Line.le h₀ k))
      (subtract_laps (past.bound k _) (Line.le h₁ k))
      (subtract_laps (past.bound k _) (Line.le h₂ k))
      (subtract_laps (past.bound k _) (Line.le h₃ k))
    have eq := tr.finish
    rw [List.length_replicate] at eq
    change orbit _ ((s.clock.addLaps q).atK k) = _
    rw [Line.laps_eq]
    have tail := congrFun (orbit_tail (M.atK k) (s.clock.atK k)) (4*q.atK k)
    rw [tail, ih]
    change run m (s.state m k) (4*q.atK k) = _
    refine eq.trans ?_
    simp only [Board.state,square,paint_put,Line.sub h₀,Line.sub h₁,Line.sub h₂,Line.sub h₃]
    rfl

end TurmiteLean.Highways.SingleRight.Compression
