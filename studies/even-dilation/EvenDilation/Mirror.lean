import EvenDilation.Dilation

/-! # Corollary 9: mirror symmetry at every return -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-- The reflection (a, b) ↦ (a, −1 − b). -/
def mirror (x : Cell) : Cell := (x.1, -1-x.2)

def mirrorSide : Side → Side
  | .north => .south | .south => .north | .east => .east | .west => .west

/-- The reflected side. It is crossed the other way, so its cell is the image of the cell that was left. -/
def mirrorPosition (p : Position) : Position :=
  (mirror (neighbour p.1 p.2.opposite), mirrorSide p.2.opposite)

theorem mirrorPosition_home : mirrorPosition home = home := by decide

theorem next_mirror (r : Cell → Rotor) (h : ∀ x, r (mirror x) = r x) (p : Position) :
    next r (mirrorPosition (next r p)) = mirrorPosition p := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  have back : ∀ s : Side, neighbour (neighbour (a,b) s) s.opposite = (a,b) := by
    intro s; cases s <;> simp [neighbour, Side.opposite]
  simp only [next, mirrorPosition, back, h]
  cases r (a,b) <;> cases s <;>
    simp [Parity.turn, Parity.turnLeft, Parity.turnRight, neighbour, Side.opposite, mirrorSide, mirror] <;> omega

theorem on_mirror {r : Cell → Rotor} {L : Nat} (C : Closed r L) (h : ∀ x, r (mirror x) = r x) {p : Position}
    (hp : OnContour r p) : OnContour r (mirrorPosition p) := by
  obtain ⟨j,rfl⟩ := hp
  induction j with
  | zero => exact ⟨0, mirrorPosition_home.symm⟩
  | succ j ih =>
    rw [← C.on_next]
    change OnContour r (next r (mirrorPosition (next r (follow r home j))))
    rw [next_mirror r h]
    exact ih

theorem mirrorPosition_twice (p : Position) : mirrorPosition (mirrorPosition p) = p := by
  obtain ⟨⟨a,b⟩,s⟩ := p
  cases s <;> simp [mirrorPosition, mirror, mirrorSide, neighbour, Side.opposite] <;> omega

theorem on_mirror_iff {r : Cell → Rotor} {L : Nat} (C : Closed r L) (h : ∀ x, r (mirror x) = r x)
    (p : Position) : OnContour r (mirrorPosition p) ↔ OnContour r p :=
  ⟨fun hp => by have := on_mirror C h hp; rwa [mirrorPosition_twice] at this, on_mirror C h⟩

theorem passes_mirror {r : Cell → Rotor} {L : Nat} (C : Closed r L) (h : ∀ x, r (mirror x) = r x) (x : Cell) :
    passes r (mirror x) = passes r x := by
  have key : ∀ s, ind (OnContour r (mirror x, mirrorSide (Parity.turn (r x) s).opposite)) =
      ind (OnContour r (x,s)) := by
    intro s
    apply ind_congr
    rw [← C.on_next (p := (x,s)), ← on_mirror_iff C h (next r (x,s))]
    have back : neighbour (neighbour x (Parity.turn (r x) s)) (Parity.turn (r x) s).opposite = x := by
      obtain ⟨a,b⟩ := x
      generalize Parity.turn (r (a,b)) s = g
      cases g <;> simp [neighbour, Side.opposite]
    simp only [next, mirrorPosition, back]
  have kn := key .north
  have ke := key .east
  have ks := key .south
  have kw := key .west
  unfold passes
  cases e : r x <;>
    simp only [e, Parity.turn, Parity.turnLeft, Parity.turnRight, Side.opposite, mirrorSide] at kn ke ks kw <;>
    omega

theorem board_mirror {v : Word} {σ : Cell → Nat} (A : Admissible v σ) (h : ∀ x, σ (mirror x) = σ x) (i : Nat)
    (x : Cell) : board v σ i (mirror x) = board v σ i x := by
  induction i generalizing x with
  | zero => exact h x
  | succ i ih =>
    have hr : ∀ x, letters v (board v σ i) (mirror x) = letters v (board v σ i) x := fun x => by
      simp only [letters, ih]
    simp only [board, after, ih, passes_mirror (A.board i).closed hr]

end TurmiteLean.EvenDilation
