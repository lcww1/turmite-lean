import TurmiteLean.Highways.WordWalker

/-!
# Even dilation definitions

The walker is `TurmiteLean.Highways.step` for a literal turn word. States are natural numbers below the
length of the word, and the walker reads the letter with that index. Section numbers refer to
`THEOREM.md`.

A side of the grid, crossed in a given direction, is recorded as the pair (cell entered, heading). Of these
pairs only the `Proper` ones can occur on a walk from the origin facing north. They correspond one to one to the
sides of the grid, because every side is crossed in one direction only.
-/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

/-- The letter that state `s` carries. This is the expression used by `Highways.step`. -/
def letter (w : Word) (s : Nat) : Rotor := w.turns[s]?.getD .left

/-- The word with every letter repeated `m` times. -/
def dilate (v : Word) (m : Nat) (hm : 0 < m) : Word where
  turns := v.turns.flatMap (List.replicate m)
  nonempty := by
    intro h
    obtain ⟨a, l, ha⟩ := List.exists_cons_of_ne_nil v.nonempty
    rw [ha, List.flatMap_cons] at h
    have := congrArg List.length h
    simp at this
    omega

/-- The literal walker from an arbitrary state. -/
def run (w : Word) (s : State) : Nat → State
  | 0 => s
  | t+1 => step w (run w s t)

/-- The walker at the origin, facing north, on the board `σ`. -/
def start (σ : Cell → Nat) : State := ⟨(0,0), .north, σ⟩

abbrev Position := Cell × Side

def pose (s : State) : Position := (s.cell, s.heading)

/-- The side `e₀`: the south side of the origin, crossed northward. -/
def home : Position := ((0,0), .north)

/-- The same cell, entered through its other entry side. -/
def flip (p : Position) : Position := (p.1, p.2.opposite)

/-- Colour-0 cells are entered vertically and colour-1 cells horizontally. -/
def Proper (p : Position) : Prop :=
  (p.1.1 + p.1.2) % 2 = 0 ↔ (p.2 = .north ∨ p.2 = .south)

/-- `F_r`: the next side when the letters are held fixed. -/
def next (r : Cell → Rotor) (p : Position) : Position :=
  (neighbour p.1 (Parity.turn (r p.1) p.2), Parity.turn (r p.1) p.2)

/-- The contour through `p`, one side at a time. -/
def follow (r : Cell → Rotor) (p : Position) : Nat → Position
  | 0 => p
  | j+1 => next r (follow r p j)

/-- The contour through the side `e₀`. -/
def OnContour (r : Cell → Rotor) (p : Position) : Prop := ∃ j, follow r home j = p

open Classical in
/-- 1 if `P` holds and 0 otherwise. -/
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

/-- `c(x)`: the number of sides of the contour through `e₀` that enter the cell `x`. -/
noncomputable def passes (r : Cell → Rotor) (x : Cell) : Nat :=
  ind (OnContour r (x,.north)) + ind (OnContour r (x,.east)) +
  ind (OnContour r (x,.south)) + ind (OnContour r (x,.west))

/-- The letters that the base ant, with word `dilate v 2`, sees on the board `σ`. -/
def letters (v : Word) (σ : Cell → Nat) (x : Cell) : Rotor := letter v (σ x / 2)

/-- The letters that the board of the walker shows. -/
def shown (w : Word) (s : State) (x : Cell) : Rotor := letter w (s.symbols x)

/-- (C1) and (C2) of section 1. Labels are natural numbers and only their parity matters. -/
structure IsCertificate (v : Word) (σ : Cell → Nat) (l : Position → Nat) : Prop where
  along : ∀ p, Proper p → l (next (letters v σ) p) % 2 = l p % 2
  cell : ∀ p, Proper p → σ p.1 % 2 = (l p + l (flip p)) % 2

/-- (H1): constant outside a finite set of cells. -/
def FinitelyChanged (σ : Cell → Nat) : Prop := ∃ (S : List Cell) (a : Nat), ∀ x, x ∉ S → σ x = a

/-- An admissible start of the base ant: valid states, (H1) and (H2). -/
structure Admissible (v : Word) (σ : Cell → Nat) : Prop where
  valid : ∀ x, σ x < 2 * v.turns.length
  finite : FinitelyChanged σ
  certified : ∃ l, IsCertificate v σ l

/-- The board after one lap: every cell advances by its number of passes. -/
noncomputable def after (v : Word) (σ : Cell → Nat) (x : Cell) : Nat :=
  (σ x + passes (letters v σ) x) % (2 * v.turns.length)

/-- `σ_i`. Part 1 proves that this is the board of the base ant at its `i`-th return. -/
noncomputable def board (v : Word) (σ : Cell → Nat) : Nat → Cell → Nat
  | 0 => σ
  | i+1 => after v (board v σ i)

open Classical in
/-- The length of the contour through `e₀`, or 0 if it does not close. -/
noncomputable def period (r : Cell → Rotor) : Nat :=
  if h : ∃ n, 0 < n ∧ follow r home n = home then (exists_least_nat _ h).choose else 0

/-- `L_i`. -/
noncomputable def lapLength (v : Word) (σ : Cell → Nat) (i : Nat) : Nat := period (letters v (board v σ i))

/-- `T_i`. -/
noncomputable def returnTime (v : Word) (σ : Cell → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => returnTime v σ i + lapLength v σ i

/-- The ant `X_k`: the word with letters repeated `2k` times, started on the board `kσ`. -/
def ant (v : Word) (σ : Cell → Nat) (k : Nat) (hk : 0 < k) (t : Nat) : State :=
  run (dilate v (2*k) (by omega)) (start fun x => k * σ x) t

end TurmiteLean.EvenDilation
