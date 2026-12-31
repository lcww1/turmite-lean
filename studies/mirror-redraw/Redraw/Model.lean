import EvenDilation.Mirror
import EvenDilation.Corollaries

/-!
A literal first-read mirror redraw. The pair list v spells the word
dilate v 2. A lap begins at home. Each fresh draw stamps a mirror pair.
The stored opening is revised lazily. The visible index is that opening
plus the visits so far, modulo the word length. No time bound or finite
box is part of the definition.
-/
namespace TurmiteLean.Redraw
open TurmiteLean.Highways TurmiteLean.EvenDilation

abbrev Grid := Cell → Nat
def size (v : Word) := 2 * v.turns.length
theorem size_pos (v : Word) : 0 < size v := by
  have := List.length_pos_iff.mpr v.nonempty
  unfold size
  omega

/-- None = free. A locked cell specifies its next turn. -/
def tag (v : Word) (a : Nat) : Option Rotor :=
  if a % 2 = 0 then none else some (letter v (a/2))

theorem tag_eq {v w : Word} {a b : Nat} :
    tag v a = tag w b ↔ a%2 = b%2 ∧
      (a%2 ≠ 0 → letter v (a/2) = letter w (b/2)) := by
  unfold tag
  split <;> split <;> simp_all <;> omega

/-- A single draw, including the choice within either locked class. -/
structure Draw (v : Word) where
  pick : Nat → Nat
  valid : ∀ i, i < size v → pick i < size v
  keep : ∀ i, i < size v → tag v (pick i) = tag v i

/-- Only choices on the free class must share a turn. -/
def Matched {v w : Word} (d : Draw v) (e : Draw w) : Prop :=
  ∀ i j, i < size v → j < size w → i%2 = 0 → j%2 = 0 →
    letter v (d.pick i / 2) = letter w (e.pick j / 2)

theorem mirror_twice (x : Cell) : mirror (mirror x) = x := by
  obtain ⟨a,b⟩ := x
  simp [mirror]
  omega

def pairAt (x y : Cell) := y = x ∨ y = mirror x
instance (x y : Cell) : Decidable (pairAt x y) := by unfold pairAt; infer_instance

theorem pair_mirror (x y : Cell) : pairAt x (mirror y) ↔ pairAt x y := by
  unfold pairAt
  constructor
  · rintro (h|h) <;> have e := congrArg mirror h <;> simp only [mirror_twice] at e
    · exact Or.inr e
    · exact Or.inl e
  · rintro (rfl|rfl)
    · exact Or.inr rfl
    · exact Or.inl (mirror_twice x)

structure Frame where
  opening : Grid
  pos : Position
  hits : Grid

def beginLap (g : Grid) : Frame := ⟨g, home, fun _ => 0⟩
def fresh (s : Frame) : Prop :=
  s.hits s.pos.1 = 0 ∧ s.hits (mirror s.pos.1) = 0
instance (s : Frame) : Decidable (fresh s) := by unfold fresh; infer_instance

def patch (s : Frame) (a : Nat) : Frame :=
  {s with opening := fun y => if pairAt s.pos.1 y then a else s.opening y}

def prepare {v : Word} (d : Draw v) (s : Frame) : Frame :=
  if fresh s then patch s (d.pick (s.opening s.pos.1)) else s

def visible (v : Word) (s : Frame) (x : Cell) :=
  (s.opening x + s.hits x) % size v

def physical (v : Word) (s : Frame) : State :=
  ⟨s.pos.1, s.pos.2, visible v s⟩

def moved (v : Word) (s : Frame) : Frame :=
  ⟨s.opening, pose (step (dilate v 2 (by decide)) (physical v s)),
    fun y => s.hits y + if y = s.pos.1 then 1 else 0⟩

def finish (v : Word) (s : Frame) : Frame :=
  if s.pos = home then beginLap (visible v s) else s

def tick {v : Word} (d : Draw v) (s : Frame) : Frame :=
  finish v (moved v (prepare d s))

/-- Draw index counts fresh pairs, including singletons, across all laps. -/
def walk {v : Word} (tape : Nat → Draw v) (a : Nat) : Nat → Frame × Nat
  | 0 => (beginLap (fun _ => a), 0)
  | n+1 =>
    let (s,k) := walk tape a n
    (tick (tape k) s, if fresh s then k+1 else k)

/-- The count representation makes exactly the original physical step. -/
theorem moved_physical (v : Word) (s : Frame) :
    physical v (moved v s) = step (dilate v 2 (by decide)) (physical v s) := by
  simp only [physical, moved, pose, step, State.read, State.mk.injEq, true_and]
  funext x
  by_cases h : x = s.pos.1
  · subst x
    simp [visible, size, Nat.mod_add_mod, Nat.add_assoc, length_dilate]
  · simp [visible, h]

theorem finish_physical (v : Word) (s : Frame) :
    physical v (finish v s) = physical v s := by
  unfold finish
  split
  · rename_i h
    simp [physical, beginLap, h]
    funext x
    simp [visible]
  · rfl

theorem tick_physical {v : Word} (d : Draw v) (s : Frame) :
    physical v (tick d s) = step (dilate v 2 (by decide)) (physical v (prepare d s)) := by
  rw [tick, finish_physical, moved_physical]

end TurmiteLean.Redraw
