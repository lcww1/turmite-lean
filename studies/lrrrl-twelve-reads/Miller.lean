import Std

/- Josh Miller, lrrrl-five-reads, 28d2655. We use the grid of clockwise rooms.
   A direction points OUT from the room, including for the entrance port. -/
namespace Miller
abbrev Pt := Int × Int
inductive Dir where | e | s | w | n deriving DecidableEq, Repr
open Dir

def cw : Dir → Dir | e => s | s => w | w => n | n => e
def back (d : Dir) := cw (cw d)
def ccw (d : Dir) := cw (back d)
def step (r : Pt) : Dir → Pt
  | e => (r.1+1,r.2)
  | s => (r.1,r.2-1)
  | w => (r.1-1,r.2)
  | n => (r.1,r.2+1)
def axis : Dir → Int | e | w => 0 | _ => 1
def mark (r : Pt) (d : Dir) := (r.1+r.2+axis d)%2

structure Path where
  pos : Nat → Pt
  entry : Nat → Dir
  exit : Nat → Dir
  follows : ∀ i, pos (i+1) = step (pos i) (exit i)
  enters : ∀ i, entry (i+1) = back (exit i)
  escape : ∀ r, ∃ k, ∀ i, k ≤ i → pos i ≠ r

namespace Path
variable (w : Path)
/-- A good port can be crossed only once. A first entry in a clean room
finds the next clockwise port unread. The witness can precede J. -/
structure Clean (J : Nat) : Prop where
  first : ∀ i, J ≤ i → ∃ j, w.pos j = w.pos i ∧ j ≤ i ∧ w.exit j = cw (w.entry j)
  separate : ∀ i, J ≤ i → w.entry i ≠ w.exit i
  unique : ∀ i, J ≤ i → ∀ j, j < i → w.pos j = w.pos i →
    w.entry i ≠ w.entry j ∧ w.entry i ≠ w.exit j ∧
    w.exit i ≠ w.entry j ∧ w.exit i ≠ w.exit j

private theorem ports (a b d : Dir) (h : a ≠ b) (p : a ≠ d)
    (q : a ≠ cw d) (r : b ≠ d) (s : b ≠ cw d) :
    b = cw a ∨ (b = ccw a ∧ d = cw a) := by
  cases a <;> cases b <;> cases d <;> simp_all [cw,ccw,back]

variable {w} {J : Nat}
theorem alternative (c : w.Clean J) {i} (hi : J ≤ i) :
    w.exit i = cw (w.entry i) ∨ (w.exit i = ccw (w.entry i) ∧
      ∃ j, j < i ∧ w.pos j = w.pos i ∧ w.entry j = cw (w.entry i)) := by
  obtain ⟨j,h,e,k⟩ := c.first i hi
  by_cases same : j = i
  · subst j; exact .inl k
  have lt : j < i := by omega
  obtain ⟨a,b,d,f⟩ := c.unique i hi j lt h
  rw [k] at b f
  rcases ports _ _ _ (c.separate i hi) a b d f with u|⟨u,v⟩
  · exact .inl u
  exact .inr ⟨u,j,lt,h,v⟩

private theorem flip (r : Pt) (a b : Dir) (h : b = cw a ∨ b = ccw a) :
    mark (step r b) (back b) = mark r a := by
  rcases h with h|h <;> subst b <;> cases a <;>
    simp [mark,step,cw,back,ccw,axis] <;> omega

theorem fixed (c : w.Clean J) {i} (hi : J ≤ i) :
    mark (w.pos i) (w.entry i) = mark (w.pos J) (w.entry J) := by
  induction i with
  | zero => have : J = 0 := by omega
            rw [this]
  | succ i ih =>
    by_cases h : i+1 = J
    · rw [h]
    have g : J ≤ i := by omega
    rw [w.follows,w.enters,← ih g]
    apply flip
    exact (alternative c g).imp_right And.left

theorem cutoff (w : Path) (J : Nat) :
    ∃ K, J ≤ K ∧ ∀ i, K ≤ i → ∀ j, j < J → w.pos i ≠ w.pos j := by
  induction J with
  | zero => exact ⟨0,by omega,by intros; omega⟩
  | succ j ih =>
    obtain ⟨a,ha,avoid⟩ := ih
    obtain ⟨b,hb⟩ := w.escape (w.pos j)
    refine ⟨max (a+1) b,by omega,?_⟩
    intro i h k e
    by_cases eq : k = j
    · subst k; exact hb i (by omega)
    exact avoid i (by omega) k (by omega)

theorem noClean (w : Path) (J) (c : w.Clean J) : False := by
  obtain ⟨K,hK,avoid⟩ := w.cutoff J
  have turn (i) (hi : K ≤ i) : w.exit i = cw (w.entry i) := by
    rcases alternative c (show J ≤ i by omega) with u|⟨_,j,_,h,g⟩
    · exact u
    have hj : J ≤ j := Nat.le_of_not_lt (fun a => avoid i hi j a h.symm)
    have eq := (fixed c hj).trans (fixed c (show J ≤ i by omega)).symm
    rw [h,g] at eq
    generalize w.entry i = a at eq
    cases a <;> simp [mark,cw,axis] at eq <;> omega
  have loop : w.pos (K+1+1+1+1) = w.pos K ∧ w.entry (K+1+1+1+1) = w.entry K := by
    simp only [w.follows,w.enters,turn K (by omega),turn (K+1) (by omega),
      turn (K+1+1) (by omega),turn (K+1+1+1) (by omega)]
    cases w.entry K <;> simp [step,cw,back]
  exact (c.unique _ (by omega) K (by omega) loop.1.symm).1 loop.2
end Path
end Miller
