import Power
namespace TurmiteLean.Highways.Short
open Memory

def axis : Side → Nat
  | .north | .south => 0
  | .east | .west => 1

theorem alternate (w : Word) (t : Nat) : axis (dir w blank t)=t%2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next_dir]
    cases e : dir w blank t <;> rw [e] at ih <;>
      cases letter w (old w blank t) <;>
      simp only [Parity.turn,Parity.turnLeft,Parity.turnRight,axis] at * <;> omega

theorem move_injective (z v : Cell) (d e : Side)
    (h : neighbour (shift v z) d=shift v (neighbour z e)) : d=e := by
  cases d <;> cases e <;> simp [neighbour,shift,Prod.ext_iff] at * <;> omega

theorem following {w : Word} {a p t : Nat} {v : Cell}
    (tr : Translates w blank a p v) (ht : a≤t) :
    dir w blank (t+p+1) = dir w blank (t+1) := by
  have h := tr (t+1) (by omega)
  rw [show t+1+p=t+p+1 by omega,next_pos,next_pos,tr t ht] at h
  exact move_injective _ _ _ _ h

theorem even_period {w : Word} {a p : Nat} {v : Cell}
    (tr : Translates w blank a p v) : p%2=0 := by
  have h := congrArg axis (following tr (Nat.le_refl a))
  rw [alternate,alternate] at h
  omega

/-- The sign of the edge leaving at t. On even offsets the axis is identical. -/
def sign (w : Word) (t : Nat) : Bool :=
  match dir w blank (t+1) with
  | .north | .east => false
  | .south | .west => true

def EndsAlike (w : Word) (T k p : Nat) : Prop :=
  ∀ j, j<k → sign w (T-k+j)=sign w (T-k-p+j)

def Unique (w : Word) (T k Q : Nat) : Prop :=
  ∀ p, 0<p → p≤Q → p%2=0 → ¬EndsAlike w T k p

/-- One finite scan excludes a triangle of possible onsets and periods,
including zero drift. No assumption of eventual read repetition is needed. -/
theorem onset {w : Word} {T k Q a p : Nat} {v : Cell} (u : Unique w T k Q)
    (tr : Translates w blank a p v) (hp : 0<p) (hq : p≤Q) : T<a+p+k := by
  apply Classical.byContradiction
  intro bad
  apply u p hp hq (even_period tr)
  intro j hj
  have eq := following (t:=T-k-p+j) tr (by omega)
  rw [show T-k-p+j+p+1=T-k+j+1 by omega] at eq
  unfold sign
  rw [eq]

theorem onset_power {w : Word} {T k Q a p copies : Nat} {v : Cell}
    {positive : 0<copies} (u : Unique w T k Q)
    (tr : Translates (power w copies positive) blank a p v) (hp : 0<p) (hq : p≤Q) :
    T<a+p+k :=
  onset u ((same_translation _ _ _ _ _ _).mp tr) hp hq

end TurmiteLean.Highways.Short
