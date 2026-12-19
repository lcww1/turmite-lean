import Search
import Induction

/-! The charge of a right face for LRL. Faces are labelled by their
lower left corners. We keep the full tape until after applying the law. -/
namespace TurmiteLean.Highways.Radius
open Memory Short

def rightFace (z : Cell) : Side → Cell
  | .east => (z.1-1,z.2-1)
  | .north => (z.1,z.2-1)
  | .west => z
  | .south => (z.1-1,z.2)

def marked (c : Nat) : Nat := if c=0 then 0 else 1

def square (b : Cell → Nat) (f : Cell) : Nat :=
  b f + b (f.1+1,f.2) + b (f.1,f.2+1) + b (f.1+1,f.2+1)

def charge (s : State) (f : Cell) :=
  (square (fun z => marked (s.symbols z)) f +
    (if f = rightFace s.cell s.heading then 1 else 0)) % 2

private theorem phase_step (z : Cell) (d : Side) (a : Rotor) :
    height (rightFace (neighbour z (Parity.turn a d)) (Parity.turn a d)) % 2 =
    height (rightFace z d) % 2 := by
  cases d <;> cases a <;> simp only [Parity.turn,Parity.turnLeft,Parity.turnRight,
    height,rightFace,neighbour] <;> omega

private abbrev corner (f z : Cell) : Prop :=
  z=f ∨ z=(f.1+1,f.2) ∨ z=(f.1,f.2+1) ∨ z=(f.1+1,f.2+1)

private theorem cross_left (f z : Cell) (d : Side)
    (h : height f%2 = height (rightFace z d)%2) :
    let u := rightFace (neighbour z (Parity.turnLeft d)) (Parity.turnLeft d)
    (corner f z ↔ f=rightFace z d ∨ f=u) ∧ u≠rightFace z d := by
  cases d <;> simp [height,rightFace,Parity.turnLeft,neighbour,corner,Prod.ext_iff] at h ⊢ <;> omega

private theorem stay_right (z : Cell) (d : Side) :
    rightFace (neighbour z (Parity.turnRight d)) (Parity.turnRight d) = rightFace z d := by
  cases d <;> simp [rightFace,Parity.turnRight,neighbour]

private theorem square_update (b : Cell → Nat) (z f : Cell) (n : Nat) :
    square (fun a => if a=z then n else b a) f + (if corner f z then b z else 0) =
    square b f + (if corner f z then n else 0) := by
  by_cases h : corner f z
  · rw [ite_eq_left h,ite_eq_left h]
    rcases h with h|h|h|h <;> subst z <;> simp [square,Prod.ext_iff] <;> grind
  · unfold corner at h
    rw [ite_eq_right h,ite_eq_right h]
    simp only [square,ite_eq_right (Ne.symm (show z≠f from fun e => h (.inl e))),
      ite_eq_right (Ne.symm (show z≠(f.1+1,f.2) from fun e => h (.inr (.inl e)))),
      ite_eq_right (Ne.symm (show z≠(f.1,f.2+1) from fun e => h (.inr (.inr (.inl e))))),
      ite_eq_right (Ne.symm (show z≠(f.1+1,f.2+1) from fun e => h (.inr (.inr (.inr e)))))]

variable {s : State}

private theorem one_charge (v : Valid LRL s) (t : Nat) (f : Cell)
    (h : height f%2=height (rightFace (pos LRL s t) (dir LRL s t))%2) :
    charge (walk LRL s (t+1)) f = charge (walk LRL s t) f := by
  let z := pos LRL s t
  let d := dir LRL s t
  let b := fun a => marked (ink LRL s t a)
  let n := marked ((old LRL s t+1)%3)
  have up := square_update b z f n
  have change_b : (fun a => marked (ink LRL s (t+1) a)) =
      (fun a => if a=z then n else b a) := by
    funext a
    rw [next_ink]
    split <;> rfl
  unfold charge
  rw [change_b]
  change (_ + (if f = rightFace (pos LRL s (t+1)) (dir LRL s (t+1)) then 1 else 0)) % 2 = (square b f + (if f = rightFace z d then 1 else 0)) % 2
  rw [next_pos,next_dir]
  have bound : old LRL s t < 3 := read_valid v t
  have e : b z=marked (old LRL s t) := rfl
  rw [e] at up
  have cases3 : old LRL s t = 1 ∨ old LRL s t = 0 ∨ old LRL s t = 2 := by omega
  rcases cases3 with c|c
  · have a : letter LRL (old LRL s t)=.right := by rw [c];rfl
    rw [a,show Parity.turn .right d=Parity.turnRight d from rfl,stay_right]
    have m : n=marked (old LRL s t) := by unfold n;rw [c];rfl
    rw [m] at up ⊢
    rw [Nat.add_right_cancel up]
  · have a : letter LRL (old LRL s t)=.left := by rcases c with c|c <;> rw [c] <;> rfl
    have m : n+marked (old LRL s t)=1 := by unfold n;rcases c with c|c <;> rw [c] <;> rfl
    rw [a,show Parity.turn .left d=Parity.turnLeft d from rfl]
    obtain ⟨ff,ne⟩ := cross_left f z d h
    generalize rightFace (neighbour (pos LRL s t) (Parity.turnLeft d)) (Parity.turnLeft d) = u at ff ne ⊢
    by_cases h₁ : f = rightFace z d
    · have h₂ : f ≠ u := fun k => ne (k.symm.trans h₁)
      simp only [ite_eq_left (ff.mpr (.inl h₁))] at up
      rw [ite_eq_right h₂,ite_eq_left h₁]
      omega
    by_cases h₂ : f=u
    · simp only [ite_eq_left (ff.mpr (.inr h₂))] at up
      rw [ite_eq_left h₂,ite_eq_right h₁]
      omega
    have k : ¬corner f z := fun j => (ff.mp j).elim h₁ h₂
    simp only [ite_eq_right k] at up
    rw [ite_eq_right h₂,ite_eq_right h₁]
    exact congrArg (·%2) up

theorem right_charge (v : Valid LRL s) (t : Nat) (f : Cell)
    (h : height f%2=height (rightFace (pos LRL s t) (dir LRL s t))%2) :
    charge (walk LRL s t) f = charge s f := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [next_pos,next_dir,phase_step] at h
    exact (one_charge v i f h).trans (ih h)

end TurmiteLean.Highways.Radius
