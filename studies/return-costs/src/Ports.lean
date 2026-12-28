import Prior
/-!
A face and its four ports in Josh Miller's coordinates. The literal
LLRRL rule is the reflection of RRRLL on uniform phase one. A switch
below is a physical right turn (Miller left). Time t precedes move t+1.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
abbrev w (t : ℕ) := Window.walk world t
abbrev point (t : ℕ) := (w t).p
abbrev pixel (t : ℕ) (p : P) := (w t).v p
abbrev switch (t : ℕ) := 3 ≤ phase (w t)
def port (f : P) : Dir → P
| .N => f
| .E => (f.1+1,f.2)
| .S => (f.1+1,f.2+1)
| .W => (f.1,f.2+1)
def On (f : P) (i : Dir) (t : ℕ) := faceOf (w t) = f ∧ (w t).d = i
def Off (f : P) (t : ℕ) := faceOf (w t) ≠ f
def Quiet (z : P) (T : ℕ) := ∀ t < T, point t = z → ¬ switch t
def Blank (z : P) (T : ℕ) := ∀ t < T, point t ≠ z

theorem at_port {f : P} {i : Dir} {t : ℕ} (a : On f i t) : point t = port f i := by
  rw [← a.1,← a.2]
  unfold faceOf point
  cases (w t).d <;> simp [nw,port]

theorem ports {f : P} {i j : Dir} (e : port f i = port f j) : i = j := by
  cases i <;> cases j <;> simp [port,Prod.ext_iff] at e ⊢

theorem tick (z : P) (t : ℕ) :
    pixel (t+1) z = pixel t z + if z = point t then 1 else 0 := rfl

theorem mono (z : P) {a b : ℕ} (ab : a ≤ b) : pixel a z ≤ pixel b z := by
  induction b,ab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ u _ ih => rw [tick];omega

theorem phase_at {t : ℕ} {z : P} (e : point t = z) :
    switch t ↔ 3 ≤ pixel t z % 5 := by rw [← e];rfl

theorem prior {f : P} {i : Dir} {t : ℕ} (a : On f (right i) (t+1)) :
    point t = port f i ∧ (¬switch t → On f i t) := by
  obtain ⟨z,h⟩ := a
  change nw (go (point t) (out (w t))) (out (w t)) = f at z
  change out (w t) = right i at h
  rw [h] at z
  subst f
  constructor
  · cases i <;> simp [port,right,nw,go]
  intro k
  have b : phase (w t) < 3 := Nat.lt_of_not_le k
  rw [out,ite_eq_left b] at h
  have v : (w t).d = i := by
    cases d : (w t).d <;> cases i <;> simp [d,right] at h ⊢
  refine ⟨?_,v⟩
  unfold faceOf point
  rw [v]
  cases i <;> simp [nw,go,right]

theorem stay {f : P} {i : Dir} {t : ℕ} (a : On f i t) (h : ¬switch t) :
    On f (right i) (t+1) := by
  have e : out (w t) = right i := by
    rw [out,ite_eq_left (Nat.lt_of_not_le h),a.2]
  refine ⟨?_,e⟩
  change nw (go (point t) (out (w t))) (out (w t)) = f
  rw [e,at_port a]
  cases i <;> simp [nw,go,port,right]

theorem enter {f : P} {i : Dir} {t : ℕ} (even : diag f % 2 = 0)
    (hit : point t = port f i) (before : ¬On f i t) (h : switch t) :
    On f (right i) (t+1) := by
  have q : diag (point t) % 2 = axis (w t).d := pose_walk pose t
  rw [hit] at q
  have u : (w t).d ≠ i := by
    intro e
    apply before
    refine ⟨?_,e⟩
    change nw (point t) (w t).d = f
    rw [e,hit]
    cases i <;> simp [nw,port]
  have e : out (w t) = right i := by
    rw [out,ite_eq_right (Nat.not_lt_of_ge h)]
    cases j : (w t).d <;> cases i <;>
      simp [j,axis,port,diag,left,right] at q u even ⊢ <;> omega
  refine ⟨?_,e⟩
  change nw (go (point t) (out (w t))) (out (w t)) = f
  rw [e,hit]
  cases i <;> simp [nw,go,port,right]

theorem leaves {f : P} {i : Dir} {t : ℕ} (a : On f i t) (h : switch t) :
    Off f (t+1) := by
  change nw (go (point t) (out (w t))) (out (w t)) ≠ f
  rw [out,ite_eq_right (Nat.not_lt_of_ge h),a.2,at_port a]
  cases i <;> simp [nw,go,left,port,Prod.ext_iff]

structure Frame where
  f : P
  i : Dir
  even : diag f % 2 = 0
  away : f ≠ (0,0)

namespace Frame
variable (g : Frame)
def a := port g.f g.i
def b := port g.f (right g.i)
def c := port g.f (right (right g.i))
def e := port g.f (right (right (right g.i)))
def AtA (t : ℕ) := On g.f g.i t
def AtB (t : ℕ) := On g.f (right g.i) t
def AtC (t : ℕ) := On g.f (right (right g.i)) t
def AtD (t : ℕ) := On g.f (right (right (right g.i))) t
theorem diff : g.a ≠ g.b := fun h => by
  have := ports h
  cases i : g.i <;> simp [i,right] at this
theorem start : Off g.f 0 := fun h => g.away h.symm
end Frame
end TurmiteLean.Highways.PhaseOne.Returns
