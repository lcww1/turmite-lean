import ByColour
/-!
Two directed switches on the return leg. Tangent coordinate increases
from the face beyond B towards the face beyond A. This does not require
a short interval or an unchanging exterior.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Frame
open Ant Window
def level (g : Frame) (u : P) : ℤ :=
  match g.i with
  | .N => g.f.1-u.1
  | .E => g.f.2-u.2
  | .S => u.1-g.f.1
  | .W => u.2-g.f.2

def atLevel (g : Frame) (t : ℕ) := g.level (faceOf (w t))

variable {g : Frame} {i j : ℕ}

theorem fromMinus (a : g.Pass 3 i) : g.atLevel (i+2) = -1 := by
  change g.level (nw (go (point (i+1)) (out (w (i+1)))) (out (w (i+1)))) = -1
  rw [out,ite_eq_right (Nat.not_lt_of_ge a.switchB),a.onB.2,at_port a.onB]
  cases e : g.i <;> simp [e,go,nw,right,left,port,level]

theorem toPlus (a : g.Pass 4 j) : g.atLevel j = 1 := by
  have p := a.onB.2
  change out (w j) = right g.i at p
  rw [out,ite_eq_right (Nat.not_lt_of_ge a.switchA)] at p
  change g.level (nw (point j) (w j).d) = 1
  rw [a.atA]
  cases e : g.i <;> cases f : (w j).d <;>
    simp [e,f,Frame.a,port,nw,right,left,level] at p ⊢

theorem unit (g : Frame) (t : ℕ) :
    g.atLevel (t+1) ≤ g.atLevel t + 1 ∧
    (g.atLevel (t+1) = g.atLevel t + 1 → switch t) := by
  change g.level (nw (go (point t) (out (w t))) (out (w t))) ≤
    g.level (nw (point t) (w t).d) + 1 ∧
    (g.level (nw (go (point t) (out (w t))) (out (w t))) =
      g.level (nw (point t) (w t).d) + 1 → switch t)
  rw [out]
  split <;> cases e : g.i <;> cases f : (w t).d <;>
    simp [switch,e,nw,go,right,left,level] <;> omega

theorem cut {m : ℤ} (lt : i ≤ j) (u : g.atLevel i ≤ m) (v : m < g.atLevel j) :
    ∃ k, i ≤ k ∧ k < j ∧ g.atLevel k = m ∧ g.atLevel (k+1) = m+1 ∧ switch k := by
  induction j,lt using Nat.le_induction with
  | base => omega
  | succ j h ih =>
    by_cases q : m < g.atLevel j
    · obtain ⟨k,l,r,a,b,c⟩ := ih q
      exact ⟨k,l,by omega,a,b,c⟩
    · obtain ⟨a,b⟩ := unit g j
      exact ⟨j,h,by omega,by omega,by omega,b (by omega)⟩

theorem detour (a : g.Pass 3 i) (b : g.Pass 4 j) (l : i+1 < j) :
    ∃ u v, i+2 ≤ u ∧ u < v ∧ v < j ∧
    switch u ∧ switch v ∧ g.atLevel u = -1 ∧ g.atLevel (u+1) = 0 ∧
    g.atLevel v = 0 ∧ g.atLevel (v+1) = 1 ∧
    (point u ≠ g.a ∧ point u ≠ g.b) ∧ (point v ≠ g.a ∧ point v ≠ g.b) := by
  obtain ⟨v,r,s,f,h,p⟩ := cut (g:=g) (i:=i+2) (j:=j) (m:=0)
    (by omega) (by rw [fromMinus a];decide) (by rw [toPlus b];decide)
  obtain ⟨u,k,n,c,d,q⟩ := cut (m:=-1) r (le_of_eq (fromMinus a)) (by rw [f];decide)
  exact ⟨u,v,k,n,s,q,p,c,d,f,h,isolated a b (by omega) (by omega),isolated a b (by omega) s⟩

end TurmiteLean.Highways.PhaseOne.Returns.Frame
