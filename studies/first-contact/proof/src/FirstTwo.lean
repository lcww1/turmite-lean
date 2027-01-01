import BirthBase
import PayAsRead
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

open BeforeOpening
variable {j t i : ℕ} {z : P}

theorem side (i : ℕ) :
    faceOf (w i) = outer (point i) ∨ faceOf (w i) = inner (point i) := by
  have a := Window.face_ends (pose_walk pose i)
  change faceOf (w i) = (ends (point i)).1 ∨ faceOf (w i) = (ends (point i)).2 at a
  unfold outer inner
  split
  · exact a.symm
  exact a

theorem after_switch (s : switch i) :
    (faceOf (w (i+1)) = outer (point i) ∧ row i + 1 = ringAt i) ∨
    (faceOf (w (i+1)) = inner (point i) ∧ row i = ringAt i) := by
  have u : diag (point i) % 2 = axis (w i).d := pose_walk pose i
  have h : ∀ (x : P) (d : Dir), diag x % 2 = axis d →
    (nw x d = outer x ∧ nw (go x (left d)) (left d) = inner x) ∨
    (nw x d = inner x ∧ nw (go x (left d)) (left d) = outer x) := by
    intro x d a
    cases d <;> simp [axis] at a <;> unfold outer inner <;>
      split <;> simp [ends,a,nw,go,left]
  have e : faceOf (w (i+1)) = nw (go (point i) (left (w i).d)) (left (w i).d) := by
    change nw (go (point i) (out (w i))) (out (w i)) = _
    rw [out,ite_eq_right (Nat.not_lt_of_ge s)]
  rw [e]
  change (_ ∧ Ant.norm (nw (point i) (w i).d) + 1 = _) ∨
    (_ ∧ Ant.norm (nw (point i) (w i).d) = _)
  rcases h (point i) (w i).d u with ⟨x,y⟩|⟨x,y⟩
  · exact .inr ⟨y,by rw [x];exact (geometry (point i)).2.1⟩
  · exact .inl ⟨y,by rw [x];exact (geometry (point i)).2.2.1⟩

/-- A face not yet activated can have been occupied only by entering
from farther out. No claim about later visits after the next opening. -/
theorem bypass (far : 1 < shell z) (free : owner z ∉ (thirds 0 t).image owner)
    (prior : i ≤ t) (hit : faceOf (w i) = outer z) :
    ∃ v < i, row v = shell z + 1 ∧ switch v ∧ inner (point v) = outer z := by
  induction i with
  | zero =>
    have h : row 0 = shell z := (congrArg Ant.norm hit).trans (geometry z).2.1
    have : row 0 = 0 := by rfl
    omega
  | succ i ih =>
    by_cases s : switch i
    · rcases after_switch s with ⟨e,r⟩ | ⟨e,r⟩
      · have a : owner (point i) = owner z :=
          faithful (aligned _) (aligned _) (e.symm.trans hit)
        have v : shell (point i) = shell z := by rw [← owner_eq,a,owner_eq]
        have q := (phase_at (z:=point i) rfl).mp s
        have k := tick (point i) i
        rw [ite_eq_left rfl] at k
        have u := mono (point i) prior
        refine (free (mem_image.mpr ⟨point i,?_,a⟩)).elim
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_image.mpr ⟨i,mem_range.mpr prior,rfl⟩,by omega⟩,by omega⟩
      · have g := (geometry (point i)).2.2.1
        rw [← e,hit,(geometry z).2.1] at g
        exact ⟨i,by omega,r.trans g.symm,s,e.symm.trans hit⟩
    have a := stay (show On (faceOf (w i)) (w i).d i from ⟨rfl,rfl⟩) s
    obtain ⟨v,b,u⟩ := ih (by omega) (a.1.symm.trans hit)
    exact ⟨v,by omega,u⟩

theorem lower_at_front (b : Birth j t) (empty : shellOne (j+1) t = 0)
    (prior : i ≤ t) (hit : point i = point t) : row i = j+2 := by
  have k := b.1
  rcases side i with e|e <;> rw [hit] at e
  · obtain ⟨v,l,u,_⟩ := bypass (by omega) b.2.2 prior e
    have h := (empty_iff _ _).mp empty v (show v ≤ t by omega)
    omega
  have r := (geometry (point t)).2.2.1
  rw [row,e];omega

theorem local_charge {d : ℕ} (far : d+1 < shell z) (read : point i = z)
    (prior : i ≤ t) (eligible : entries 0 i < entries 0 t) : entries 0 i ∈ reached d t := by
  have h := incident i
  rw [ringAt,read] at h
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,eligible⟩, rfl⟩

#print axioms lower_at_front
#print axioms local_charge
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
