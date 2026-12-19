import Radius

/-! An exact moving square. We keep its lower-left corner and the physical
head separately. An evicted site may re-enter the square, but its previous
colour is no longer retained. -/
namespace TurmiteLean.Highways.Radius
open Memory

def containsAt (r : Nat) (b z : Cell) :=
  b.1 ≤ z.1 ∧ z.1 ≤ b.1+r ∧ b.2 ≤ z.2 ∧ z.2 ≤ b.2+r

def slide (r : Nat) (b z : Cell) : Cell :=
  (max (z.1-r) (min z.1 b.1), max (z.2-r) (min z.2 b.2))

def lower (r : Nat) (path : Nat → Cell) : Nat → Cell
  | 0 => path 0
  | j+1 => slide r (lower r path j) (path (j+1))

variable {r : Nat} {b z : Cell} {path : Nat → Cell} {i j : Nat}

theorem slide_iff (inBox : containsAt r b z) (p : Cell) :
    containsAt r (slide r b p) z ↔ gap p z ≤ r := by
  unfold containsAt at inBox ⊢
  simp only [gap,slide]
  omega

theorem slide_move (inBox : containsAt r b z) (d : Side) :
    slide r b (neighbour z d) = b ∨ slide r b (neighbour z d) = neighbour b d := by
  unfold containsAt at inBox
  cases d <;> simp only [slide,neighbour,Prod.ext_iff] <;> omega

theorem head_in (r : Nat) (path : Nat → Cell) (i : Nat) :
    containsAt r (lower r path i) (path i) := by
  cases i <;> simp only [lower,slide,containsAt] <;> omega

def retained (r : Nat) (path : Nat → Cell) (i j : Nat) :=
  ∀ k, i≤k → k≤j → containsAt r (lower r path k) (path i)

theorem retained_iff (le : i≤j) :
    retained r path i j ↔ ∀ k, i≤k → k≤j → gap (path k) (path i) ≤ r := by
  constructor
  · intro keep k lo hi
    have a := keep k lo hi
    have b := head_in r path k
    unfold containsAt at a b
    unfold gap
    omega
  · intro near k lo hi
    induction k with
    | zero =>
      have e : i=0 := by omega
      subst i
      exact head_in _ _ _
    | succ k ih =>
      by_cases e : i=k+1
      · subst i; exact head_in _ _ _
      rw [lower,slide_iff (ih (by omega) (by omega))]
      exact near _ lo hi

/-- A read after eviction cannot be the next read of a nonzero write on
a quiet path. No future re-entry can repair a broken retention interval. -/
theorem quiet_retains {w : Word} {s : State} {N : Nat} (q : Quiet w s r N)
    (lo : N≤i) (lt : i<j) (eq : pos w s i=pos w s j) (nz : old w s j≠0)
    (skip : ∀ t, i<t → t<j → pos w s t≠pos w s j) :
    retained r (pos w s) i j := by
  rw [retained_iff (Nat.le_of_lt lt)]
  intro k a c
  by_cases h : k=i
  · simp [h,gap]
  rw [eq]
  exact q k j (by omega) c nz (fun t b d => skip t (by omega) d)

end TurmiteLean.Highways.Radius
