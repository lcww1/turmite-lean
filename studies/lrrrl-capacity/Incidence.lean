import Std
/- Arbitrary finite weighted incidence systems, independent of the turn rule. -/
namespace Shared
variable {F M H : Type}

def total {A : Type} (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem mono {A : Type} (xs : List A) (f g : A → Nat) (p : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    exact Nat.add_le_add (p a (by simp)) (ih fun x hx => p x (by simp [hx]))

theorem addTotal (xs : List F) (a b : F → Nat) :
    total xs (fun x => a x + b x) = total xs a + total xs b := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    change a u + b u + total xs _ = a u + total xs a + (b u + total xs b)
    omega

theorem swap (xs : List F) (ys : List M) (a : F → M → Nat) :
    total ys (fun y => total xs (fun x => a x y)) =
    total xs (fun x => total ys (a x)) := by
  induction ys with
  | nil =>
    change 0 = total xs (fun _ => 0)
    induction xs with
    | nil => rfl
    | cons x xs ih => change 0 = 0 + total xs (fun _ => 0); rw [Nat.zero_add]; exact ih
  | cons m ys ih =>
    change total xs (fun x => a x m) + total ys _ =
      total xs (fun x => a x m + total ys (a x))
    rw [addTotal,ih]

theorem memberBound (xs : List F) (a : F → Nat) {u : F} (hu : u ∈ xs) :
    a u ≤ total xs a := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    change a u ≤ a x + total xs a
    rcases List.mem_cons.mp hu with h|h
    · subst x; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

-- One history per face. Bounds need only be upper certificates, not attained maxima.
theorem capacity (faces : List F) (marks : List M)
    (legal : F → H → Prop) (credit : F → H → M → Nat)
    (weight : M → Nat) (bound : F → Nat)
    (upper : ∀ f ∈ faces, ∀ h, legal f h → total marks (credit f h) ≤ bound f)
    (hist : F → H) (valid : ∀ f ∈ faces, legal f (hist f))
    (cover : ∀ m ∈ marks, weight m ≤ total faces (fun f => credit f (hist f) m)) :
    total marks weight ≤ total faces bound := by
  apply Nat.le_trans (mono marks _ _ cover)
  rw [swap faces marks (fun f => credit f (hist f))]
  exact mono _ _ _ fun f hf => upper f hf _ (valid f hf)

structure Mark (F H : Type) where
  left : F
  right : F
  a : H → Nat
  b : H → Nat
  weight : Nat

variable [DecidableEq F]
-- Charge both ports, even when left and right name the same face.
def charge (f : F) (h : H) (m : Mark F H) :=
  (if f=m.left then m.weight * m.a h else 0) +
  (if f=m.right then m.weight * m.b h else 0)

theorem weighted (faces : List F) (marks : List (Mark F H))
    (legal : F → H → Prop) (bound : F → Nat)
    (upper : ∀ f ∈ faces, ∀ h, legal f h → total marks (charge f h) ≤ bound f)
    (hist : F → H) (valid : ∀ f ∈ faces, legal f (hist f))
    (paired : ∀ m ∈ marks, m.left ∈ faces ∧ m.right ∈ faces ∧
        m.a (hist m.left) + m.b (hist m.right) = 1) :
    total marks Mark.weight ≤ total faces bound := by
  apply capacity faces marks legal charge _ bound upper hist valid
  intro m hm
  obtain ⟨l,r,p⟩ := paired m hm
  unfold charge
  rw [addTotal]
  have a := memberBound faces (fun f => if f=m.left then m.weight*m.a (hist f) else 0) l
  have b := memberBound faces (fun f => if f=m.right then m.weight*m.b (hist f) else 0) r
  simp only [ite_true] at a b
  have e : m.weight * m.a (hist m.left) + m.weight * m.b (hist m.right) = m.weight := by
    rw [← Nat.mul_add,p,Nat.mul_one]
  exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add a b)

#print axioms capacity
#print axioms weighted
end Shared
