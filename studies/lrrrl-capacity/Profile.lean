import Words
import Incidence
namespace Corners

-- Rotate before applying the theorem. The charged corners are 0 or 0 and 2.
structure Profile where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  both : Bool
  k : Nat
  deriving Repr, DecidableEq

def Fits (f : Profile) (c : Count) : Prop :=
  5*c.u.length+1 = f.n0 ∧ 5*c.w1+1 = f.n1 ∧
  5*c.v.length+1 = f.n2 ∧ 5*c.w3+1 = f.n3 ∧
  c.x+f.e0 = c.g ∧ c.m1+f.e1 = c.g ∧ c.y+f.e2 = c.g ∧ c.m3+f.e3 = c.g
instance (f : Profile) (c : Count) : Decidable (Fits f c) := by unfold Fits; infer_instance

def Legal (f : Profile) (c : Count) := Path finish c ∧ Fits f c
def earned (f : Profile) (c : Count) :=
  first f.k c.u + if f.both then first f.k c.v else 0
def Profile.g (f : Profile) := f.n0/5 + f.n1/5 + f.n2/5 + f.n3/5 + 2

-- The two tests can be used when the unmarked part of the word is longer too.
def Profile.early (f : Profile) : Bool :=
  f.k < f.n0/5 && (!f.both || f.k < f.n2/5)

def Profile.fee (f : Profile) :=
  2*(f.g-f.e0)+2*(f.g-f.e1)+(f.g-f.e2)+(f.g-f.e3)+f.n1/5

def limit (f : Profile) :=
  let v := cap f.early (f.g-f.e0) (f.g-f.e2)
  if !f.both && f.fee < 21+f.n0/5 then min 1 v else v

theorem take_le (k : Nat) (u : List Nat) : (u.take k).sum ≤ u.sum := by
  have a := List.sum_append (l₁:=u.take k) (l₂:=u.drop k)
  rw [List.take_append_drop] at a
  omega

theorem first_le (k : Nat) (u : List Nat) : first k u ≤ u.sum := by
  simpa [first] using take_le k u.reverse

theorem early_le {k : Nat} {u : List Nat} (p : k < u.length) :
    first k u ≤ u.tail.sum := by
  have a := before (u:=u) (k:=u.length-1) (by omega)
  rw [← a]
  have b := take_le k (u.reverse.take (u.length-1))
  rw [List.take_take,Nat.min_eq_left (by omega : k ≤ u.length-1)] at b
  exact b

theorem limit_ok {f : Profile} {c : Count} (ok : Legal f c) : earned f c ≤ limit f := by
  obtain ⟨p,a⟩ := ok
  unfold Fits at a
  have g := groups p
  unfold wraps at g
  have eq : f.g = c.g := by unfold Profile.g; omega
  have x : f.g-f.e0 = c.x := by omega
  have y : f.g-f.e2 = c.y := by omega
  have price : f.fee = fee c := by
    unfold Profile.fee fee
    omega
  have u : f.n0/5 = c.u.length := by omega
  have v : f.n2/5 = c.v.length := by omega
  have bound : earned f c ≤ score f.early c := by
    unfold score
    split
    next h =>
      unfold earned; rw [earlyWord p]
      simp only [Profile.early,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',u,v] at h
      apply Nat.add_le_add (early_le h.1)
      split
      next b => exact early_le (h.2.resolve_left (by simp [b]))
      next => omega
    next =>
      unfold earned; rw [(words p).1]
      apply Nat.add_le_add (first_le _ _)
      split
      · exact first_le _ _
      · omega
  have r := Nat.le_trans bound (ceiling p f.early)
  unfold limit
  rw [x,y]
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,price,u] at h
    have t : c.u.sum ≤ 1 := by
      by_cases e : 2 ≤ c.u.sum
      · have bad := single p e; omega
      · omega
    have q := first_le f.k c.u
    simp only [earned,h.1,Bool.false_eq_true,ite_false,Nat.add_zero] at r ⊢
    omega
  next => exact r

-- Replay an external-entry schedule as a witness, with all returns forced.
def replay : List Nat → Nat × Count
  | [] => (0,{})
  | i::is =>
    let (p,c) := replay is
    ((run p i).p,add c (run p i))

theorem replay_ok (is : List Nat) (h : ∀ i ∈ is, i ∈ entries) :
    Path (replay is).1 (replay is).2 := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    exact Path.snoc (i:=i) (ih fun j b => h j (by simp [b])) (h i (by simp))

def witness (f : Profile) (is : List Nat) (v : Nat) : Bool :=
  let (p,c) := replay is.reverse
  is.all (fun i => i ∈ entries) && p == finish && decide (Fits f c) && earned f c == v

def Exact (f : Profile) (v : Nat) :=
  (∀ c, Legal f c → earned f c ≤ v) ∧ ∃ c, Legal f c ∧ earned f c = v

theorem certify (f : Profile) (v : Nat) (is : List Nat)
    (eq : limit f = v) (a : witness f is v = true) : Exact f v := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at a
  have p := replay_ok is.reverse (by simpa using a.1.1.1)
  rw [a.1.1.2] at p
  exact ⟨fun _ b => eq ▸ limit_ok b, _, ⟨p,a.1.2⟩,a.2⟩

#print axioms limit_ok
#print axioms certify
end Corners
