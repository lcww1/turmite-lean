import Single
namespace Corners

-- The most recent multiple of five is the head of a recorded word.
def top (u : List Nat) := u.headD 0

theorem pushTop (z : Nat) (u : List Nat) :
    top (push z u) = lastBit z (top u) := by
  unfold push lastBit
  split <;> rfl

theorem bits (c : Count) (s : Run) :
    (next c.tag s)%2 = lastBit s.a (c.tag%2) ∧
    (next c.tag s)/2%2 = lastBit s.b (c.tag/2%2) := by
  have small (z x : Nat) (h : x < 2) : lastBit z x < 2 := by
    unfold lastBit bit
    split; exact h; split <;> omega
  have a := small s.a (c.tag%2) (by omega)
  have b := small s.b (c.tag/2%2) (by omega)
  have aux (k x y : Nat) (hx : x < 2) (hy : y < 2) :
      (4*k+x+2*y)%2=x ∧ (4*k+x+2*y)/2%2=y := by omega
  simp only [next]
  exact aux _ _ _ a b

theorem words {p c} (h : Path p c) :
    c.h = c.u.sum + c.v.sum ∧ c.tag%2 = top c.u ∧ c.tag/2%2 = top c.v := by
  induction h with
  | nil => decide
  | @snoc p c i _ _ ih =>
    have a := bits c (run p i)
    rw [ih.2.1,ih.2.2] at a
    simp only [add,pushSum,pushTop,Run.hits]
    exact ⟨by omega,a⟩

theorem tailSum (u : List Nat) : u.sum = u.tail.sum + top u := by
  cases u <;> simp [top,Nat.add_comm]

theorem earlyWord {p c} (h : Path p c) :
    c.early = c.u.tail.sum + c.v.tail.sum := by
  obtain ⟨a,b,d⟩ := words h
  unfold Count.early recent
  rw [a,b,d,tailSum c.u,tailSum c.v]
  omega

-- Conservation of left turns, checked on each reachable run.
def residueCost (p : Nat) :=
  bit (phase p 0 ≠ 0) + bit (phase p 1 ≠ 0) +
  bit (phase p 2 ≠ 0) + bit (phase p 3 ≠ 0)
def wraps (c : Count) := c.u.length + c.w1 + c.v.length + c.w3
def changeW (s : Run) := bit (s.a≠0) + s.w1 + bit (s.b≠0) + s.w3

def balanced (p i : Nat) : Bool :=
  let s := run p i
  s.e1 ≤ s.g && s.e3 ≤ s.g &&
    2*s.g + residueCost p == 2*changeW s + residueCost s.p

-- Use just the zero-hit or nonzero-hit tags that occur at a phase.
def balancedAt (p : Nat) : Bool :=
  !(List.range 16).any (fun t => row p t != 0) || entries.all (balanced p)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem allBalanced : (List.range 625).all balancedAt = true := by decide +kernel

theorem balance {p c i} (h : Path p c) (hi : i ∈ entries) :
    balanced p i = true := by
  have a := safe h
  simp only [Safe] at a
  have hit : (List.range 16).any (fun t => row p t != 0) = true :=
    List.any_eq_true.mpr ⟨c.tag,List.mem_range.mpr a.2.1,by simpa using a.2.2.1⟩
  have b := List.all_eq_true.mp allBalanced p (List.mem_range.mpr a.1)
  simp only [balancedAt,hit,Bool.not_true,Bool.false_or] at b
  exact List.all_eq_true.mp b i hi

theorem conserved {p c} (h : Path p c) :
    2*c.g = 2*wraps c + residueCost p := by
  induction h with
  | nil => decide
  | snoc prev hi ih =>
    have a := balance prev hi
    simp only [balanced,Bool.and_eq_true,beq_iff_eq,changeW] at a
    simp only [wraps,add,pushLen] at ih ⊢
    omega

theorem groups {c} (h : Path finish c) : c.g = wraps c + 2 := by
  have a := conserved h
  rw [show residueCost finish = 4 by decide] at a
  omega

def first (k : Nat) (u : List Nat) := (u.reverse.take k).sum

theorem whole {k : Nat} {u : List Nat} (h : u.length = k) : first k u = u.sum := by
  subst k
  simp [first,List.take_of_length_le]

theorem before {k : Nat} {u : List Nat} (h : u.length = k+1) : first k u = u.tail.sum := by
  cases u with
  | nil => simp at h
  | cons x u =>
    simp only [List.length_cons,Nat.succ.injEq] at h
    subst k
    unfold first
    rw [List.reverse_cons, ← List.length_reverse (as:=u), List.take_left]
    simp

#print axioms earlyWord
#print axioms groups
end Corners
