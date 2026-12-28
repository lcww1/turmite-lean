import Plane
import TurmiteLean.Highways.WordWalker

/-! A run parameter counts the extra turns before the mandatory three.
The final padding is read before wrapping to index zero. -/
namespace TurmiteLean.Highways.Delayed

def follows (a b : Nat) : Prop := b = (a+1)%5 ∨ (a = 0 ∧ b = 0)

def atOrZero (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def chain : List Nat → Prop
  | [] => True
  | x::xs => x < 5 ∧ follows x (atOrZero xs 0) ∧ chain xs

theorem chain_at {xs : List Nat} (h : chain xs) (i : Nat) (hi : i < xs.length) :
    atOrZero xs i < 5 ∧ follows (atOrZero xs i) (atOrZero xs (i+1)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [chain] at h
    cases i with
    | zero => exact ⟨h.1, h.2.1⟩
    | succ i =>
      simpa [atOrZero] using ih h.2.2 i (Nat.lt_of_succ_lt_succ hi)

def zeroHead (xs : List Nat) := atOrZero xs 0 = 0 ∧ chain xs

theorem pad (n : Nat) {xs : List Nat} (h : zeroHead xs) :
    zeroHead (List.replicate n 0 ++ xs) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ⟨rfl, by rw [chain]; exact ⟨by decide, .inr ⟨rfl, ih.1⟩, ih.2⟩⟩

def labels : List Nat → Nat → List Nat
  | [], t => List.replicate t 0
  | k::ks, t => List.replicate k 0 ++ [0,1,2,3,4] ++ labels ks t

theorem labels_ok (ks : List Nat) (t : Nat) : zeroHead (labels ks t) := by
  induction ks with
  | nil => simpa [labels] using pad t (xs := []) ⟨rfl, trivial⟩
  | cons k ks ih =>
    rw [labels, List.append_assoc]
    apply pad
    refine ⟨rfl, ?_⟩
    simp only [List.cons_append, List.nil_append, chain]
    exact ⟨by decide, .inl rfl, by decide, .inl rfl, by decide, .inl rfl,
      by decide, .inl rfl, by decide, .inl ih.1, ih.2⟩

structure Code where
  data : List Nat
  ok : zeroHead data
  zero : 0 ∈ data
  three : 3 ∈ data

def code (k : Nat) (ks : List Nat) (t : Nat) : Code :=
  ⟨labels (k::ks) t, labels_ok _ _, by simp [labels], by simp [labels]⟩

namespace Code
variable (x : Code)

theorem positive : 0 < x.data.length := List.length_pos_of_mem x.zero

def tag (n : Nat) := atOrZero x.data (n % x.data.length)

theorem cycle (n : Nat) : x.tag n < 5 ∧ follows (x.tag n) (x.tag (n+1)) := by
  have hi := Nat.mod_lt n x.positive
  have h := chain_at x.ok.2 _ hi
  unfold tag
  rw [← Nat.mod_add_mod]
  by_cases cut : n % x.data.length + 1 = x.data.length
  · rw [cut] at h
    rw [cut, Nat.mod_self, x.ok.1]
    simpa [atOrZero] using h
  · rw [Nat.mod_eq_of_lt (show n % x.data.length + 1 < x.data.length by omega)]
    exact h

@[instance_reducible] def clock : Ant.Clock where
  label := x.tag
  start := by simpa [tag] using x.ok.1
  bound n := (x.cycle n).1
  next n := (x.cycle n).2

end Code

/-- true is the Atlas L-first spelling, false is its exact reflection. -/
def primary (b : Bool) : Rotor := if b then .left else .right
def letter (b : Bool) (i : Nat) := if i < 3 then primary b else primary (!b)

def Code.word (x : Code) (b : Bool) : Word :=
  ⟨x.data.map (letter b), by simpa using List.ne_nil_of_length_pos x.positive⟩

def spelling (b : Bool) : List Nat → Nat → List Rotor
  | [], t => List.replicate t (primary b)
  | k::ks, t => List.replicate (k+3) (primary b) ++ [primary (!b),primary (!b)] ++ spelling b ks t

theorem copies (k t : Nat) (r : Rotor) :
    List.replicate (k+t) r = List.replicate k r ++ List.replicate t r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

theorem map_labels (b : Bool) (ks : List Nat) (t : Nat) :
    (labels ks t).map (letter b) = spelling b ks t := by
  induction ks with
  | nil => simp [labels, spelling, letter]
  | cons k ks ih =>
    rw [labels, spelling, List.map_append, ih, List.map_append, List.map_replicate,
        copies]
    simp [List.append_assoc, letter, List.replicate_succ]

theorem literal (b : Bool) (k : Nat) (ks : List Nat) (t : Nat) :
    ((code k ks t).word b).turns = spelling b (k::ks) t := map_labels b _ _

theorem firstThree (b : Bool) (k : Nat) (ks : List Nat) (t : Nat) :
    (spelling b (k::ks) t).take 3 = [primary b, primary b, primary b] := by
  rw [spelling, Nat.add_comm k, copies]
  simp [List.replicate_succ]

theorem shifted_excluded (b : Bool) (k : Nat) (ks : List Nat) (t : Nat) :
    spelling b (k::ks) t ≠ [.left,.left,.right,.right,.left] := by
  intro eq
  have h := firstThree b k ks t
  rw [eq] at h
  cases b <;> simp [primary] at h

end TurmiteLean.Highways.Delayed
