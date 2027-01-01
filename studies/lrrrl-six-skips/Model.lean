import Std

/- The directed clockwise face of a fresh LRRRL ant. An external
   excursion can re-enter at any corner. One step below counts one
   visit to the four corners, irrespective of time spent outside.
   A skip is a right turn with external arrival and departure. -/
namespace SixSkips

inductive Corner where
  | a | b | c | d
  deriving DecidableEq, Repr
open Corner

def clockwise : Corner → Corner
  | a => b
  | b => c
  | c => d
  | d => a

structure State where
  A : Nat
  B : Nat
  C : Nat
  D : Nat
  due : Option Corner
  skips : Nat
  deriving DecidableEq, Repr

def fresh : State := ⟨0,0,0,0,none,0⟩

def phase (s : State) : Corner → Nat
  | a => s.A
  | b => s.B
  | c => s.C
  | d => s.D

def advance (s : State) (x : Corner) : State :=
  let r := phase s x
  let left := (r == 0 || r == 4)
  let external := s.due.isNone
  let internalNext := (left == external)
  let y := {s with
    due := if internalNext then some (clockwise x) else none
    skips := s.skips + (if external && !left then 1 else 0) }
  let v := (r + 1) % 5
  match x with
  | a => {y with A := v}
  | b => {y with B := v}
  | c => {y with C := v}
  | d => {y with D := v}

def moves (s : State) : List State :=
  match s.due with
  | none => [advance s a, advance s b, advance s c, advance s d]
  | some x => [advance s x]

inductive Reach : Nat → State → Prop where
  | init : Reach 0 fresh
  | step {n s t} : Reach n s → t ∈ moves s → Reach (n+1) t

def finished (s : State) : Bool :=
  s.due.isNone && s.A == 1 && s.B == 1 && s.C == 1 && s.D == 1

theorem nondecreasing {s t : State} (h : t ∈ moves s) : s.skips ≤ t.skips := by
  have aux (x : Corner) : s.skips ≤ (advance s x).skips := by
    cases x <;> simp [advance]
  unfold moves at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> apply aux
  · simp only [List.mem_singleton] at h
    rw [h]
    apply aux

/-- Saturating the visit count at 19 preserves the threshold test. -/
structure Entry where
  age : Nat
  state : State
  deriving DecidableEq

def entry (n : Nat) (s : State) : Entry := ⟨min n 19, s⟩

inductive Tree where
  | nil
  | fork (code : Nat) (left right : Tree)

/-- The age is the low base-20 digit, followed by four base-5
    phases, the arrival obligation (4 for none) and the skip count. -/
def unpack (i : Nat) : Entry :=
  let due := match i / 12500 % 5 with
    | 0 => some a | 1 => some b | 2 => some c | 3 => some d | _ => none
  ⟨i % 20, ⟨i / 20 % 5, i / 100 % 5, i / 500 % 5, i / 2500 % 5, due, i / 62500⟩⟩

def key (e : Entry) : Nat :=
  let s := e.state
  let due := match s.due with
    | some a => 0 | some b => 1 | some c => 2 | some d => 3 | none => 4
  e.age + 20*s.A + 100*s.B + 500*s.C + 2500*s.D + 12500*due + 62500*s.skips

/-- A successful lookup checks the whole entry. No assumption about
    sorting, the encoding or the generator enters the theorem. -/
def Tree.has (e : Entry) : Tree → Bool
  | .nil => false
  | .fork i l r =>
    if key e < i then l.has e else if i < key e then r.has e else decide (unpack i = e)

def Tree.all (test : Entry → Bool) : Tree → Bool
  | .nil => true
  | .fork i l r => test (unpack i) && l.all test && r.all test

theorem Tree.lookup {e : Entry} {test : Entry → Bool} {t : Tree}
    (ok : t.all test = true) (mem : t.has e = true) : test e = true := by
  induction t with
  | nil => simp [Tree.has] at mem
  | fork i l r il ir =>
    simp only [Tree.all, Bool.and_eq_true] at ok
    rw [Tree.has] at mem
    split at mem
    · exact il ok.1.2 mem
    · split at mem
      · exact ir ok.2 mem
      · rw [← of_decide_eq_true mem]
        exact ok.1.1

def valid (cert : Tree) (e : Entry) : Bool :=
  (!(e.age == 19 && finished e.state)) &&
  (moves e.state).all fun t => decide (6 ≤ t.skips) || cert.has (entry (e.age+1) t)

theorem six_of_valid (cert : Tree)
    (initial : cert.has (entry 0 fresh) = true) (ok : cert.all (valid cert) = true)
    {n : Nat} {s : State} (r : Reach n s) (hn : 19 ≤ n) (done : finished s = true) :
    6 ≤ s.skips := by
  have inside {m : Nat} {x : State} (reach : Reach m x) (low : x.skips < 6) :
      cert.has (entry m x) = true := by
    induction reach with
    | init => exact initial
    | @step m x y _ h ih =>
      have good := Tree.lookup ok (ih (Nat.lt_of_le_of_lt (nondecreasing h) low))
      simp only [valid, Bool.and_eq_true] at good
      have v := List.all_eq_true.mp good.2 y h
      have a : entry ((entry m x).age + 1) y = entry (m+1) y := by
        simp only [entry]
        congr 1
        omega
      rw [a] at v
      simpa [Nat.not_le.mpr low] using v
  apply Nat.le_of_not_gt
  intro h
  have bad := Tree.lookup ok (inside r h)
  simp [valid, entry, show min n 19 = 19 by omega, done] at bad

end SixSkips
