import Std

/- The directed clockwise face of a fresh LRRRL ant. An external
   excursion can re-enter at any corner. One step below counts one
   visit to the four corners, irrespective of time spent outside.
   The finite invariant is checked by native_decide. -/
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

def expand (L : List State) : List State :=
  ((L.flatMap moves).filter (fun s => decide (s.skips < 6))).eraseDups

theorem expand_mem {s t : State} {L : List State} (a : s ∈ L)
    (b : t ∈ moves s) (h : t.skips < 6) : t ∈ expand L := by
  apply List.mem_eraseDups.mpr
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,a,b⟩, decide_eq_true h⟩

def layer : Nat → List State
  | 0 => [fresh]
  | n+1 => expand (layer n)

theorem finite_reach {n s} (r : Reach n s) (h : s.skips < 6) : s ∈ layer n := by
  induction r with
  | init => exact List.mem_singleton.mpr rfl
  | step _ m ih => exact expand_mem (ih (Nat.lt_of_le_of_lt (nondecreasing m) h)) m h

def inv : List State :=
  layer 19 ++ layer 20 ++ layer 21 ++ layer 22 ++ layer 23

theorem closed : (expand inv).all (fun s => inv.contains s) = true := by native_decide
theorem safe : inv.all (fun s => !(finished s)) = true := by native_decide

theorem long_reach {n s} (r : Reach n s) (h : s.skips < 6) (hn : n ≥ 19) :
    s ∈ inv := by
  induction r with
  | init => omega
  | @step n x y r m ih =>
    have hx := Nat.lt_of_le_of_lt (nondecreasing m) h
    by_cases g : n ≥ 19
    · have hy := expand_mem (ih hx g) m h
      exact List.contains_iff_mem.mp (List.all_eq_true.mp closed y hy)
    · have he : n+1=19 := by omega
      have z := finite_reach (Reach.step r m) h
      rw [he] at z
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ z)))

theorem six_skips {n : Nat} {s : State} (r : Reach n s)
    (hn : n ≥ 19) (done : finished s = true) : 6 ≤ s.skips := by
  apply Nat.le_of_not_gt
  intro h
  have no := List.all_eq_true.mp safe s (long_reach r h hn)
  simp [done] at no

#print axioms six_skips
end SixSkips
