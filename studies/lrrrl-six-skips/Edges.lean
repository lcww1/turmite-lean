import Six

/- Count the square edges directly, without counting runs in Lean.
   The hand proof gives a separate explanation in terms of passes. -/
namespace SixSkips
open Corner

/-- A pending arrival means that this visit's predecessor departed
    along a square edge. We charge the edge on that departure. -/
def pending (s : State) : Nat := if s.due.isSome then 1 else 0

inductive Counted : Nat → State → Nat → Prop where
  | init : Counted 0 fresh 0
  | step {n s e t} : Counted n s e → t ∈ moves s → Counted (n+1) t (e + pending t)

theorem Counted.reachable {n s e} (r : Counted n s e) : Reach n s := by
  induction r with
  | init => exact .init
  | step _ h ih => exact .step ih h

/-- Each L changes this corner's weight by −3 and each R by +2. -/
def weight : Nat → Nat
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | _ => 6

def total (s : State) : Nat := weight s.A + weight s.B + weight s.C + weight s.D

def good (s : State) := s.A < 5 ∧ s.B < 5 ∧ s.C < 5 ∧ s.D < 5

theorem balance {s t : State} (g : good s) (h : t ∈ moves s) :
    good t ∧ 8 + 5 * pending t + total t + 10 * s.skips =
      5 * pending s + total s + 10 * (pending t + t.skips) := by
  have aux (x : Corner) :
      good (advance s x) ∧
      8 + 5 * pending (advance s x) + total (advance s x) + 10 * s.skips =
      5 * pending s + total s + 10 * (pending (advance s x) + (advance s x).skips) := by
    have b : phase s x < 5 := by cases x <;> simp [phase, good] at * <;> omega
    have split : phase s x = 0 ∨ phase s x = 1 ∨ phase s x = 2 ∨
        phase s x = 3 ∨ phase s x = 4 := by omega
    unfold good at g
    rcases split with k|k|k|k|k <;> cases x <;> simp only [phase] at k <;>
      cases hd : s.due <;> simp [good, advance, phase, k, hd, pending, total, weight] <;> omega
  unfold moves at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> apply aux
  · simp only [List.mem_singleton] at h
    rw [h]
    apply aux

theorem account {n s e} (r : Counted n s e) :
    good s ∧ 8*n + 5*pending s + total s = 10*(e + s.skips) + 12 := by
  induction r with
  | init => unfold good; decide
  | step _ h ih =>
    obtain ⟨g,b⟩ := balance ih.1 h
    exact ⟨g, by omega⟩

theorem edge_bound {n s e K} (r : Counted n s e) (length : n = 5*K + 4)
    (large : 3 ≤ K) (done : finished s = true) : e ≤ 4*K - 4 := by
  have six := six_skips r.reachable (by omega) done
  have h := (account r).2
  simp [finished] at done
  simp [total, weight, pending, done] at h
  omega

theorem sixteen {s e} (r : Counted 64 s e) (done : finished s = true) : e ≤ 44 :=
  edge_bound (K := 12) r rfl (by decide) done

/-- Check that a proposed list of visits respects every forced arrival. -/
def follow (s : State) (e : Nat) : List Corner → Option (State × Nat)
  | [] => some (s,e)
  | x :: xs =>
    let t := advance s x
    if t ∈ moves s then follow t (e + pending t) xs else none

theorem follow_counted {n s e u v} (xs : List Corner) (r : Counted n s e)
    (res : follow s e xs = some (u,v)) : Counted (n + xs.length) u v := by
  induction xs generalizing n s e with
  | nil =>
    simp [follow] at res
    obtain ⟨rfl,rfl⟩ := res
    exact r
  | cons x xs ih =>
    simp only [follow] at res
    split at res
    next h =>
      rw [List.length_cons, Nat.add_comm xs.length, ← Nat.add_assoc]
      exact ih (.step r h) res
    next => contradiction

def circuits : List Corner :=
  [a,b,c,d,a, b,c,d,a,b, c,d,a,b,c, d,a,b,c,d]

def witness : List Corner :=
  [a,b, d,a,b,c, a,a,b,c] ++ circuits ++ circuits ++
  [b,d, b,c,d,a, b,c,d,a, c,d, c,d]

theorem sharp : ∃ s, Counted 64 s 44 ∧ finished s = true ∧ s.skips = 6 := by
  let s : State := ⟨1,1,1,1,none,6⟩
  have run : follow fresh 0 witness = some (s,44) := by decide +kernel
  exact ⟨s, follow_counted witness .init run, rfl, rfl⟩

#print axioms edge_bound
#print axioms sixteen
#print axioms sharp
end SixSkips
