import Std

/- A stage predicate may mention the entire physical board and head at time t.
   The index n counts completed stages. No clock formula or late-time sample
   is an input to the transition test. -/
namespace Expansion

structure Law where
  start : Nat
  linear : Nat
  curve : Nat
  offset : Int
  drift : Int
  forward : 0 < linear
  growing : 0 < curve
  moves : drift ≠ 0

namespace Law
variable (r : Law)

def time (n : Nat) := r.start + n * (r.linear + r.curve * n)
def cost (n : Nat) := r.linear + r.curve + 2 * r.curve * n
def point (n : Nat) := r.offset + r.drift * (n : Int)

@[simp] theorem zero : r.time 0 = r.start := by simp [time]
theorem next (n : Nat) : r.time (n+1) = r.time n + r.cost n := by
  unfold time cost
  grind

theorem strict (n : Nat) : r.time n < r.time (n+1) := by
  rw [next]
  have := r.forward
  unfold cost
  omega

theorem mono {i j : Nat} (h : i ≤ j) : r.time i ≤ r.time j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (r.strict _))

/-- Stages cover every time from the chosen cut. The right endpoint belongs
to the next stage, including its first head position. -/
theorem locate {t : Nat} (ht : r.start ≤ t) :
    ∃ n, r.time n ≤ t ∧ t < r.time (n+1) := by
  induction ht with
  | refl => exact ⟨0,by simp,by simpa using r.strict 0⟩
  | @step t _ ih =>
    obtain ⟨i,h,k⟩ := ih
    by_cases e : t+1 < r.time (i+1)
    · exact ⟨i,by omega,e⟩
    · exact ⟨i+1,by omega,by have := r.strict (i+1); omega⟩

end Law

/-- Ready n t is the invariant at time t. Supply a local witness for each
stage, with its physical duration and its observable coordinate. -/
structure Certificate (r : Law) (X : Nat → Int) (Ready : Nat → Nat → Prop) : Prop where
  entry : Ready 0 r.start
  advance : ∀ n t, Ready n t → Ready (n+1) (t+r.cost n)
  observe : ∀ n t, Ready n t → X t = r.point n

def Tail (X : Nat → Int) : Prop :=
  ∃ A P : Nat, 0 < P ∧ ∃ u : Int, ∀ t, A ≤ t → X (t+P) = X t + u

namespace Certificate
variable {r : Law} {X : Nat → Int} {Ready : Nat → Nat → Prop}
variable (h : Certificate r X Ready)
include h

theorem stages (n : Nat) : Ready n (r.time n) := by
  induction n with
  | zero => rw [r.zero]; exact h.entry
  | succ n ih => rw [r.next]; exact h.advance n _ ih

theorem sample (n : Nat) : X (r.time n) = r.point n :=
  h.observe n _ (h.stages n)

/-- A second difference over two gaps, both divisible by the suggested
period. Even zero drift on the observed axis is impossible. -/
theorem exclude : ¬Tail X := by
  rintro ⟨A,P,hP,u,tail⟩
  have stride (t : Nat) (ht : A ≤ t) (j : Nat) : X (t+P*j) = X t + j*u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, tail _ (by omega), ih, Int.natCast_succ, Int.add_mul]
      omega
  have pat (j : Nat) (hj : A ≤ j) :
      r.offset+r.drift*(P:Int)*j =
        X (r.start+P*A) + (((j:Int)*(r.linear+r.curve*P*j)-A)*u) := by
    have hp : A ≤ P*A := Nat.le_mul_of_pos_left A hP
    let m := j*(r.linear+r.curve*P*j)
    have f := r.forward
    have hm : A ≤ m := Nat.le_trans hj (Nat.le_mul_of_pos_right j (by omega))
    have eq := stride (r.start+P*A) (by omega) (m-A)
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hm] at eq
    have c : r.start + P*m = r.time (P*j) := by unfold m Law.time; grind
    rw [c, h.sample, Int.natCast_sub hm] at eq
    unfold Law.point m at eq
    simp only [Int.natCast_mul, Int.natCast_add] at eq
    grind
  have g := pat A (by omega)
  have i := pat (A+1) (by omega)
  have k := pat (A+2) (by omega)
  simp only [Int.natCast_add, Int.natCast_one] at i k
  have e : 2*(r.curve:Int)*P*u = 0 := by grind
  have hb := r.growing
  have hu : u = 0 := (Int.mul_eq_zero.mp e).resolve_left
    (Int.mul_ne_zero (by omega) (by omega))
  rw [hu, Int.mul_zero] at g i
  have : r.drift*(P:Int) = 0 := by grind
  exact Int.mul_ne_zero r.moves (by omega) this

end Certificate
end Expansion
