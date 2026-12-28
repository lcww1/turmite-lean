import Velocity.Counting

/-! Sum over disjoint intervals of depths. All record speed estimates
here are integer inequalities. No asymptotic assumption enters them. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory

def boundary (w : Word) (K : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => boundary w K n + width w K (boundary w K n)

theorem boundary_pos (w : Word) (K n : ℕ) : 0 < boundary w K n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [boundary]; omega

variable {w : Word} {s : State} {e : Side} {B : ℤ}
  {T N K k : ℕ} {a : ℕ → ℕ}

theorem multi_scale (valid : Valid w s) (clean : Clear s e B)
    (r : Records (height w s e) B T N a) (no : ¬ Tail w s e)
    (hk : 0 < K) (n : ℕ) :
    3*(n*N) + 4*(depths (height w s e) T (boundary w K n)).card ≤
    4*(n*boundary w K n) + 4*(n*(T/K)) + 4*(depths (height w s e) T 1).card := by
  induction n with
  | zero => simp [boundary]
  | succ n ih =>
    have step := one_scale valid clean r no hk (boundary_pos w K n)
    let b := boundary w K n
    have mono := Nat.mul_le_mul_left n (Nat.le_add_right b (width w K b))
    unfold b at mono
    rw [boundary,Nat.succ_mul n N,Nat.succ_mul n (T/K),Nat.succ_mul n]
    omega

/-- Beyond this many new levels, no translating tail in direction e
implies at least (k+1)/2 steps per level. -/
def limit (w : Word) (k : ℕ) := 4*boundary w (2*k) k

theorem record_time (valid : Valid w s) (clean : Clear s e B)
    (init : height w s e 0 < B) (reach : B + N ≤ height w s e T)
    (no : ¬ Tail w s e) (hk : 0 < k) (large : limit w k ≤ N) :
    (k+1)*N ≤ 2*T := by
  obtain ⟨a,r⟩ := make_records init (fun t => (unit w s e t).2) reach
  have sum := multi_scale valid clean r no (K:=2*k) (by omega) k
  have steps := depth_budget (x:=height w s e) (fun t => (unit w s e t).2) T 1
  have small := Nat.mul_le_mul_left k large
  unfold limit at small
  rw [Nat.mul_left_comm k 4] at small
  have time := Nat.mul_div_le T (2*k)
  rw [Nat.mul_assoc] at time
  rw [Nat.succ_mul]
  omega

/-- One blank half-space suffices in this direction. A fast first
approach forces a tail with *positive* displacement in this sign. -/
theorem fast_record (valid : Valid w s) (clean : Clear s e B)
    (init : height w s e 0 < B) (reach : B + N ≤ height w s e T)
    (hk : 0 < k) (large : limit w k ≤ N) (fast : 2*T < (k+1)*N) :
    Tail w s e := by
  by_contra no
  exact (Nat.not_le_of_lt fast) (record_time valid clean init reach no hk large)

theorem slow_axis (valid : Valid w s) (clean : Clear s e B)
    (init : height w s e 0 < B) (no : ¬ Tail w s e) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ T, height w s e T - height w s e 0 ≤ (C + T/k : ℕ) := by
  refine ⟨(B-height w s e 0).toNat + limit w (2*k),fun T => ?_⟩
  by_cases far : B + limit w (2*k) ≤ height w s e T
  · let N := (height w s e T - B).toNat
    have reach : B + N ≤ height w s e T := by unfold N;omega
    have large : limit w (2*k) ≤ N := by unfold N;omega
    have le := record_time valid clean init reach no (by omega) large
    rw [Nat.succ_mul,Nat.mul_assoc] at le
    have small : N ≤ T/k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm];omega)
    unfold N at small
    omega
  · generalize T / k = q
    omega

end TurmiteLean.Highways.Velocity
