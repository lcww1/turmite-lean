import Fast
/-! Verify band checkpoints with finite lists of nominated high visits.
Deduct every completed crossing pair at the disqualifying height. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
open Ant Window Finset
open scoped Classical
def totalAt (d : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => totalAt d n + inc (run n) d

theorem totalAt_eq (d t : ℕ) : crossesRing d t = totalAt d t := by
  induction t with
  | zero =>
    rw [← totalSlots]
    simp [slots,totalAt]
  | succ t ih =>
    rw [cross_tick,ih,totalAt]
    unfold ringAt point switch
    rw [literal]
    rfl

theorem payStart {d u a : ℕ} (times : List ℕ)
    (m : u + totalAt (d+3) a / 2 ≤ chosen d a times) :
    u ≤ (trips 3 d a).card := by
  rw [← chosen_eq, ← totalAt_eq] at m
  have := bank d a times
  omega

theorem paySpan {u a b d t p q : ℕ} (lo : a ≤ t) (hi : t ≤ b)
    (l : u ≤ (trips 3 d a).card) (h : q * owners (d+p) b ≤ u) :
    PaidBand p q 3 d t (fun _ => 0) := by
  rw [← owners_eq] at h
  exact portion (p:=p) (q:=q) (d:=d) (bonus:=fun _ => 0) lo hi l h

theorem payLast {u a d t p q : ℕ} (lo : a ≤ t)
    (l : u ≤ (trips 3 d a).card) (h : Limit p q d ≤ u) :
    PaidBand p q 3 d t (fun _ => 0) :=
  forever (p:=p) (q:=q) (d:=d) (bonus:=fun _ => 0) lo (h.trans l)

end TurmiteLean.Highways.PhaseOne.Returns.Home.Fast
