import Stripes

open Finset AtlasBridge.Boundary
namespace WordAnt.Stripes
open Discount Classical RoomBound
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- In a half-plane strictly past the entry line every normal arrival
is paired with the following tangential arrival. A prefix can leave
one unfinished pair exactly when the current site is its second member. -/
theorem readsEven (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (T j : ℕ)
    (out : roomAt RRRLL s T ∉ beyond f pos (roomAt RRRLL s 0) j) :
    volumeAt f pos s T (j+1) % 2 = 0 := by
  let h := roomAt RRRLL s 0
  let x (t : ℕ) := (run RRRLL s t).site
  let pending (z : Site) := (j : ℤ)+1 < level f pos h z ∧ ¬ normal f h z
  have init : ¬ pending (x 0) := by
    intro bad
    have c : Corner (x 0) h := corner_room _ _
    have g := bad.1
    rcases axis with rfl|rfl <;> cases pos <;> simp [level,Corner] at g c <;> omega
  have stop : ¬ pending (x T) := by
    intro bad
    have c : Corner (x T) (roomAt RRRLL s T) := corner_room _ _
    have g := bad.1
    have hd : ¬ (j : ℤ) < height f pos h (roomAt RRRLL s T) := fun k => out ⟨k,col_roomAt _ _ _⟩
    rcases axis with rfl|rfl <;> cases pos <;> simp [level,Corner,height] at g c hd <;> omega
  suffices ∀ t, volumeAt f pos s t (j+1) % 2 = if pending (x t) then 1 else 0 by
    simpa only [ite_eq_right stop] using this T
  intro t
  induction t with
  | zero => simp [volumeAt,both,init]
  | succ t ih =>
    have stepEq (k : ℤ) : (level f pos h (x t) = k ∧ normal f h (x t)) ↔
        (level f pos h (x (t+1)) = k ∧ ¬ normal f h (x (t+1))) :=
      paired f axis pos h (x t) (run RRRLL s t).dir (letterAt RRRLL s t) (col_roomAt _ _ _) k
    have next : pending (x (t+1)) ↔ (j : ℤ)+1 < level f pos h (x t) ∧ normal f h (x t) := by
      constructor
      · rintro ⟨w,n⟩
        obtain ⟨e,a⟩ := (stepEq _).mpr ⟨rfl,n⟩
        exact ⟨e.symm ▸ w,a⟩
      · rintro ⟨w,n⟩
        obtain ⟨e,a⟩ := (stepEq _).mp ⟨rfl,n⟩
        exact ⟨e.symm ▸ w,a⟩
    rw [(addBand f axis pos s t (j+1)).1]
    simp only [Nat.cast_add,Nat.cast_one,next]
    unfold pending at ih
    unfold x h at *
    by_cases g : normal f (roomAt RRRLL s 0) (run RRRLL s t).site <;>
      simp only [g,not_true_eq_false,not_false_eq_true,and_true,and_false,ite_false] at ih ⊢ <;>
        split_ifs at ih ⊢ <;> omega

/-- A left turn counted by the cut changes the height clipped at the cut
by exactly one. All other steps preserve it. -/
theorem turnsEven (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (T j : ℕ)
    (out : roomAt RRRLL s T ∉ beyond f pos (roomAt RRRLL s 0) j) :
    countAt f pos s T j % 2 = 0 := by
  let h := roomAt RRRLL s 0
  have aux (t : ℕ) : (countAt f pos s t j : ℤ) % 2 =
      (max 0 (height f pos h (roomAt RRRLL s t) - (j : ℤ))) % 2 := by
    induction t with
    | zero =>
      have z : height f pos h (roomAt RRRLL s 0) = 0 := by simp [height,h]
      rw [z]
      simp [countAt,switches]
    | succ t ih =>
      rw [(addBand f axis pos s t j).2]
      by_cases a : letterAt RRRLL s t = .L
      · have c : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
        have stepH : height f pos h (roomAt RRRLL s (t+1)) = height f pos h (roomAt RRRLL s t) + 1 ∨
            height f pos h (roomAt RRRLL s (t+1)) = height f pos h (roomAt RRRLL s t) - 1 := by
          rw [roomAt_succ,ite_eq_left a]
          rcases axis with rfl|rfl <;> cases pos <;> simp [height,Corner,opp] at c ⊢ <;> omega
        have le := (band f axis pos h _ _ c j).2
        rw [← show roomAt RRRLL s (t+1) = opp (run RRRLL s t).site (roomAt RRRLL s t) by
          rw [roomAt_succ,ite_eq_left a]] at le
        unfold h at ih stepH le ⊢
        simp only [a,and_true,le]
        split_ifs <;> omega
      · simpa only [roomAt_succ,ite_eq_right a,a,and_false,ite_false,add_zero] using ih
  have hd : ¬ (j : ℤ) < height f pos h (roomAt RRRLL s T) := fun k => out ⟨k,col_roomAt _ _ _⟩
  have := aux T
  omega

theorem roundDown (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (T j e : ℕ) (out : roomAt RRRLL s T ∉ beyond f pos (roomAt RRRLL s 0) j)
    (bound : 13 * volumeAt f pos s T (j+1) + 36 * e ≤ 31 * countAt f pos s T j + 1) :
    13 * volumeAt f pos s T (j+1) + 36 * e ≤ 31 * countAt f pos s T j := by
  have v := readsEven f axis pos s T j out
  have c := turnsEven f axis pos s T j out
  omega
end WordAnt.Stripes
