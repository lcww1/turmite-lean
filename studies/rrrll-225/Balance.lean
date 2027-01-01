import ClockCut
open Finset AtlasBridge.Boundary
namespace WordAnt.Discount
open RoomBound
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem homeOut (f : Site → ℤ) (pos : Bool) (h : Site) (j : ℕ) : h ∉ beyond f pos h j := by
  intro m
  have k := m.1
  simp [height] at k
  omega

theorem balance (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (T j : ℕ) :
    let Q := beyond f pos (roomAt RRRLL s 0) j
    countAt f pos s T j + (if roomAt RRRLL s T ∈ Q then 1 else 0) =
      countAt f pos s T (j+1) + 2 * entries RRRLL s T Q := by
  let h := roomAt RRRLL s 0
  let Q := beyond f pos h j
  let U := beyond f pos h (j+1)
  have loc (t : ℕ) :
      (if (roomAt RRRLL s t ∈ Q ∨ roomAt RRRLL s (t+1) ∈ Q) ∧ letterAt RRRLL s t = .L then 1 else 0) +
        (if roomAt RRRLL s (t+1) ∈ Q then 1 else 0) =
      (if (roomAt RRRLL s t ∈ U ∨ roomAt RRRLL s (t+1) ∈ U) ∧ letterAt RRRLL s t = .L then 1 else 0) +
        2 * (if roomAt RRRLL s t ∉ Q ∧ roomAt RRRLL s (t+1) ∈ Q then 1 else 0) +
        (if roomAt RRRLL s t ∈ Q then 1 else 0) := by
    by_cases a : letterAt RRRLL s t = .L
    · have c : Corner (run RRRLL s t).site (roomAt RRRLL s t) := corner_room _ _
      have step : height f pos h (roomAt RRRLL s (t+1)) = height f pos h (roomAt RRRLL s t) + 1 ∨
          height f pos h (roomAt RRRLL s (t+1)) = height f pos h (roomAt RRRLL s t) - 1 := by
        rw [roomAt_succ,ite_eq_left a]
        rcases axis with rfl|rfl <;> cases pos <;>
          simp only [Corner,height,Bool.false_eq_true,ite_true,ite_false,opp] at c ⊢ <;> omega
      simp only [Q,U,beyond,h,Set.mem_ofPred_eq,col_roomAt,and_true,a,Nat.cast_add,Nat.cast_one]
      unfold h at step
      split_ifs <;> omega
    · rw [roomAt_succ,ite_eq_right a]
      simp [a]
  induction T with
  | zero => simp [countAt,switches,entries,homeOut]
  | succ t ih =>
    dsimp only at ih ⊢
    unfold countAt switches entries at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    have p := loc t
    unfold Q U h at p
    omega

theorem deepAt (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (T j : ℕ)
    (hd : (j : ℤ)+2 ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) :
    Deep (beyond f pos (roomAt RRRLL s 0) j) (run RRRLL s T) := by
  intro k
  let y := (run RRRLL s T).site
  let d := (run RRRLL s T).dir
  have eq : Sharp.slot y d (Sharp.acrossSlot k).1 (Sharp.acrossSlot k).2 =
      opp (corner y d k) (rightRoom y d) := by
    unfold d
    cases (run RRRLL s T).dir <;> cases k <;>
      simp only [Sharp.slot,corner,Sharp.acrossSlot,loc,along,turn,rightRoom,opp,Prod.ext_iff] <;> omega
  have c : Corner (corner y d k) (roomAt RRRLL s T) := by
    change Corner (corner y d k) (rightRoom y d)
    rw [← room_corner y d k]
    exact corner_room _ _
  rw [show Sharp.slot (run RRRLL s T).site (run RRRLL s T).dir _ _ = opp (corner y d k) (roomAt RRRLL s T) from eq]
  refine ⟨?_,(col_opp _ _).trans (col_roomAt _ _ _)⟩
  rcases axis with rfl|rfl <;> cases pos <;>
    simp only [Corner,opp,height,Bool.false_eq_true,ite_true,ite_false] at c hd ⊢ <;> omega

end WordAnt.Discount
