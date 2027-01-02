import HorizonEdge
import EdgeClock
open Finset
open AtlasBridge.Boundary
namespace WordAnt.Horizon
open Interior (FullWall fitsFull completeWall)
open Discount
open Frontier (Clear)
open RoomBound Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem extraClock {D : ℕ} (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j i : ℕ)
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) (hj : j ≤ (D + 1))
    (front : ∃ y, Edge D f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s T y = 3) :
    5 * countAt f pos s T j + 3 * i + 6 ≤ 2 * volumeAt f pos s T j := by
  let h := roomAt RRRLL s 0
  let Q := beyond f pos h j
  have sub : plus Q ⊆ {r | (j : ℤ) ≤ height f pos h r} := by
    rintro r (k | ⟨q,k,a,b⟩)
    · exact le_of_lt k.1
    · have u : (j : ℤ) < height f pos h q := k.1
      change (j : ℤ) ≤ height f pos h r
      rcases axis with rfl|rfl <;> cases pos <;>
        simp only [height,Bool.false_eq_true,ite_true,ite_false] at u ⊢ <;> omega
  obtain ⟨y,ey,vy⟩ := front
  have hy : y ∈ touched RRRLL s T Q := by
    unfold visits at vy
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < ((range T).filter fun u => (run RRRLL s u).site = y).card)
    obtain ⟨uT,eq⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_image.mpr ⟨u,uT,eq⟩,?_⟩
    have c : Corner y (roomAt RRRLL s u) := eq ▸ corner_room _ _
    by_cases k : (D + 2) ≤ height f pos h (roomAt RRRLL s u)
    · exact ⟨_,⟨by omega,col_roomAt _ _ _⟩,c⟩
    have o := (acrossEdge axis ey c (lt_of_not_ge k)).2
    unfold Q h
    exact ⟨_,⟨by omega,(col_opp _ _).trans (col_roomAt _ _ _)⟩,corner_opp c⟩
  have free : price (31/13) RRRLL 3 = 0 := by
    rw [price_eq,Sep.inside_eq RRRLL_rule.2.2.1 3 (by decide), show lefts RRRLL 3 = 0 by decide]
    simp
  have ac := savedAccount (u := 31/13) (by norm_num) (by norm_num)
    RRRLL RRRLL_rule.2.1 s zero T Q _ (fun _ hr => hr.2) sub y hy vy free (by rw [show lefts RRRLL 3 = 0 by decide]; simp)
  rw [theta31,cost_eq] at ac
  have count : (i : ℝ) ≤ ((touched RRRLL s T Q).filter fun z => Odd (lefts RRRLL (visits RRRLL s T z))).card := by
    have := oneSide RRRLL s zero T j f axis pos
    unfold Q h
    exact_mod_cast (show (i : ℤ) ≤ (((touched RRRLL s T (beyond f pos (roomAt RRRLL s 0) j)).filter
       fun z => Odd (lefts RRRLL (visits RRRLL s T z))).card : ℤ) by omega)
  unfold countAt volumeAt
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  unfold Q h at ac count
  linarith
end WordAnt.Horizon
