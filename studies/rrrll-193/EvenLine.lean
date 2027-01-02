import Stripes
open Finset AtlasBridge.Boundary
namespace WordAnt.Stripes
open Discount Classical RoomBound
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- On a complete intervening line every normal arrival is followed by
a tangential arrival at a site of the other colour, and conversely.
The two classes therefore have equal read counts. -/
theorem evenLineCost (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ) (hj : 1 ≤ j)
    (hd : (j : ℤ) + 1 < height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) :
    let e := entries RRRLL s T (beyond f pos (roomAt RRRLL s 0) j)
    volumeAt f pos s T (j+1) + 5 * e + e % 2 ≤ volumeAt f pos s T j := by
  dsimp only
  let h := roomAt RRRLL s 0
  let a (z : Site) := level f pos h z = (j : ℤ)+1 ∧ normal f h z
  let b (z : Site) := level f pos h z = (j : ℤ)+1 ∧ ¬normal f h z
  let x (t : ℕ) := (run RRRLL s t).site
  let D := (range T).image x
  let A := D.filter a
  let B := D.filter b
  have start : ¬ b (x 0) := by
    intro bad
    have c : Corner (x 0) h := corner_room _ _
    have g := bad.1
    rcases axis with rfl|rfl <;> cases pos <;> simp [level,Corner] at g c <;> omega
  have stop : ¬ b (x T) := by
    intro bad
    have c : Corner (x T) (roomAt RRRLL s T) := corner_room _ _
    have g := bad.1
    change (j : ℤ) + 1 < height f pos h (roomAt RRRLL s T) at hd
    rcases axis with rfl|rfl <;> cases pos <;> simp [level,Corner,height] at g c hd <;> omega
  have aux (t : ℕ) (lt : t ≤ T) :
      (V s A t = V s B t + if b (x t) then 1 else 0) ∧
      (volumeAt f pos s t j = volumeAt f pos s t (j+1) + V s A t + V s B t) ∧
      (countAt f pos s t j = countAt f pos s t (j+1) + L s A t + L s B t) := by
    induction t with
    | zero => simp [V,L,visits,lefts,volumeAt,countAt,both,switches,start]
    | succ t ih =>
      obtain ⟨pe,ve,le⟩ := ih (by omega)
      have ha : (run RRRLL s t).site ∈ A ↔ a (x t) :=
        (mem_filter.trans (and_iff_right (mem_image.mpr ⟨t,mem_range.mpr lt,rfl⟩)))
      have hb : (run RRRLL s t).site ∈ B ↔ b (x t) :=
        (mem_filter.trans (and_iff_right (mem_image.mpr ⟨t,mem_range.mpr lt,rfl⟩)))
      have ab : a (x t) ↔ b (x (t+1)) :=
        paired f axis pos h (x t) (run RRRLL s t).dir (letterAt RRRLL s t) (col_roomAt _ _ _) _
      have w := addBand f axis pos s t j
      have y := addBand f axis pos s t (j+1)
      dsimp only at w y
      rw [addV,addV]
      constructor
      · simp only [ha,hb,ab]
        omega
      rw [w.1,y.1,w.2,y.2,addL s zero,addL s zero]
      simp only [ha,hb,a,b,x,Nat.cast_add,Nat.cast_one]
      clear w y pe ab start stop
      by_cases q : normal f (roomAt RRRLL s 0) (run RRRLL s t).site <;>
        by_cases r : letterAt RRRLL s t = .L <;>
          simp only [h,q,r,and_true,not_true_eq_false,and_false,not_false_eq_true,ite_false] <;>
          constructor <;> (try split_ifs) <;> omega
  obtain ⟨pe,ve,le⟩ := aux T le_rfl
  rw [ite_eq_right stop] at pe
  have eq := balance f axis pos s T j
  dsimp only at eq
  have yes : roomAt RRRLL s T ∈ beyond f pos (roomAt RRRLL s 0) j := ⟨by omega,col_roomAt _ _ _⟩
  rw [ite_eq_left yes] at eq
  have ca := cheap s A T
  have cb := cheap s B T
  by_cases cmp : L s A T ≤ L s B T <;> omega
end WordAnt.Stripes
