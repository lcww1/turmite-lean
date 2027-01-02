import Balance
open Finset AtlasBridge.Boundary
namespace WordAnt.Stripes
open Discount Classical RoomBound
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- The site on the line separating room heights j and j+1 has level j+1. -/
def level (f : Site → ℤ) (pos : Bool) (h z : Site) : ℤ :=
  if pos then f z - f h else f h + 1 - f z

/-- The incoming heading is perpendicular to the line through this site. -/
def normal (f : Site → ℤ) (h z : Site) : Prop :=
  col z = col h ↔ f (0,1) = 1

theorem paired (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (h z : Site) (d : Dir) (l : Turn) (c : col (rightRoom z d) = col h) (k : ℤ) :
    let y := ahead z (turn l d)
    (level f pos h z = k ∧ normal f h z) ↔ (level f pos h y = k ∧ ¬ normal f h y) := by
  dsimp only
  rcases axis with rfl|rfl <;> cases d <;> cases l <;>
    simp [normal, col, rightRoom, turn, ahead, level] at c ⊢ <;> omega

theorem price (v : ℕ) : 5 * lefts RRRLL v ≤ 2 * v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases sm : v < 5
    · interval_cases v <;> decide
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sm)
    have w := ih n (by omega)
    rw [lefts_add,show lefts RRRLL 5 = 2 by decide]
    omega

noncomputable def V (s : State 5) (D : Finset Site) (t : ℕ) :=
  ∑ z ∈ D, visits RRRLL s t z
noncomputable def L (s : State 5) (D : Finset Site) (t : ℕ) :=
  ∑ z ∈ D, lefts RRRLL (visits RRRLL s t z)

theorem cheap (s : State 5) (D : Finset Site) (t : ℕ) : 5 * L s D t ≤ 2 * V s D t := by
  unfold L V
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun z _ => price _

theorem addV (s : State 5) (D : Finset Site) (t : ℕ) :
    V s D (t+1) = V s D t + if (run RRRLL s t).site ∈ D then 1 else 0 := by
  simp only [V, visits_succ, sum_add_distrib, sum_ite_eq]

theorem addL (s : State 5) (zero : ∀ z, s.phase z = 0) (D : Finset Site) (t : ℕ) :
    L s D (t+1) = L s D t + if (run RRRLL s t).site ∈ D ∧ letterAt RRRLL s t = .L then 1 else 0 := by
  let x := (run RRRLL s t).site
  have ph : RRRLL (Fin.ofNat 5 (visits RRRLL s t x)) = letterAt RRRLL s t := by
    unfold letterAt
    rw [phase_run,zero,zero_add]
  have upd (z : Site) : lefts RRRLL (visits RRRLL s (t+1) z) =
      lefts RRRLL (visits RRRLL s t z) +
      if x = z then (if letterAt RRRLL s t = .L then 1 else 0) else 0 := by
    rw [visits_succ]
    by_cases h : x = z
    · subst z
      change lefts RRRLL (visits RRRLL s t x + if x = x then 1 else 0) = _
      simp only [ite_true, lefts_succ, ph]
    · simp [show (run RRRLL s t).site ≠ z from h, h]
  simp only [L,upd,sum_add_distrib,sum_ite_eq]
  unfold x
  split_ifs <;> simp_all

theorem band (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (h r z : Site) (c : Corner z r) (j : ℕ) :
    ((j : ℤ) < level f pos h z ↔
      j ≤ height f pos h r ∧ j ≤ height f pos h (opp z r)) ∧
    ((j : ℤ) < level f pos h z ↔
      j < height f pos h r ∨ j < height f pos h (opp z r)) := by
  rcases axis with rfl|rfl <;> cases pos <;>
    simp [Corner,level,height,opp] at c ⊢ <;> omega

theorem addBand (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (t j : ℕ) :
    let z := (run RRRLL s t).site
    let h := roomAt RRRLL s 0
    (volumeAt f pos s (t+1) j = volumeAt f pos s t j + if j < level f pos h z then 1 else 0) ∧
    (countAt f pos s (t+1) j = countAt f pos s t j +
        if j < level f pos h z ∧ letterAt RRRLL s t = .L then 1 else 0) := by
  dsimp only
  have w := band f axis pos (roomAt RRRLL s 0) (roomAt RRRLL s t) (run RRRLL s t).site (corner_room _ _) j
  constructor
  · unfold volumeAt both
    rw [card_filter_succ]
    simp only [Set.mem_ofPred_eq,w.1]
    split_ifs <;> rfl
  · unfold countAt switches
    rw [sum_range_succ]
    by_cases a : letterAt RRRLL s t = .L
    · simp only [beyond,Set.mem_ofPred_eq,col_roomAt,and_true,a,roomAt_succ,ite_true,col_opp,w.2]
    · simp [a]
end WordAnt.Stripes
