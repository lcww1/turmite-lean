import Track
open Finset AtlasBridge.Boundary
namespace WordAnt.Discount
open RoomBound
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Classical

theorem oneSide {n : ℕ} [NeZero n] (W : Word n) (s : State n) (zero : ∀ z, s.phase z = 0)
    (T j : ℕ) (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool) :
    height f pos (roomAt W s 0) (roomAt W s T) ≤ (j : ℤ) +
      ((touched W s T (beyond f pos (roomAt W s 0) j)).filter fun z =>
        Odd (lefts W (visits W s T z))).card := by
  let D := (range T).image fun t => (run W s t).site
  have cover : ∀ t < T, (run W s t).site ∈ D :=
    fun t ht => mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  let a := f (roomAt W s 0)
  let b := f (roomAt W s T)
  let c := if pos then min b (a+j) else max b (a-j)
  have sub : Ioc (min c b) (max c b) ⊆
      ((touched W s T (beyond f pos (roomAt W s 0) j)).filter fun z =>
        Odd (lefts W (visits W s T z))).image f := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hk
    have sep : (if pos then a+j < k else k ≤ a-j) := by unfold c at lo hi; cases pos <;> simp_all only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    by_contra none
    have ev : Even (∑ z ∈ D.filter (fun z => f z = k), lefts W (visits W s T z)) := by
      apply Finset.even_sum
      intro z hz
      obtain ⟨zd,zk⟩ := mem_filter.mp hz
      apply Nat.not_odd_iff_even.mp
      intro odd
      apply none
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zd,?_⟩,odd⟩,zk⟩
      obtain ⟨t,_,tx⟩ := mem_image.mp zd
      have cr : Corner z (roomAt W s t) := tx ▸ corner_room _ _
      by_cases h : (j : ℤ) < height f pos (roomAt W s 0) (roomAt W s t)
      · exact ⟨_,⟨h,col_roomAt W s t⟩,cr⟩
      refine ⟨opp z (roomAt W s t),⟨?_,(col_opp _ _).trans (col_roomAt W s t)⟩,corner_opp cr⟩
      unfold a at sep
      rcases axis with rfl|rfl <;> cases pos <;> simp only [Corner,opp,height,Bool.false_eq_true,ite_true,ite_false] at cr h sep ⊢ <;> omega
    have p := line W s zero D T cover f axis k
    rw [Nat.even_iff] at ev
    change (_ + (if k ≤ a then 1 else 0)) % 2 = if k ≤ b then 1 else 0 at p
    unfold c at lo hi
    split_ifs at p lo hi <;> omega
  have h := (card_le_card sub).trans card_image_le
  rw [Int.card_Ioc] at h
  change (if pos then b-a else a-b) ≤ _
  unfold c at h
  split_ifs at h ⊢ <;> omega


theorem cost_eq (s : State 5) (T : ℕ) (S : Set Site) :
    paid (31/13) RRRLL s T S = 31/13 * switches RRRLL s T S := by
  unfold paid switches
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [cost_here]
  unfold letterAt
  by_cases a : RRRLL ((run RRRLL s t).phase (run RRRLL s t).site) = .L
  · simp [a]
  · have shut : ajar RRRLL (run RRRLL s t) (run RRRLL s t).site = false := by
      rw [Bool.eq_false_iff]; exact fun c => a (RRRLL_rule.2.2.1.at_ajar c).1
    simp [a,shut]

noncomputable def volumeAt (f : Site → ℤ) (pos : Bool) (s : State 5) (T j : ℕ) : ℕ :=
  both RRRLL s T {r | (j : ℤ) ≤ height f pos (roomAt RRRLL s 0) r}

noncomputable def countAt (f : Site → ℤ) (pos : Bool) (s : State 5) (T j : ℕ) : ℕ :=
  switches RRRLL s T (beyond f pos (roomAt RRRLL s 0) j)

theorem clockBound (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j i : ℕ)
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) :
    5 * countAt f pos s T j + 3 * i ≤ 2 * volumeAt f pos s T j := by
  let h := roomAt RRRLL s 0
  let Q := beyond f pos h j
  have sub : plus Q ⊆ {r | (j : ℤ) ≤ height f pos h r} := by
    rintro r (k | ⟨q,k,a,b⟩)
    · exact le_of_lt k.1
    · have u : (j : ℤ) < height f pos h q := k.1
      change (j : ℤ) ≤ height f pos h r
      rcases axis with rfl|rfl <;> cases pos <;>
        simp only [height,Bool.false_eq_true,ite_true,ite_false] at u ⊢ <;> omega
  have ac := account (u := 31/13) (by norm_num) (by norm_num)
    RRRLL RRRLL_rule.2.1 s zero T Q _ (fun _ hr => hr.2) sub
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
end WordAnt.Discount
