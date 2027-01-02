import PairEdge
import EdgeClock
open Finset
open AtlasBridge.Boundary
namespace WordAnt.Paired
open Interior (FullWall fitsFull completeWall)
open Discount
open RoomBound Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem countLines {n : ℕ} [NeZero n] (W : Word n) (s : State n) (zero : ∀ z, s.phase z = 0)
    (T j : ℕ) (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool) :
    height f pos (roomAt W s 0) (roomAt W s T) ≤ (j : ℤ) +
      (((touched W s T (beyond f pos (roomAt W s 0) j)).filter fun z =>
        Odd (lefts W (visits W s T z))).image f).card := by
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
  have h := card_le_card sub
  rw [Int.card_Ioc] at h
  change (if pos then b-a else a-b) ≤ _
  unfold c at h
  split_ifs at h ⊢ <;> omega


theorem extraClock (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j i : ℕ)
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) (hj : j ≤ 204)
    (k : ℕ) (bonus : k = 0 ∨ (k = 1 ∧ j < 204 ∧ Twin f pos s T))
    (front : ∃ y, Edge f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s T y = 3) :
    5 * countAt f pos s T j + 3 * (i + k) + 6 ≤ 2 * volumeAt f pos s T j := by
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
    by_cases k : 205 ≤ height f pos h (roomAt RRRLL s u)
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
  have count : ((i+k : ℕ) : ℝ) ≤ ((touched RRRLL s T Q).filter fun z => Odd (lefts RRRLL (visits RRRLL s T z))).card := by
    let A := (touched RRRLL s T Q).filter fun z => Odd (lefts RRRLL (visits RRRLL s T z))
    have lines : i ≤ (A.image f).card := by
      have w := countLines RRRLL s zero T j f axis pos
      change height f pos h (roomAt RRRLL s T) ≤ (j : ℤ) + (A.image f).card at w
      change (j : ℤ) + i ≤ height f pos h (roomAt RRRLL s T) at hd
      omega
    suffices i + k ≤ A.card by exact_mod_cast this
    rcases bonus with rfl|⟨rfl,low,u,v,ne,eq,along,mu,mv⟩
    · exact lines.trans card_image_le
    have incl (z : Site) (az : ajar RRRLL (run RRRLL s T) z = true)
        (ez : f z = if pos then f h + 204 else f h - 203) : z ∈ A := by
      have odd : Odd (lefts RRRLL (visits RRRLL s T z)) := by
        unfold ajar at az
        rw [phase_run,zero,zero_add] at az
        exact (odd_mod RRRLL RRRLL_rule.2.1 _).mp (of_decide_eq_true az)
      have nz : 0 < visits RRRLL s T z := by
        by_contra! no
        rw [show visits RRRLL s T z = 0 by omega] at odd
        simp [lefts] at odd
      obtain ⟨t,ht⟩ := card_pos.mp nz
      obtain ⟨lt,loc⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨t,lt,loc⟩,?_⟩,odd⟩
      have c : Corner z (roomAt RRRLL s t) := loc ▸ corner_room _ _
      by_cases high : j < height f pos h (roomAt RRRLL s t)
      · exact ⟨_,⟨high,col_roomAt _ _ _⟩,c⟩
      refine ⟨opp z (roomAt RRRLL s t),⟨?_,(col_opp _ _).trans (col_roomAt _ _ _)⟩,corner_opp c⟩
      rcases axis with rfl|rfl <;> cases pos <;>
        simp only [Corner,opp,height,Bool.false_eq_true,ite_true,ite_false] at c ez high ⊢ <;> omega
    have strict : (A.image f).card < A.card := by
      apply lt_of_le_of_ne card_image_le
      intro same
      exact ne (card_image_iff.mp same (incl u mu along) (incl v mv (eq.symm.trans along)) eq)
    omega
  unfold countAt volumeAt
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  unfold Q h at ac count
  push_cast at count
  linarith
end WordAnt.Paired
