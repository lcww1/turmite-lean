import Edge

/- The grouping of reads by site below adapts Josh Miller's Board.paid_le
   (copyright 2026 Josh Miller, MIT, see LICENSE and NOTICE).
   Keep the unused price at every odd-crossing site. -/
open WordAnt Finset
namespace AtlasBridge.Boundary
set_option autoImplicit false
variable {n : ℕ} [NeZero n]


theorem savedAccount {u : ℝ} (hu : 0 ≤ u) (ul : u ≤ 4)
    (W : Word n) (he : Even (lefts W n))
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (S F : Set Site) (hS : ∀ r ∈ S, col r = col (rightRoom s.site s.dir))
    (sub : plus S ⊆ F)
    (y : Site) (hy : y ∈ touched W s T S) (vy : visits W s T y = 3)
    (free : price u W 3 = 0) (odd3 : ¬ Odd (lefts W 3)) :
    paid u W s T S + (u-thetaAt u W) * ((touched W s T S).filter fun z =>
      Odd (lefts W (visits W s T z))).card + 3 * thetaAt u W ≤ thetaAt u W * both W s T F := by
  classical
  set D := touched W s T S with hD
  -- the charged reads are made at sites of D
  have h1 : paid u W s T S ≤ ∑ t ∈ (range T).filter (fun t => (run W s t).site ∈ D),
      cost u W ((run W s t).phase (run W s t).site) := by
    unfold paid
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => cost_nonneg hu W _
    obtain ⟨tT, h⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨tT, mem_filter.mpr ⟨mem_image.mpr ⟨t, tT, rfl⟩, ?_⟩⟩
    have c : Corner (run W s t).site (roomAt W s t) := corner_room _ _
    rcases h with h | h
    · exact ⟨_, h, c⟩
    · refine ⟨_, h, ?_⟩
      rw [roomAt_succ]; split_ifs
      · exact corner_opp c
      · exact c
  have h2 : ∑ t ∈ (range T).filter (fun t => (run W s t).site ∈ D),
      cost u W ((run W s t).phase (run W s t).site) =
      ∑ z ∈ D, (price u W ((s.phase z : ℕ) + visits W s T z) - price u W (s.phase z)) := by
    rw [← sum_fiberwise_of_maps_to (g := fun t => (run W s t).site) (t := D)
      fun t ht => (mem_filter.mp ht).2]
    refine sum_congr rfl fun z hz => ?_
    rw [← reads_cost u W he]
    refine sum_congr ?_ fun t ht => by rw [(mem_filter.mp ht).2]
    ext t; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hz⟩, h.2⟩⟩
  -- and all reads of such a site are made in S⁺
  have h3 : ∑ z ∈ D, visits W s T z ≤ both W s T F := by
    have : ∑ z ∈ D, visits W s T z = ((range T).filter fun t => (run W s t).site ∈ D).card := by
      rw [card_eq_sum_card_fiberwise (f := fun t => (run W s t).site) (t := D)
        fun t ht => mem_coe.mpr (mem_filter.mp (mem_coe.mp ht)).2]
      refine sum_congr rfl fun z hz => ?_
      unfold visits
      congr 1; ext t; simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hz⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [this]
    unfold both
    refine card_le_card fun t ht => ?_
    simp only [mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    obtain ⟨r, hr, c1⟩ := (mem_filter.mp ht.2).2
    have mem (v : Site) (cv : col v = col (roomAt W s 0))
        (c2 : Corner (run W s t).site v) : v ∈ F := by
      apply sub
      rcases corner_same c1 c2 ((hS r hr).trans cv.symm) with g | g
      · exact Or.inl (g ▸ hr)
      · exact Or.inr ⟨r, hr, g ▸ door_opp c1⟩
    exact ⟨mem _ (col_roomAt W s t) (corner_room _ _),
      mem _ ((col_opp _ _).trans (col_roomAt W s t)) (corner_opp (corner_room _ _))⟩
  have lim (v : ℕ) : price u W v ≤ thetaAt u W * v := price_le W he v
  have save (v : ℕ) : price u W v + (if Odd (lefts W v) then u-thetaAt u W else 0) ≤ thetaAt u W * v := by
    split
    next odd =>
      have k := lim (v+1)
      rw [price_succ] at k
      have cheap : u ≤ cost u W v := by unfold cost; split_ifs <;> simp_all
      push_cast at k
      linarith
    next => simpa using lim v
  have special (z : Site) :
      price u W (visits W s T z) + (if Odd (lefts W (visits W s T z)) then u-thetaAt u W else 0) +
      (if z = y then 3 * thetaAt u W else 0) ≤ thetaAt u W * visits W s T z := by
    by_cases k : z = y
    · subst z
      simp [vy,free,odd3,mul_comm]
    · simpa [k] using save (visits W s T z)
  have h4 := sum_le_sum (s := D) (fun z _ => special z)
  rw [sum_add_distrib,sum_add_distrib, sum_ite_eq', ite_eq_left (show y ∈ D from hy),
      ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at h4
  rw [h2] at h1
  have z0 : price u W 0 = 0 := by simp [price]
  simp only [zero,Fin.val_zero,zero_add,z0,sub_zero] at h1
  have le := Nat.cast_le (α := ℝ) |>.mpr h3
  have tot := mul_le_mul_of_nonneg_left le (thetaAt_nonneg hu W)
  push_cast at tot
  linarith

end AtlasBridge.Boundary

open AtlasBridge.Boundary
namespace WordAnt.Discount
open RoomBound Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem extraClock (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j i : ℕ)
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) (hj : j ≤ 274)
    (front : ∃ y, Edge f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s T y = 3) :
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
    by_cases k : 275 ≤ height f pos h (roomAt RRRLL s u)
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
end WordAnt.Discount
