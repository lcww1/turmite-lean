import Boundary

/- The grouping of reads by site below adapts Josh Miller's Board.paid_le
   (copyright 2026 Josh Miller, MIT, see LICENSE and NOTICE).
   Keep the unused price at every odd-crossing site. -/
open WordAnt Finset
namespace AtlasBridge.Boundary
set_option autoImplicit false
variable {n : ℕ} [NeZero n]

open Classical in
noncomputable def both (W : Word n) (s : State n) (T : ℕ) (S : Set Site) : ℕ :=
  ((range T).filter fun t => roomAt W s t ∈ S ∧ opp (run W s t).site (roomAt W s t) ∈ S).card

theorem account {u : ℝ} (hu : 0 ≤ u) (ul : u ≤ 4)
    (W : Word n) (he : Even (lefts W n))
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (S F : Set Site) (hS : ∀ r ∈ S, col r = col (rightRoom s.site s.dir))
    (sub : plus S ⊆ F) :
    paid u W s T S + (u-thetaAt u W) * ((touched W s T S).filter fun z =>
      Odd (lefts W (visits W s T z))).card ≤ thetaAt u W * both W s T F := by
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
  have h4 := sum_le_sum (s := D) (fun z _ => save (visits W s T z))
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at h4
  rw [h2] at h1
  have z0 : price u W 0 = 0 := by simp [price]
  simp only [zero,Fin.val_zero,zero_add,z0,sub_zero] at h1
  have le := Nat.cast_le (α := ℝ) |>.mpr h3
  have tot := mul_le_mul_of_nonneg_left le (thetaAt_nonneg hu W)
  push_cast at tot
  linarith

end AtlasBridge.Boundary
