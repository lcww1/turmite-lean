import Boundary

/- The grouping of reads by site below adapts Josh Miller's Board.paid_le
   (copyright 2026 Josh Miller, MIT, see LICENSE and NOTICE).
   At equality keep the unused price at every odd-crossing site. -/
open WordAnt Finset
namespace AtlasBridge.Boundary
set_option autoImplicit false
variable {n : ℕ} [NeZero n]

theorem account {u : ℝ} (hu : 0 ≤ u) (ul : u ≤ 4)
    (W : Word n) (he : Even (lefts W n)) (ht : thetaAt u W ≤ 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (S : Set Site) (hS : ∀ r ∈ S, col r = col (rightRoom s.site s.dir)) :
    paid u W s T S + (u-1) * ((touched W s T S).filter fun z =>
      Odd (lefts W (visits W s T z))).card ≤ time W s T (plus S) := by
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
  have h3 : ∑ z ∈ D, visits W s T z ≤ time W s T (plus S) := by
    have : ∑ z ∈ D, visits W s T z = ((range T).filter fun t => (run W s t).site ∈ D).card := by
      rw [card_eq_sum_card_fiberwise (f := fun t => (run W s t).site) (t := D)
        fun t ht => mem_coe.mpr (mem_filter.mp (mem_coe.mp ht)).2]
      refine sum_congr rfl fun z hz => ?_
      unfold visits
      congr 1; ext t; simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hz⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [this]
    unfold time
    refine card_le_card fun t ht => ?_
    simp only [mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    obtain ⟨r, hr, c1⟩ := (mem_filter.mp ht.2).2
    have c2 : Corner (run W s t).site (roomAt W s t) := corner_room _ _
    rcases corner_same c1 c2 (by rw [hS r hr, col_roomAt W s t]; rfl) with g | g
    · exact Or.inl (g ▸ hr)
    · exact Or.inr ⟨r, hr, g ▸ door_opp c1⟩
  have lim (v : ℕ) : price u W v ≤ (v : ℝ) := by
    have := (price_le (u := u) W he v).trans
      (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg v))
    simpa using this
  have save (v : ℕ) : price u W v + (if Odd (lefts W v) then u-1 else 0) ≤ v := by
    split
    next odd =>
      have k := lim (v+1)
      rw [price_succ] at k
      have cheap : u ≤ cost u W v := by unfold cost; split_ifs <;> simp_all
      push_cast at k
      linarith
    next => simpa using lim v
  have h4 := sum_le_sum (s := D) (fun z _ => save (visits W s T z))
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at h4
  rw [h2] at h1
  have z0 : price u W 0 = 0 := by simp [price]
  simp only [zero,Fin.val_zero,zero_add,z0,sub_zero] at h1
  have le := Nat.cast_le (α := ℝ) |>.mpr h3
  push_cast at le
  linarith

-- Keep the exact price and the additive allowance for either table.
noncomputable def allowance (W : Word n) : ℝ := by
  classical
  exact if Separate W then 23/9 else 3/2

theorem layer (W : Word n) (he : Even (lefts W n)) (ht : theta W ≤ 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T j : ℕ) :
    let h := roomAt W s 0
    (time W s T (far h (j+1)) : ℝ) +
      (costL W-1) * ((distInf (roomAt W s T) h : ℝ) - j) ≤
      time W s T (far h j) + allowance W := by
  classical
  let h := roomAt W s 0
  let Q := outer h j
  have eq : time W s T (far h (j+1)) = time W s T Q := by
    unfold time
    congr 1; ext t
    simp only [mem_filter, Q, outer, Set.mem_ofPred_eq]
    exact ⟨fun k => ⟨k.1,k.2,col_roomAt W s t⟩,fun k => ⟨k.1,k.2.1⟩⟩
  have ho : rightRoom s.site s.dir ∉ Q := by
    change h ∉ Q
    intro k
    have bad : j+1 ≤ distInf h h := k.1
    simp [distInf] at bad
  have unc : ∀ r ∈ Q, Uncharged W s r := by
    intro r hr
    refine ⟨hr.2, ?_⟩
    have ne : r ≠ rightRoom s.site s.dir := fun e => ho (e ▸ hr)
    rw [ite_eq_right ne]
    simp [ajarCorners,ajar_zero (zero _)]
  have pay : (time W s T Q : ℝ) ≤ paid (costL W) W s T Q + allowance W := by
    by_cases sep : Separate W
    · simpa [allowance,costL,sep,ho] using Sep.time_le_paid W he sep s T Q unc
    · simpa [allowance,costL,sep,ho] using All.time_le_paid W he s T Q unc
  have bounds : 1 ≤ costL W ∧ costL W ≤ 4 := by unfold costL; split <;> norm_num
  have ac := account (costL_pos W).le bounds.2 W he ht s zero T Q (fun _ hr => hr.2)
  have mono : (time W s T (plus Q) : ℝ) ≤ time W s T (far h j) := by
    refine Nat.cast_le.mpr (time_mono W s T ?_)
    apply Set.Subset.trans _ (plus_far h j)
    rintro r (k | ⟨q,k,e⟩)
    · exact Or.inl k.1
    · exact Or.inr ⟨q,k.1,e⟩
  have count : (distInf (roomAt W s T) h : ℝ) ≤ (j : ℝ) +
      ((touched W s T Q).filter fun z => Odd (lefts W (visits W s T z))).card := by
    exact_mod_cast max_le (axisBound W s zero T j Prod.fst (Or.inl rfl))
      (axisBound W s zero T j Prod.snd (Or.inr rfl))
  have k := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr count) (sub_nonneg.mpr bounds.1)
  change (time W s T (far h (j+1)) : ℝ) + _ ≤ _
  rw [eq]
  linarith

end AtlasBridge.Boundary
