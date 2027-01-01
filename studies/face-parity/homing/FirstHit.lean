import Main

/- An extension of Josh Miller's Homing Ants at 676973e.
   The site sum adapts Board.paid_le and the colour restriction follows
   Bounds.Contracts.fresh. Copyright (c) 2026 Josh Miller, MIT (see
   LICENSE and NOTICE alongside this file). No changes to the dependency. -/
set_option autoImplicit false
open Finset
namespace WordAnt.FirstHit
variable {n : ℕ} [NeZero n]

-- An unmarked site about to give L has two expensive reads ahead.
-- The second one may be an R, in which case it costs four.
theorem buffer {u : ℝ} (hu : u ≤ 4) (W : Word n) (he : Even (lefts W n))
    (v : ℕ) (l : W (Fin.ofNat n v) = .L) (e : ¬ Odd (lefts W v)) :
    price u W v + 2 * (u - thetaAt u W) ≤ thetaAt u W * v := by
  have odd : Odd (lefts W (v+1)) := by
    rw [lefts_succ,ite_eq_left l]
    exact Nat.odd_add_one.mpr e
  have c : u ≤ cost u W (v+1) := by
    unfold cost
    split_ifs <;> simp_all
  have b := price_le (u := u) W he (v+1+1)
  rw [price_succ,price_succ,show cost u W v = u by rw [cost,ite_eq_left l]] at b
  push_cast at b
  linarith

theorem saved {u : ℝ} (hu : 0 ≤ u) (W : Word n) (he : Even (lefts W n))
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (S : Set Site) (hS : ∀ r ∈ S, col r = col (rightRoom s.site s.dir))
    (x : Site) (hx : ∃ r ∈ S, Corner x r)
    (pos : 0 < visits W s T x)
    (save : price u W (visits W s T x) + 2 * (u - thetaAt u W) ≤
        thetaAt u W * visits W s T x) :
    paid u W s T S + 2 * (u - thetaAt u W) ≤ thetaAt u W * time W s T (plus S) := by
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
  have mem : x ∈ D := by
    obtain ⟨t, ht⟩ := card_pos.mp pos
    obtain ⟨lt, eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_image.mpr ⟨t,lt,eq⟩,hx⟩
  have h4 : ∑ z ∈ D, (price u W (visits W s T z) +
      if z = x then 2 * (u - thetaAt u W) else 0) ≤
      ∑ z ∈ D, thetaAt u W * visits W s T z := by
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z = x
    · subst z; simpa using save
    · simpa [hz] using (price_le (u := u) W he (visits W s T z))
  rw [sum_add_distrib,← mul_sum] at h4
  simp only [sum_ite_eq',mem,ite_true] at h4
  have z0 : price u W 0 = 0 := by simp [price]
  rw [h2] at h1
  simp only [zero,Fin.val_zero,zero_add,z0,sub_zero] at h1
  have total := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr h3) (thetaAt_nonneg hu W)
  push_cast at total
  linarith

-- Until the first visit to a room, none of its corners can have read L.
theorem closed (W : Word n) (he : Even (lefts W n)) (s : State n)
    (zero : ∀ z, s.phase z = 0) (r z : Site) (hz : Corner z r)
    (color : col r = col (roomAt W s 0)) (T : ℕ)
    (newRoom : ∀ t ≤ T, roomAt W s t ≠ r) : ajar W (run W s T) z = false := by
  induction T with
  | zero => exact ajar_zero (zero z)
  | succ T ih =>
    have e := ih fun t ht => newRoom t (by omega)
    have no : ¬ (z = (run W s T).site ∧ letterAt W s T = .L) := by
      rintro ⟨rfl,l⟩
      have c : Corner (run W s T).site (roomAt W s T) := corner_room _ _
      rcases corner_same c hz (by rw [color,col_roomAt]) with eq|eq
      · exact newRoom T (by omega) eq.symm
      · apply newRoom (T+1) le_rfl
        rw [roomAt_succ,ite_eq_left l,← eq]
    unfold letterAt at no
    rw [run,ajar_step W he,e]
    simp [no]

/-- At the instant *before* the first arrival in a new room, its entry
    site supplies the same two-read buffer for every cut containing it. -/
theorem cut (W : Word n) (he : Even (lefts W n)) (ht : theta W < 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (newRoom : ∀ t ≤ T, roomAt W s t ≠ roomAt W s (T+1))
    (S : Set Site) (out : roomAt W s 0 ∉ S) (dest : roomAt W s (T+1) ∈ S) :
    let B := 2 * (costL W - theta W)
    (time W s T S : ℝ) + B - 23/9 ≤ theta W * time W s T (plus S) ∧
      B ≤ theta W * time W s T (plus S) := by
  classical
  let z := (run W s T).site
  have l : letterAt W s T = .L := by
    by_contra no
    apply newRoom T le_rfl
    rw [roomAt_succ,ite_eq_right no]
  have cr : Corner z (roomAt W s (T+1)) := by
    rw [roomAt_succ,ite_eq_left l]
    exact corner_opp (corner_room _ _)
  have cl := closed W he s zero _ z cr (col_roomAt W s _) T newRoom
  have ph : (run W s T).phase z = Fin.ofNat n (visits W s T z) := by
    rw [phase_run,zero,zero_add]
  change W ((run W s T).phase z) = .L at l
  rw [ph] at l
  unfold ajar at cl
  rw [ph,Fin.val_ofNat,decide_eq_false_iff_not,odd_mod W he] at cl
  have bounds : 22/9 ≤ costL W ∧ costL W ≤ 4 := by
    unfold costL; split <;> norm_num
  have sav := buffer bounds.2 W he _ l cl
  have pos : 0 < visits W s T z := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no] at sav
    simp only [price,range_zero,sum_empty,Nat.cast_zero,mul_zero] at sav
    unfold theta at ht
    linarith
  let Q : Set Site := {r | r ∈ S ∧ col r = col (rightRoom s.site s.dir)}
  have eq : time W s T S = time W s T Q := by
    unfold time
    congr 1; ext t
    simp only [mem_filter, Q, Set.mem_ofPred_eq]
    exact ⟨fun k => ⟨k.1,k.2,col_roomAt W s t⟩,fun k => ⟨k.1,k.2.1⟩⟩
  change rightRoom s.site s.dir ∉ S at out
  have unc : ∀ r ∈ Q, Uncharged W s r := by
    intro r hr
    refine ⟨hr.2, ?_⟩
    have ne : r ≠ rightRoom s.site s.dir := fun e => out (e ▸ hr.1)
    rw [ite_eq_right ne]
    simp [ajarCorners,ajar_zero (zero _)]
  have ho : rightRoom s.site s.dir ∉ Q := fun hr => out hr.1
  have paidBound : (time W s T Q : ℝ) ≤ paid (costL W) W s T Q + 23/9 := by
    by_cases sep : Separate W
    · have a := Sep.time_le_paid W he sep s T Q unc
      rw [ite_eq_right ho] at a
      rw [costL,ite_eq_left sep]
      exact a
    · have a := All.time_le_paid W he s T Q unc
      rw [ite_eq_right ho] at a
      rw [costL,ite_eq_right sep]
      linarith
  have hx : ∃ r ∈ Q, Corner z r := ⟨_,⟨dest,col_roomAt W s _⟩,cr⟩
  have ac := saved (costL_pos W).le W he s zero T Q (fun _ hr => hr.2) z hx pos sav
  have mono : (time W s T (plus Q) : ℝ) ≤ time W s T (plus S) := by
    refine Nat.cast_le.mpr (time_mono W s T ?_)
    rintro r (k | ⟨q,k,e⟩)
    · exact Or.inl k.1
    · exact Or.inr ⟨q,k.1,e⟩
  have p := mul_le_mul_of_nonneg_left mono (thetaAt_nonneg (costL_pos W).le W)
  have nn : 0 ≤ paid (costL W) W s T Q := by
    unfold paid
    refine sum_nonneg fun t _ => ?_
    split
    · exact cost_nonneg (costL_pos W).le W _
    · exact le_rfl
  rw [eq]
  dsimp only [theta]
  constructor <;> linarith

/-- Shifting the visit counts by this amount absorbs the surplus
    after paying the unfinished-run allowance at each inner level. -/
noncomputable def shift (W : Word n) :=
  (2 * (costL W - theta W) - 23/9) / (1 - theta W)

theorem hit (W : Word n) (he : Even (lefts W n)) (ht : theta W < 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (m T : ℕ) (pos : 0 < m)
    (arrive : m ≤ distInf (roomAt W s (T+1)) (roomAt W s 0))
    (first : ∀ t ≤ T, distInf (roomAt W s t) (roomAt W s 0) < m) :
    23/9 + shift W ≤ theta W ^ m * (T + shift W) := by
  have p : 0 ≤ theta W := thetaAt_nonneg (costL_pos W).le W
  have eq : shift W * (1 - theta W) = 2 * (costL W - theta W) - 23/9 :=
    div_mul_cancel₀ _ (by linarith)
  have fresh : ∀ t ≤ T, roomAt W s t ≠ roomAt W s (T+1) := by
    intro t h e
    have := first t h
    rw [e] at this
    omega
  let V := fun j => (time W s T (far (roomAt W s 0) j) : ℝ)
  have step (j : ℕ) (hj : j+1 ≤ m) :
      V (j+1) + shift W ≤ theta W * (V j + shift W) ∧
      23/9 + shift W ≤ theta W * (V j + shift W) := by
    have c := cut W he ht s zero T fresh (far (roomAt W s 0) (j+1))
      (by simp [far,distInf]) (Nat.le_trans hj arrive)
    have mono : (time W s T (plus (far (roomAt W s 0) (j+1))) : ℝ) ≤ V j :=
      Nat.cast_le.mpr (time_mono W s T (plus_far _ j))
    have f := mul_le_mul_of_nonneg_left mono p
    dsimp only [V] at *
    constructor <;> linarith [c.1,c.2]
  have iter (j : ℕ) (hj : j ≤ m) : V j + shift W ≤ theta W ^ j * (T + shift W) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact add_le_add_left (Nat.cast_le.mpr (time_le _ _ _ _)) _
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (step j hj).1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) p)
  cases m with
  | zero => omega
  | succ j =>
    rw [pow_succ',mul_assoc]
    exact (step j le_rfl).2.trans (mul_le_mul_of_nonneg_left (iter j (by omega)) p)

theorem maxRight (W : Word n) (he : Even (lefts W n)) (ht : theta W < 1)
    (s : State n) (zero : ∀ z, s.phase z = 0) (T : ℕ) (pos : 0 < reach W s T) :
    23/9 + shift W ≤ theta W ^ reach W s T * ((T:ℝ) - 1 + shift W) := by
  induction T with
  | zero => simp [reach,distInf] at pos
  | succ T ih =>
    have p : 0 ≤ theta W := thetaAt_nonneg (costL_pos W).le W
    have old (t : ℕ) (le : t ≤ T) : distInf (roomAt W s t) (roomAt W s 0) ≤ reach W s T :=
      Finset.le_sup (f := fun u => distInf (roomAt W s u) (roomAt W s 0))
        (mem_range.mpr (by omega : t < T+1))
    have e : reach W s (T+1) = max (distInf (roomAt W s (T+1)) (roomAt W s 0)) (reach W s T) := by
      unfold reach
      rw [range_add_one (n := T+1),sup_insert]
    rw [e] at pos ⊢
    push_cast
    rw [add_sub_cancel_right]
    rcases le_or_gt (distInf (roomAt W s (T+1)) (roomAt W s 0)) (reach W s T) with le | gt
    · rw [max_eq_right le] at pos ⊢
      exact (ih pos).trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg p _))
    · rw [max_eq_left gt.le] at pos ⊢
      exact hit W he ht s zero _ T pos le_rfl (fun t h => (old t h).trans_lt gt)

/-- The blank-board record inequality at Miller's main table price. -/
theorem maximum (σ : Side) (W : Word n) (he : Even (lefts W n)) (ht : theta W < 1)
    (x : Site) (d : Dir) (T : ℕ)
    (pos : 0 < farthest σ (σ.word W) (blank n x d) T) :
    23/9 + shift W ≤ theta W ^ farthest σ (σ.word W) (blank n x d) T *
      ((T:ℝ) - 1 + shift W) := by
  cases σ with
  | right => exact maxRight W he ht (blank n x d) (fun _ => rfl) T pos
  | left =>
    rw [farthest_left,mirror_blank] at pos ⊢
    exact maxRight W he ht (blank n _ _) (fun _ => rfl) T pos

theorem logarithmic (σ : Side) (W : Word n) (mixed : Mixed W) (he : Even (lefts W n))
    (ht : theta W < 1) (x : Site) (d : Dir) (T : ℕ) (hT : 1 ≤ T) :
    (farthest σ (σ.word W) (blank n x d) T : ℝ) ≤ Real.log T / Real.log (1/theta W) := by
  have p : 0 < theta W := thetaAt_pos (costL_pos W) W he (lefts_pos mixed)
  have logpos : 0 < Real.log (1/theta W) := Real.log_pos (by rw [lt_div_iff₀ p]; linarith)
  have t1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  let m := farthest σ (σ.word W) (blank n x d) T
  change (m:ℝ) ≤ _
  rcases Nat.eq_zero_or_pos m with eq|pos
  · rw [eq,Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg t1) logpos.le
  have b := maximum σ W he ht x d T pos
  change 23/9 + shift W ≤ theta W ^ m * ((T:ℝ) - 1 + shift W) at b
  have q : 0 ≤ shift W := by
    have : 22/9 ≤ costL W := by unfold costL; split <;> norm_num
    exact div_nonneg (by linarith) (by linarith)
  have power : theta W ^ m ≤ 1 := pow_le_one₀ p.le ht.le
  have one : 1 ≤ theta W ^ m * T := by
    linarith [mul_le_of_le_one_left q power,pow_pos p m]
  have logs := Real.log_nonneg one
  rw [Real.log_mul (pow_pos p _).ne' (by linarith),Real.log_pow] at logs
  rw [le_div_iff₀ logpos,one_div,Real.log_inv]
  linarith

theorem five (σ : Side) (x : Site) (d : Dir) (T : ℕ)
    (pos : 0 < farthest σ (σ.word RRRLL) (blank 5 x d) T) :
    176/9 ≤ (44/45 : ℝ) ^ farthest σ (σ.word RRRLL) (blank 5 x d) T * ((T:ℝ) + 16) := by
  have th : theta RRRLL = 44/45 := by
    rw [theta_separate RRRLL RRRLL_rule.2.2.1,RRRLL_theta]
  have eq : shift RRRLL = 17 := by
    rw [shift,th,costL,ite_eq_left RRRLL_rule.2.2.1]
    norm_num
  have h := maximum σ RRRLL RRRLL_rule.2.1 (by rw [th]; norm_num) x d T pos
  rw [eq,th] at h
  linarith

end WordAnt.FirstHit

#print axioms WordAnt.FirstHit.maximum
#print axioms WordAnt.FirstHit.logarithmic
#print axioms WordAnt.FirstHit.five
