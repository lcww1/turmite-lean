import TurmiteLean.Highways.PlateauSixLap.Corner

/-!
# The row-zero argument (R4–R9 and R11–R12 of the S6 argument)

Under the standing hypotheses H (u, v odd, u < v, v = u + 6 and the full blank relation `BlankReturnDataEq u v`),
the cells x_i = (i, 0) of row zero are classified through the six-lap weights of `Weights`, the mirror crossings of
L3 (`stage_exact_mirror_crossings`) and the split of `Corner`, ending in the count 6 = S₋₁ + S₁ ≤ 4. Compass sides
are taken literally; the south side of x_i is `axisHalfEdge i`.
-/

namespace TurmiteLean.Highways.PlateauSixLap
open TurmiteLean.Parity PlateauFirstContact PlateauSeparation
open Classical

/-- The standing hypotheses H. -/
structure Hyp (u v : Nat) : Prop where
  hu : u % 2 = 1
  hv : v % 2 = 1
  huv : u < v
  h6 : v = u + 6
  h : BlankReturnDataEq u v

theorem ind_of {u k : Nat} {p : LatticeHalfEdge} (h : OnGamma (lapIter (u + k) Parity.blank) p) :
    ind u k p = 1 := by
  unfold ind gammaIndicator; simp [h]

theorem ind_of_not {u k : Nat} {p : LatticeHalfEdge} (h : ¬ OnGamma (lapIter (u + k) Parity.blank) p) :
    ind u k p = 0 := by
  unfold ind gammaIndicator; simp [h]

theorem ind_le_weight (u k : Nat) (p : LatticeHalfEdge) (hk : k ≤ 5) : ind u k p ≤ weight u p := by
  unfold weight
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- L3 at the lap `u + k`. -/
theorem lap_crossings (u k : Nat) : ∃ a : Int, a % 2 = 1 ∧
    ∀ i : Int, OnGamma (lapIter (u + k) Parity.blank) (axisHalfEdge i) ↔ i = 0 ∨ i = a :=
  stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant (u + k)

theorem ind_axis_zero (u k : Nat) : ind u k (axisHalfEdge 0) = 1 := by
  obtain ⟨_, _, hiff⟩ := lap_crossings u k
  exact ind_of ((hiff 0).mpr (Or.inl rfl))

theorem south_zero_six (u : Nat) : weight u (axisHalfEdge 0) = 6 := by
  unfold weight; simp only [ind_axis_zero]

theorem ind_axis_even (u k : Nat) (i : Int) (hi : i % 2 = 0) (h0 : i ≠ 0) : ind u k (axisHalfEdge i) = 0 := by
  obtain ⟨a, ha, hiff⟩ := lap_crossings u k
  apply ind_of_not
  intro hg
  rcases (hiff i).mp hg with h | h
  · exact h0 h
  · omega

theorem south_even_zero (u : Nat) (i : Int) (hi : i % 2 = 0) (h0 : i ≠ 0) : weight u (axisHalfEdge i) = 0 := by
  have e := fun k => ind_axis_even u k i hi h0
  unfold weight
  rw [e 0, e 1, e 2, e 3, e 4, e 5]

/-- R7: the label difference vanishes on the south side of every row-zero cell. -/
theorem delta_axis {u v : Nat} (H : Hyp u v) (i : Int) : labelDifference u v (axisHalfEdge i) = 0 := by
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff u v).mp H.h
  exact (blank_returns_classification u v H.hu H.hv hV hrot hrec).2.2.2.1 (axisHalfEdge i)
    (meetsLine_of_onLine _ _ (onMirrorLine_axisHalfEdge i))

theorem south_even {u v : Nat} (H : Hyp u v) (i : Int) : weight u (axisHalfEdge i) % 2 = 0 := by
  have e := labelDifference_val u v H.h6 (axisHalfEdge i)
  rw [delta_axis H i] at e
  have e2 : weight u (axisHalfEdge i) % 2 = (0 : Fin 2).val := e.symm
  exact e2

theorem cutoffs {u v : Nat} (H : Hyp u v) : ∃ ρ, 3 ≤ ρ ∧ FirstSinglePass u v ρ := by
  obtain ⟨ρ, hρ, _⟩ := firstSinglePass_exists u v H.hu H.hv H.huv H.h
  exact ⟨ρ, firstSinglePass_three_le u v ρ H.hu H.hv H.h hρ, hρ⟩

theorem mask_unvisited {u v : Nat} (H : Hyp u v) (x : Cell) (hx : returnMask u v x) (k : Nat) (hk : k ≤ 2) :
    vis u k x = 0 := by
  obtain ⟨ρ, h3, hρ⟩ := cutoffs H
  exact zero_below u v ρ H.hu H.hv H.h hρ k (by omega) x hx

/-- R5: a half-edge with label difference 1 has weight exactly 1. -/
theorem delta_one_weight {u v : Nat} (H : Hyp u v) (q : LatticeHalfEdge) (hq : (labelDifference u v q).val = 1) :
    weight u q = 1 := by
  obtain ⟨ρ, h3, hρ⟩ := cutoffs H
  have z : ∀ k, k ≤ 3 → ind u k q = 0 := by
    intro k hk
    apply ind_of_not
    intro hg
    have := labelDifference_zero_on_gamma u v ρ H.hu H.hv H.h hρ k (by omega) q hg
    rw [this] at hq
    exact absurd hq (by decide)
  have hodd := labelDifference_val u v H.h6 q
  rw [hq] at hodd
  have := z 0 (by omega); have := z 1 (by omega); have := z 2 (by omega); have := z 3 (by omega)
  have := ind_le_one u 4 q; have := ind_le_one u 5 q
  unfold weight at hodd ⊢
  omega

theorem mask_sum (u v : Nat) (x : Cell) :
    (returnMask u v x → entryLabelSum (labelDifference u v) x = 1) ∧
    (¬ returnMask u v x → entryLabelSum (labelDifference u v) x % 2 = 0) := by
  unfold returnMask changeMask entryLabelSum
  generalize labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = a
  generalize labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = b
  have la := a.isLt; have lb := b.isLt
  constructor
  · intro h
    have : a.val ≠ b.val := fun e => h (Fin.ext e)
    omega
  · intro h
    have : a = b := Classical.byContradiction h
    subst this
    omega

theorem row_delta {u v : Nat} (H : Hyp u v) (i : Int) :
    entryLabelSum (labelDifference u v) (i, 0) = (labelDifference u v ⟨(i, 0), .north⟩).val ∧
    entryLabelSum (labelDifference u v) (i, 0) =
      (labelDifference u v ⟨(i, 0), .east⟩).val + (labelDifference u v ⟨(i, 0), .west⟩).val := by
  have adm := labelDifference_admissible u v H.hu H.hv H.h
  have e1 := entryLabelSum_eq_north_add_south _ _ (i, 0) adm.arc_constant
  have e2 := entryLabelSum_eq_east_add_west _ _ (i, 0) adm.arc_constant
  have hs : (labelDifference u v ⟨(i, 0), .south⟩).val = 0 := by
    show (labelDifference u v (axisHalfEdge i)).val = 0
    rw [delta_axis H i]; rfl
  omega

/-- Off the mask, the north, east and west weights of a row-zero cell are even. -/
theorem off_mask_even {u v : Nat} (H : Hyp u v) (i : Int) (hx : ¬ returnMask u v (i, 0)) :
    weight u ⟨(i, 0), .north⟩ % 2 = 0 ∧ weight u ⟨(i, 0), .east⟩ % 2 = 0 ∧
      weight u ⟨(i, 0), .west⟩ % 2 = 0 := by
  obtain ⟨e1, e2⟩ := row_delta H i
  have m := (mask_sum u v (i, 0)).2 hx
  have vN := labelDifference_val u v H.h6 ⟨(i, 0), .north⟩
  have vE := labelDifference_val u v H.h6 ⟨(i, 0), .east⟩
  have vW := labelDifference_val u v H.h6 ⟨(i, 0), .west⟩
  have lN := (labelDifference u v ⟨(i, 0), .north⟩).isLt
  have lE := (labelDifference u v ⟨(i, 0), .east⟩).isLt
  have lW := (labelDifference u v ⟨(i, 0), .west⟩).isLt
  omega

theorem mask_south_low {u v : Nat} (H : Hyp u v) (x : Int) (hx : returnMask u v (x, 0)) (k : Nat) (hk : k ≤ 2) :
    ind u k (axisHalfEdge x) = 0 := by
  have := mask_unvisited H _ hx k hk
  have b : ind u k ⟨(x, 0), .north⟩ + ind u k (axisHalfEdge x) = vis u k (x, 0) := ind_ns u k (x, 0)
  omega

/-- R8: a row-zero mask cell has N = 1, S ∈ {0, 2} and {E, W} = {1, S}. -/
theorem mask_row {u v : Nat} (H : Hyp u v) (i : Int) (hx : returnMask u v (i, 0)) :
    weight u ⟨(i, 0), .north⟩ = 1 ∧ (weight u (axisHalfEdge i) = 0 ∨ weight u (axisHalfEdge i) = 2) ∧
      ((weight u ⟨(i, 0), .east⟩ = 1 ∧ weight u ⟨(i, 0), .west⟩ = weight u (axisHalfEdge i)) ∨
       (weight u ⟨(i, 0), .west⟩ = 1 ∧ weight u ⟨(i, 0), .east⟩ = weight u (axisHalfEdge i))) := by
  obtain ⟨e1, e2⟩ := row_delta H i
  have m := (mask_sum u v (i, 0)).1 hx
  have hN : (labelDifference u v ⟨(i, 0), .north⟩).val = 1 := by omega
  have wN := delta_one_weight H _ hN
  have hSe := south_even H i
  have hS3 : weight u (axisHalfEdge i) ≤ 3 := by
    have := mask_south_low H i hx 0 (by omega)
    have := mask_south_low H i hx 1 (by omega)
    have := mask_south_low H i hx 2 (by omega)
    have := ind_le_one u 3 (axisHalfEdge i)
    have := ind_le_one u 4 (axisHalfEdge i)
    have := ind_le_one u 5 (axisHalfEdge i)
    unfold weight; omega
  have ns : weight u ⟨(i, 0), .north⟩ + weight u (axisHalfEdge i) = visits u (i, 0) := weight_ns u (i, 0)
  have ew := weight_ew u (i, 0)
  have vE := labelDifference_val u v H.h6 ⟨(i, 0), .east⟩
  have vW := labelDifference_val u v H.h6 ⟨(i, 0), .west⟩
  have lE := (labelDifference u v ⟨(i, 0), .east⟩).isLt
  have lW := (labelDifference u v ⟨(i, 0), .west⟩).isLt
  refine ⟨wN, by omega, ?_⟩
  by_cases hE : (labelDifference u v ⟨(i, 0), .east⟩).val = 1
  · have := delta_one_weight H _ hE
    left
    refine ⟨this, ?_⟩
    omega
  · have hW : (labelDifference u v ⟨(i, 0), .west⟩).val = 1 := by omega
    have := delta_one_weight H _ hW
    right
    refine ⟨this, ?_⟩
    omega

/-- The origin cell is off the mask. -/
theorem origin_off {u v : Nat} (H : Hyp u v) : ¬ returnMask u v (0, 0) := by
  intro hx
  have := mask_unvisited H _ hx 0 (by omega)
  have a := ind_axis_zero u 0
  have b : ind u 0 ⟨(0, 0), .north⟩ + ind u 0 (axisHalfEdge 0) = vis u 0 (0, 0) := ind_ns u 0 (0, 0)
  omega

/-- At most one row-zero mask column has S = 2. -/
theorem mask_two_unique {u v : Nat} (H : Hyp u v) (i j : Int) (hi : returnMask u v (i, 0))
    (hj : returnMask u v (j, 0)) (si : weight u (axisHalfEdge i) = 2) (sj : weight u (axisHalfEdge j) = 2) :
    i = j := by
  apply Classical.byContradiction
  intro hij
  have i0 : i ≠ 0 := by rintro rfl; exact origin_off H hi
  have j0 : j ≠ 0 := by rintro rfl; exact origin_off H hj
  have pair : ∀ k, ind u k (axisHalfEdge i) + ind u k (axisHalfEdge j) ≤ 1 := by
    intro k
    obtain ⟨a, _, hiff⟩ := lap_crossings u k
    by_cases gi : OnGamma (lapIter (u + k) Parity.blank) (axisHalfEdge i)
    · have : ¬ OnGamma (lapIter (u + k) Parity.blank) (axisHalfEdge j) := by
        intro gj
        rcases (hiff i).mp gi with h | h
        · exact i0 h
        rcases (hiff j).mp gj with h' | h'
        · exact j0 h'
        exact hij (h.trans h'.symm)
      rw [ind_of_not this]
      have := ind_le_one u k (axisHalfEdge i)
      omega
    · rw [ind_of_not gi]
      have := ind_le_one u k (axisHalfEdge j)
      omega
  have := mask_south_low H i hi 0 (by omega)
  have := mask_south_low H i hi 1 (by omega)
  have := mask_south_low H i hi 2 (by omega)
  have := mask_south_low H j hj 0 (by omega)
  have := mask_south_low H j hj 1 (by omega)
  have := mask_south_low H j hj 2 (by omega)
  have := pair 3; have := pair 4; have := pair 5
  unfold weight at si sj
  omega

/-- The mark of a column: ⌊W/2⌋ mod 2 of its west weight. -/
noncomputable def mark (u : Nat) (i : Int) : Nat := (weight u ⟨(i, 0), .west⟩ / 2) % 2

theorem east_eq_west_succ (u : Nat) (i : Int) :
    weight u ⟨(i, 0), .east⟩ = weight u ⟨(i + 1, 0), .west⟩ :=
  (weight_cross u ⟨(i, 0), .east⟩).symm

theorem mark_step {u v : Nat} (H : Hyp u v) (i : Int)
    (hn : ¬ (returnMask u v (i, 0) ∧ weight u (axisHalfEdge i) = 2)) : mark u (i + 1) = mark u i := by
  unfold mark
  rw [← east_eq_west_succ]
  by_cases hx : returnMask u v (i, 0)
  · have hs : weight u (axisHalfEdge i) ≠ 2 := fun h => hn ⟨hx, h⟩
    obtain ⟨_, hS, hEW⟩ := mask_row H i hx
    have hS0 : weight u (axisHalfEdge i) = 0 := by omega
    rcases hEW with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · obtain ⟨_, hE, hW⟩ := off_mask_even H i hx
    have d := visits_mod_four u v H.hu H.hv H.h6 H.h (i, 0) hx
    have ew := weight_ew u (i, 0)
    omega

theorem mark_jump {u v : Nat} (H : Hyp u v) (i : Int) (hx : returnMask u v (i, 0))
    (hs : weight u (axisHalfEdge i) = 2) : mark u (i + 1) ≠ mark u i := by
  unfold mark
  rw [← east_eq_west_succ]
  obtain ⟨_, _, hEW⟩ := mask_row H i hx
  rcases hEW with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- Finite support: far from the origin the row-zero west weights vanish. -/
theorem tails {u v : Nat} (H : Hyp u v) :
    ∃ B : Nat, ∀ i : Int, ((B : Int) ≤ i ∨ i ≤ -(B : Int)) → weight u ⟨(i, 0), .west⟩ = 0 := by
  obtain ⟨L, hL⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list L (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list L (fun c => -c.1)
  refine ⟨B1 + B2, fun i hi => ?_⟩
  have hnot : visitedIter v Parity.blank emptyVisited (i, 0) = false := by
    cases hv : visitedIter v Parity.blank emptyVisited (i, 0) with
    | false => rfl
    | true =>
      have hm := (hL (i, 0)).mp hv
      have a : i < (B1 : Int) := h1 _ hm
      have b : -i < (B2 : Int) := h2 _ hm
      omega
  have hz := (blank_unvisited_counters_zero v (i, 0) hnot .west).1
  have c := countersIter_six u ⟨(i, 0), .west⟩
  rw [← H.h6] at c
  omega

theorem up_zero (f : Int → Nat) (B : Nat) (hB : ∀ i : Int, (B : Int) ≤ i → f i = 0) (J : Int)
    (hstep : ∀ i, J ≤ i → f (i + 1) = f i) : ∀ i, J ≤ i → f i = 0 := by
  have key : ∀ n : Nat, ∀ i, J ≤ i → f (i + n) = f i := by
    intro n
    induction n with
    | zero => intro i _; rw [show i + ((0 : Nat) : Int) = i by omega]
    | succ n ih =>
      intro i hi
      rw [show i + ((n + 1 : Nat) : Int) = (i + n) + 1 by omega, hstep _ (by omega), ih i hi]
  intro i hi
  rw [← key (B - i).toNat i hi]
  exact hB _ (by omega)

theorem down_zero (f : Int → Nat) (B : Nat) (hB : ∀ i : Int, i ≤ -(B : Int) → f i = 0) (J : Int)
    (hstep : ∀ i, i < J → f (i + 1) = f i) : ∀ i, i ≤ J → f i = 0 := by
  have key : ∀ n : Nat, ∀ i, i ≤ J → f (i - n) = f i := by
    intro n
    induction n with
    | zero => intro i _; rw [show i - ((0 : Nat) : Int) = i by omega]
    | succ n ih =>
      intro i hi
      have h1 := hstep (i - ((n + 1 : Nat) : Int)) (by omega)
      rw [show i - ((n + 1 : Nat) : Int) + 1 = i - (n : Int) by omega, ih i hi] at h1
      exact h1.symm
  intro i hi
  rw [← key (i + B).toNat i hi]
  exact hB _ (by omega)

/-- R9: no row-zero mask column has S = 2. -/
theorem no_mask_two {u v : Nat} (H : Hyp u v) (i : Int) :
    ¬ (returnMask u v (i, 0) ∧ weight u (axisHalfEdge i) = 2) := by
  rintro ⟨hx, hs⟩
  obtain ⟨B, hB⟩ := tails H
  have other : ∀ j, j ≠ i → mark u (j + 1) = mark u j := by
    intro j hj
    apply mark_step H j
    rintro ⟨hx', hs'⟩
    exact hj (mask_two_unique H j i hx' hx hs' hs)
  have r := up_zero (mark u) B (fun j hj => by unfold mark; rw [hB j (Or.inl hj)]) (i + 1)
    (fun j hj => other j (by omega)) (i + 1) (Int.le_refl _)
  have l := down_zero (mark u) B (fun j hj => by unfold mark; rw [hB j (Or.inr hj)]) i
    (fun j hj => other j (by omega)) i (Int.le_refl _)
  exact mark_jump H i hx hs (r.trans l.symm)

theorem mark_zero {u v : Nat} (H : Hyp u v) (i : Int) : mark u i = 0 := by
  obtain ⟨B, hB⟩ := tails H
  exact up_zero (mark u) B (fun j hj => by unfold mark; rw [hB j (Or.inl hj)]) i
    (fun j _ => mark_step H j (no_mask_two H j)) i (Int.le_refl _)

/-- (5) off the mask: E and W are 0 or 4. -/
theorem off_mask_EW {u v : Nat} (H : Hyp u v) (i : Int) (hx : ¬ returnMask u v (i, 0)) :
    (weight u ⟨(i, 0), .east⟩ = 0 ∨ weight u ⟨(i, 0), .east⟩ = 4) ∧
      (weight u ⟨(i, 0), .west⟩ = 0 ∨ weight u ⟨(i, 0), .west⟩ = 4) := by
  obtain ⟨_, hE, hW⟩ := off_mask_even H i hx
  have m0 := mark_zero H i
  have m1 := mark_zero H (i + 1)
  unfold mark at m0 m1
  rw [← east_eq_west_succ] at m1
  have := weight_le_six u ⟨(i, 0), .east⟩
  have := weight_le_six u ⟨(i, 0), .west⟩
  omega

/-- (5) on the mask: S = 0 and E, W ≤ 1. -/
theorem mask_EW {u v : Nat} (H : Hyp u v) (i : Int) (hx : returnMask u v (i, 0)) :
    weight u (axisHalfEdge i) = 0 ∧ weight u ⟨(i, 0), .east⟩ ≤ 1 ∧ weight u ⟨(i, 0), .west⟩ ≤ 1 := by
  obtain ⟨_, hS, hEW⟩ := mask_row H i hx
  have n2 := no_mask_two H i
  have hS0 : weight u (axisHalfEdge i) = 0 := by
    rcases hS with h | h
    · exact h
    · exact (n2 ⟨hx, h⟩).elim
  rcases hEW with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- R11 (a): at a nonzero even column the east and west weights are at most 1. -/
theorem even_col {u v : Nat} (H : Hyp u v) (i : Int) (hi : i % 2 = 0) (h0 : i ≠ 0) :
    weight u ⟨(i, 0), .east⟩ ≤ 1 ∧ weight u ⟨(i, 0), .west⟩ ≤ 1 := by
  by_cases hx : returnMask u v (i, 0)
  · obtain ⟨_, a, b⟩ := mask_EW H i hx
    exact ⟨a, b⟩
  · have hS := south_even_zero u i hi h0
    obtain ⟨hE, hW⟩ := off_mask_EW H i hx
    have d := visits_mod_four u v H.hu H.hv H.h6 H.h (i, 0) hx
    have ns : weight u ⟨(i, 0), .north⟩ + weight u (axisHalfEdge i) = visits u (i, 0) := weight_ns u (i, 0)
    have ew := weight_ew u (i, 0)
    have n6 := weight_le_six u ⟨(i, 0), .north⟩
    rcases hE with hE | hE <;> rcases hW with hW | hW
    · omega
    · exact (corner_impossible u (i, 0) .north .east ⟨by decide, by decide⟩ (by omega) hS hE).elim
    · exact (corner_impossible u (i, 0) .north .west ⟨by decide, by decide⟩ (by omega) hS hW).elim
    · omega

/-- R11 (b): at the origin E = W = 4. -/
theorem origin_EW {u v : Nat} (H : Hyp u v) :
    weight u ⟨(0, 0), .east⟩ = 4 ∧ weight u ⟨(0, 0), .west⟩ = 4 := by
  have hx := origin_off H
  obtain ⟨hE, hW⟩ := off_mask_EW H 0 hx
  have hS := south_zero_six u
  have ns : weight u ⟨(0, 0), .north⟩ + weight u (axisHalfEdge 0) = visits u (0, 0) := weight_ns u (0, 0)
  have ew := weight_ew u (0, 0)
  omega

/-- R11 (c) at column 1: S₁ ≤ 2. -/
theorem south_one {u v : Nat} (H : Hyp u v) : weight u (axisHalfEdge 1) ≤ 2 := by
  have e0 : weight u ⟨((0 : Int), 0), .east⟩ = weight u ⟨((1 : Int), 0), .west⟩ := east_eq_west_succ u 0
  have e1 : weight u ⟨((1 : Int), 0), .east⟩ = weight u ⟨((2 : Int), 0), .west⟩ := east_eq_west_succ u 1
  have o := (origin_EW H).1
  have w2 := (even_col H 2 (by decide) (by decide)).2
  have hx : ¬ returnMask u v (1, 0) := by
    intro hx
    have := (mask_EW H 1 hx).2.2
    omega
  obtain ⟨hE, _⟩ := off_mask_EW H 1 hx
  have hSe := south_even H 1
  have ns : weight u ⟨((1 : Int), 0), .north⟩ + weight u (axisHalfEdge 1) = visits u (1, 0) :=
    weight_ns u (1, 0)
  have ew := weight_ew u (1, 0)
  apply Classical.byContradiction
  intro hc
  have hE0 : weight u ⟨((1 : Int), 0), .east⟩ = 0 := by omega
  have hN : weight u ⟨((1 : Int), 0), .north⟩ = 0 := by omega
  exact corner_impossible u (1, 0) .west .north ⟨by decide, by decide⟩ (by omega) hE0 hN

/-- R11 (c) at column −1: S₋₁ ≤ 2. -/
theorem south_neg_one {u v : Nat} (H : Hyp u v) : weight u (axisHalfEdge (-1)) ≤ 2 := by
  have e0 : weight u ⟨((-1 : Int), 0), .east⟩ = weight u ⟨((0 : Int), 0), .west⟩ := east_eq_west_succ u (-1)
  have e1 : weight u ⟨((-2 : Int), 0), .east⟩ = weight u ⟨((-1 : Int), 0), .west⟩ := east_eq_west_succ u (-2)
  have o := (origin_EW H).2
  have w2 := (even_col H (-2) (by decide) (by decide)).1
  have hx : ¬ returnMask u v (-1, 0) := by
    intro hx
    have := (mask_EW H (-1) hx).2.1
    omega
  obtain ⟨_, hW⟩ := off_mask_EW H (-1) hx
  have hSe := south_even H (-1)
  have ns : weight u ⟨((-1 : Int), 0), .north⟩ + weight u (axisHalfEdge (-1)) = visits u (-1, 0) :=
    weight_ns u (-1, 0)
  have ew := weight_ew u (-1, 0)
  apply Classical.byContradiction
  intro hc
  have hW0 : weight u ⟨((-1 : Int), 0), .west⟩ = 0 := by omega
  have hN : weight u ⟨((-1 : Int), 0), .north⟩ = 0 := by omega
  exact corner_impossible u (-1, 0) .east .north ⟨by decide, by decide⟩ (by omega) hW0 hN

/-- R11 (d): an odd column other than ±1 has S = 0. -/
theorem odd_far {u v : Nat} (H : Hyp u v) (i : Int) (hi : i % 2 = 1) (h1 : i ≠ 1) (hm1 : i ≠ -1) :
    weight u (axisHalfEdge i) = 0 := by
  have eR : weight u ⟨(i, 0), .east⟩ = weight u ⟨(i + 1, 0), .west⟩ := east_eq_west_succ u i
  have eL : weight u ⟨(i - 1, 0), .east⟩ = weight u ⟨(i - 1 + 1, 0), .west⟩ := east_eq_west_succ u (i - 1)
  have eL' : weight u ⟨(i - 1 + 1, 0), .west⟩ = weight u ⟨(i, 0), .west⟩ := by
    rw [show i - 1 + 1 = i by omega]
  have aR := (even_col H (i + 1) (by omega) (by omega)).2
  have aL := (even_col H (i - 1) (by omega) (by omega)).1
  by_cases hx : returnMask u v (i, 0)
  · exact (mask_EW H i hx).1
  · obtain ⟨hE, hW⟩ := off_mask_EW H i hx
    have ns : weight u ⟨(i, 0), .north⟩ + weight u (axisHalfEdge i) = visits u (i, 0) := weight_ns u (i, 0)
    have ew := weight_ew u (i, 0)
    omega

/-- R12, per lap: the second crossing of each lap is at column −1 or 1. -/
theorem lap_pair {u v : Nat} (H : Hyp u v) (k : Nat) (hk : k ≤ 5) :
    ind u k (axisHalfEdge (-1)) + ind u k (axisHalfEdge 1) = 1 := by
  obtain ⟨a, ha, hiff⟩ := lap_crossings u k
  have ga : ind u k (axisHalfEdge a) = 1 := ind_of ((hiff a).mpr (Or.inr rfl))
  have hA : a = 1 ∨ a = -1 := by
    apply Classical.byContradiction
    intro hc
    have := odd_far H a ha (by omega) (by omega)
    have := ind_le_weight u k (axisHalfEdge a) hk
    omega
  rcases hA with rfl | rfl
  · rw [ind_of ((hiff 1).mpr (Or.inr rfl)),
      ind_of_not (fun g => by rcases (hiff (-1)).mp g with h | h <;> omega)]
  · rw [ind_of ((hiff (-1)).mpr (Or.inr rfl)),
      ind_of_not (fun g => by rcases (hiff 1).mp g with h | h <;> omega)]

/-- The contradiction 6 = S₋₁ + S₁ ≤ 4. -/
theorem six_lap_false {u v : Nat} (H : Hyp u v) : False := by
  have p0 := lap_pair H 0 (by omega)
  have p1 := lap_pair H 1 (by omega)
  have p2 := lap_pair H 2 (by omega)
  have p3 := lap_pair H 3 (by omega)
  have p4 := lap_pair H 4 (by omega)
  have p5 := lap_pair H 5 (by omega)
  have s1 := south_one H
  have sm1 := south_neg_one H
  unfold weight at s1 sm1
  omega

end TurmiteLean.Highways.PlateauSixLap
