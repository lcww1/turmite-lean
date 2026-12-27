import TurmiteLean.Highways.PlateauEighteenLap.MarkedSpacing

/-!
# The neighbour profiles of a hypothetical pair at separation eighteen

**What is counted.** `u` and `v` are odd stages with v = u + 18 and equal blank return data. Every weight and every tally
covers the half-open interval [u, v): the lap at v is not counted, and rotors are read before the lap in question.
`OriginCounts u v w e dL dR`, `WestCounts u v r s H T` and `EastCounts u v r s H T` are the definitions of
`PlateauSixteenLap.Arithmetic`. The labels are physical sides and rotors: w and e are the west and east weights of
O = (0, 0), dL and dR the double visits to O in the blocks `left` and `right`. At (-1, 0) and (1, 0) the entries are the
outward weight r, the south weight s, and the single visits H and double visits T in the marked block, which is `left` at
(-1, 0) and `right` at (1, 0). Primes refer to (1, 0). Q is the north weight of a column of row zero, and W = w + e.

**Results.**
* `eighteen_lap_origin_splits`: five possible origin counts. A large column has Q ≥ 7, so 14 ≤ W ≤ 27, both weights are
  multiples of four, and the double counts are not negative. The neighbours are not used beyond the general bounds.
* `eighteen_lap_origin_sum`: W = 20.
* `eighteen_lap_cases`: the origin weights are 12 and 8 in one of the two orders. The neighbour on the side of weight 8 has
  the profile (0, 4, 4, 0), and the one on the side of weight 12 has (0, 6, 6, 0) or (4, 10, 6, 1).
* `eighteen_lap_north_le_eight`: every column of row zero has north weight at most eight.

**The reduction.** Q ≤ 10 at every column. At (-2, 0) and (2, 0) the north weight is the sum of the horizontal weights. A
horizontal weight of 8 or more would leave at least 3 for the other side, so r and r' lie in {0, 4}. A value 4 makes the
adjacent even column large.
* If r = r' = 4, both rays have an extreme large column. The odd columns outside these two and the two neighbours of O have
  disjoint south uses, so s + s' + 4 ≤ 18.
* Otherwise the marked spacing bounds 4T and 4T' separately by r + r' ≤ 4, and 2T ≤ r, 2T' ≤ r' leave at most one mark.
Together with H + H' ≤ 11 this excludes W = 24 and leaves the listed profiles at W = 20.

**Conditional scope.** All results are necessary conditions on a hypothetical pair. It is not shown that such a pair exists,
nor that one does not exist, nor that any of the listed alternatives occurs. Both orientations are listed, and no symmetry
of the history is assumed. No conclusion for a smaller separation is used. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## The three cells off the return mask -/

private theorem origin_off (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl

private theorem west_off (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    ¬ returnMask u v (-1,0) := fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl

private theorem east_off (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) :
    ¬ returnMask u v (1,0) := fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl

/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (x : Cell)
    (hx : ¬ returnMask u v x) : lapIter v Parity.blank x = lapIter u Parity.blank x := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

/-! ## The constraints at one neighbour -/

/-- The constraints at a neighbour: a is the weight of the side of O towards it, r the outward weight, s the south weight,
H and T the single and double visits in the marked block, and d the double visits to O in the opposite block. -/
private def SideArith (a d r s H T : Nat) : Prop :=
  2 * H + 4 * T = a + r ∧ s = H + r ∧ 2 * T ≤ r ∧ T ≤ d

private theorem west_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    SideArith (edgeWeight u v ⟨(0,0),Side.west⟩) (lapTally u (blockDouble (0,0) .right) (v-u))
      (edgeWeight u v ⟨(-1,0),Side.west⟩) (edgeWeight u v ⟨(-1,0),Side.south⟩)
      (lapTally u (blockSingle (-1,0) .left) (v-u)) (lapTally u (blockDouble (-1,0) .left) (v-u)) := by
  have hle := Nat.le_of_lt huv
  have c := west_neighbour_counts u v hle (symbol_eq u v hu hv h _ (west_off u v hu hv h))
  have t := blockVisit_tally_split u (v-u) (-1,0) .left
  refine ⟨?_, ?_, west_paired_outward_bound u v hu hv huv h, (west_orientation_bounds u v hle).2.1⟩
  · omega
  · omega

private theorem east_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    SideArith (edgeWeight u v ⟨(0,0),Side.east⟩) (lapTally u (blockDouble (0,0) .left) (v-u))
      (edgeWeight u v ⟨(1,0),Side.east⟩) (edgeWeight u v ⟨(1,0),Side.south⟩)
      (lapTally u (blockSingle (1,0) .right) (v-u)) (lapTally u (blockDouble (1,0) .right) (v-u)) := by
  have hle := Nat.le_of_lt huv
  have c := east_neighbour_counts u v hle (symbol_eq u v hu hv h _ (east_off u v hu hv h))
  have t := blockVisit_tally_split u (v-u) (1,0) .right
  refine ⟨?_, ?_, east_paired_outward_bound u v hu hv huv h, (east_orientation_bounds u v hle).2.1⟩
  · omega
  · omega

/-- At separation 18 the marked single visits of the two neighbours are at most eleven together, by a large column. -/
private theorem singles_le_eleven (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    lapTally u (blockSingle (-1,0) .left) (v-u) + lapTally u (blockSingle (1,0) .right) (v-u) ≤ 11 := by
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have m := north_plus_singles_le u v hu hv huv h i
  omega

/-! ## Four disjoint south columns -/

/-- On each lap exactly one odd column of row zero has a south use. -/
private theorem lap_south (u k : Nat) : ∃ a : Int, ∀ j : Int, j % 2 = 1 → j ≠ a → ind u k ⟨(j,0),Side.south⟩ = 0 := by
  obtain ⟨a, -, hiff⟩ := lap_crossings u k
  refine ⟨a, fun j hj hne => (ind_zero_iff u k _).mpr fun g => ?_⟩
  rcases (hiff j).mp g with h0 | h1
  · omega
  · exact hne h1

/-- Four odd columns, two of them the neighbours of the origin and one further out on each ray, share at most one south use
per lap. -/
private theorem four_souths (u : Nat) (y z : Int) (hy : y % 2 = 1) (hz : z % 2 = 1) (hy3 : y ≤ -3) (hz3 : 3 ≤ z) : ∀ n,
    indSum u ⟨(-1,0),Side.south⟩ n + indSum u ⟨(1,0),Side.south⟩ n +
      indSum u ⟨(y,0),Side.south⟩ n + indSum u ⟨(z,0),Side.south⟩ n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := four_souths u y z hy hz hy3 hz3 n
    obtain ⟨a, h0⟩ := lap_south u n
    have la := ind_le_one u n ⟨(-1,0),Side.south⟩
    have lb := ind_le_one u n ⟨(1,0),Side.south⟩
    have lc := ind_le_one u n ⟨(y,0),Side.south⟩
    have ld := ind_le_one u n ⟨(z,0),Side.south⟩
    have hm := h0 (-1) (by decide)
    have hp := h0 1 (by decide)
    have hq := h0 y hy
    have hr := h0 z hz
    have step : ind u n ⟨(-1,0),Side.south⟩ + ind u n ⟨(1,0),Side.south⟩ +
        ind u n ⟨(y,0),Side.south⟩ + ind u n ⟨(z,0),Side.south⟩ ≤ 1 := by
      clear ih h0
      by_cases ea : (-1 : Int) = a
      · have := hp (by omega)
        have := hq (by omega)
        have := hr (by omega)
        omega
      · have := hm ea
        by_cases eb : (1 : Int) = a
        · have := hq (by omega)
          have := hr (by omega)
          omega
        · have := hp eb
          by_cases ec : y = a
          · have := hr (by omega)
            omega
          · have := hq ec
            omega
    show indSum u ⟨(-1,0),Side.south⟩ n + ind u n ⟨(-1,0),Side.south⟩ +
      (indSum u ⟨(1,0),Side.south⟩ n + ind u n ⟨(1,0),Side.south⟩) +
      (indSum u ⟨(y,0),Side.south⟩ n + ind u n ⟨(y,0),Side.south⟩) +
      (indSum u ⟨(z,0),Side.south⟩ n + ind u n ⟨(z,0),Side.south⟩) ≤ n + 1
    clear hm hp hq hr la lb lc ld h0
    omega

/-- A nonempty set of integers that is bounded above has a greatest member. -/
private theorem greatest_exists (P : Int → Prop) (B : Int) (hB : ∀ i, P i → i ≤ B) (i₀ : Int) (h₀ : P i₀) :
    ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
  have key : ∀ (n : Nat) (j : Int), P j → B - j ≤ (n : Int) → ∃ b, P b ∧ ∀ i, P i → i ≤ b := by
    intro n
    induction n with
    | zero => intro j hj hn; exact ⟨j, hj, fun i hi => by have := hB i hi; omega⟩
    | succ n ih =>
      intro j hj hn
      by_cases hex : ∃ i, P i ∧ j < i
      · obtain ⟨i, hi, hlt⟩ := hex
        exact ih i hi (by omega)
      · exact ⟨j, hj, fun i hi => Int.not_lt.mp fun hlt => hex ⟨i, hi, hlt⟩⟩
  exact key (B - i₀).toNat i₀ h₀ (by omega)

/-- Large columns lie in a bounded interval: a large cell has been visited by the return `v`. -/
private theorem large_bounded (u v : Nat) (huv : u < v) :
    ∃ B : Nat, ∀ i : Int, LargeColumn u v i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := hm.2.2
  cases hvis : visitedIter v Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero v (i,0) hvis .north).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.north⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- **Both rays.** If (-2, 0) and (2, 0) are large, the south weights of the two neighbours of the origin and four further
uses fit in the window: the odd columns outside the least and the greatest large column have at least two south uses each. -/
private theorem both_rays_south_bound (hW : LargeColumn u v (-2)) (hE : LargeColumn u v 2) :
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ + 4 ≤ v-u := by
  have hle := Nat.le_of_lt huv
  obtain ⟨B, hB⟩ := large_bounded u v huv
  obtain ⟨b, hb, hmax⟩ := greatest_exists (LargeColumn u v) B (fun i hi => (hB i hi).2) 2 hE
  obtain ⟨a, ha, hmax'⟩ := greatest_exists (fun i => LargeColumn u v (-i)) B
    (fun i hi => by have := (hB _ hi).1; omega) 2 hW
  have hmin : ∀ j : Int, LargeColumn u v j → -a ≤ j := fun j hj => by
    have := hmax' (-j) (by simpa using hj)
    omega
  have b2 := hmax 2 hE
  have a2 := hmin (-2) hW
  have eb := hb.2.1
  have ea := ha.2.1
  have sR := (outer_south_crossing u v hu hv huv h b (b+1) ⟨hb, Or.inr ⟨b2, rfl, hmax⟩⟩).1
  have sL := (outer_south_crossing u v hu hv huv h (-a) (-a-1) ⟨ha, Or.inl ⟨a2, rfl, hmin⟩⟩).1
  have hsum := four_souths u (-a-1) (b+1) (by omega) (by omega) (by omega) (by omega) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hsum
  clear hmax hmax' hmin hB
  omega

/-! ## The outward weights -/

/-- At a nonzero even column of north weight at most ten, a horizontal weight that is a multiple of four is 0 or 4, and in
the second case the column is large. The north weight is the sum of the horizontal weights, as there is no south use. -/
private theorem even_column_small (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0)
    (hQ : edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 10) :
    (4 ∣ edgeWeight u v ⟨(i,0),Side.east⟩ →
      edgeWeight u v ⟨(i,0),Side.east⟩ = 0 ∨ (edgeWeight u v ⟨(i,0),Side.east⟩ = 4 ∧ LargeColumn u v i)) ∧
    (4 ∣ edgeWeight u v ⟨(i,0),Side.west⟩ →
      edgeWeight u v ⟨(i,0),Side.west⟩ = 0 ∨ (edgeWeight u v ⟨(i,0),Side.west⟩ = 4 ∧ LargeColumn u v i)) := by
  have hle := Nat.le_of_lt huv
  have hsum : edgeWeight u v ⟨(i,0),Side.east⟩ + edgeWeight u v ⟨(i,0),Side.west⟩ =
      edgeWeight u v ⟨(i,0),Side.north⟩ := by
    have su := (even_col_data u i hi hne).1
    have sv := (even_col_data v i hi hne).1
    have aN := countAt_add_edgeWeight hle ⟨(i,0),Side.north⟩
    have aE := countAt_add_edgeWeight hle ⟨(i,0),Side.east⟩
    have aW := countAt_add_edgeWeight hle ⟨(i,0),Side.west⟩
    omega
  rcases even_column_dichotomy u v hu hv huv h i hi hne with ⟨-, b1, b2⟩ | ⟨h7, b1, b2⟩
  · exact ⟨fun d => Or.inl (by omega), fun d => Or.inl (by omega)⟩
  · exact ⟨fun d => Or.inr ⟨by omega, hne, hi, h7⟩, fun d => Or.inr ⟨by omega, hne, hi, h7⟩⟩

/-- If all north weights are at most ten, the outward weights of the two neighbours are 0 or 4. If both are 4, the south
weights of the neighbours leave at least four laps of the window. -/
private theorem outward_weights (hQ : ∀ i : Int, edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 10) :
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∨ edgeWeight u v ⟨(-1,0),Side.west⟩ = 4) ∧
    (edgeWeight u v ⟨(1,0),Side.east⟩ = 0 ∨ edgeWeight u v ⟨(1,0),Side.east⟩ = 4) ∧
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 → edgeWeight u v ⟨(1,0),Side.east⟩ = 4 →
      edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ + 4 ≤ v-u) := by
  have dW := (off_mask_four_dvd u v hu hv huv h (-1) (west_off u v hu hv h)).2
  have dE := (off_mask_four_dvd u v hu hv huv h 1 (east_off u v hu hv h)).1
  have sW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have sE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  have cW := (even_column_small u v hu hv huv h (-2) (by decide) (by decide) (hQ (-2))).1
  have cE := (even_column_small u v hu hv huv h 2 (by decide) (by decide) (hQ 2)).2
  rw [sW] at cW
  rw [← sE] at cE
  refine ⟨(cW dW).imp id And.left, (cE dE).imp id And.left, fun r4 r4' => ?_⟩
  rcases cW dW with z | ⟨-, lW⟩
  · omega
  · rcases cE dE with z | ⟨-, lE⟩
    · omega
    · exact both_rays_south_bound u v hu hv huv h lW lE

end Window

/-! ## Numerical lemmas -/

private theorem origin_split_arith (w e dL dR : Nat) (dw : 4 ∣ w) (de : 4 ∣ e) (h27 : w + e ≤ 27)
    (h1 : 4 * dR + 36 = 3 * w + e) (h2 : 4 * dL + 36 = w + 3 * e) :
    (w = 12 ∧ e = 8 ∧ dL = 0 ∧ dR = 2) ∨ (w = 8 ∧ e = 12 ∧ dL = 2 ∧ dR = 0) ∨
    (w = 16 ∧ e = 8 ∧ dL = 1 ∧ dR = 5) ∨ (w = 8 ∧ e = 16 ∧ dL = 5 ∧ dR = 1) ∨
    (w = 12 ∧ e = 12 ∧ dL = 3 ∧ dR = 3) := by
  obtain ⟨a, rfl⟩ := dw
  obtain ⟨b, rfl⟩ := de
  have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- W = 24 is impossible. With at most one mark H + H' ≥ 12. If both outward weights are 4, then H + H' ≤ 6, although
there are at most two marks on each side and hence H + H' ≥ 8. -/
private theorem w24_impossible {w e d d' r s H T r' s' H' T' : Nat} (hW : w + e = 24)
    (hX : SideArith w d r s H T) (hY : SideArith e d' r' s' H' T')
    (hr : r = 0 ∨ r = 4) (hr' : r' = 0 ∨ r' = 4) (hs : r = 4 → r' = 4 → s + s' + 4 ≤ 18)
    (hH : H + H' ≤ 11) (m : 4 * T ≤ r + r') (m' : 4 * T' ≤ r + r') : False := by
  obtain ⟨a1, a2, a3, -⟩ := hX
  obtain ⟨b1, b2, b3, -⟩ := hY
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
  · omega
  · omega
  · omega
  · have := hs rfl rfl
    omega

/-- The heavier side (weight 12, unprimed) and the lighter side (weight 8, primed) at W = 20. The lighter side has no mark,
as there is no double visit to the origin in the opposite block. -/
private theorem w20_sides {r s H T r' s' H' T' : Nat} (hX : SideArith 12 2 r s H T) (hY : SideArith 8 0 r' s' H' T')
    (hr : r = 0 ∨ r = 4) (hr' : r' = 0 ∨ r' = 4) (hs : r = 4 → r' = 4 → s + s' + 4 ≤ 18)
    (hH : H + H' ≤ 11) (m : 4 * T ≤ r + r') :
    ((r = 0 ∧ s = 6 ∧ H = 6 ∧ T = 0) ∨ (r = 4 ∧ s = 10 ∧ H = 6 ∧ T = 1)) ∧
      (r' = 0 ∧ s' = 4 ∧ H' = 4 ∧ T' = 0) := by
  obtain ⟨a1, a2, a3, -⟩ := hX
  obtain ⟨b1, b2, -, b4⟩ := hY
  obtain rfl : T' = 0 := Nat.le_zero.mp b4
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
  · exact ⟨Or.inl (by omega), by omega⟩
  · omega
  · exact ⟨Or.inr (by omega), by omega⟩
  · have := hs rfl rfl
    omega

/-! ## Separation eighteen -/

/-- **The five origin splits.** A large column has Q ≥ 7, so W ≤ 27. Both origin weights are multiples of four, and the two
double counts are determined by them. -/
theorem eighteen_lap_origin_splits (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    OriginCounts u v 12 8 0 2 ∨ OriginCounts u v 8 12 2 0 ∨
    OriginCounts u v 16 8 1 5 ∨ OriginCounts u v 8 16 5 1 ∨ OriginCounts u v 12 12 3 3 := by
  have hO := origin_off u v hu hv h
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have b := north_plus_origin_bound u v hu hv huv h i
  obtain ⟨dE, dW⟩ := off_mask_four_dvd u v hu hv huv h 0 hO
  obtain ⟨c1, c2⟩ := origin_double_counts u v (Nat.le_of_lt huv) (symbol_eq u v hu hv h _ hO)
  exact origin_split_arith _ _ _ _ dW dE (by omega) (by omega) (by omega)

/-- The common inputs of the reduction: the outward weights and the south bound for both rays. By the five splits W is 20 or
24. Every column has Q ≤ 10, from 2Q ≤ W if W = 20 and from Q + W + 2 ≤ 36 if W = 24. -/
private theorem reduction_inputs (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∨ edgeWeight u v ⟨(-1,0),Side.west⟩ = 4) ∧
    (edgeWeight u v ⟨(1,0),Side.east⟩ = 0 ∨ edgeWeight u v ⟨(1,0),Side.east⟩ = 4) ∧
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 → edgeWeight u v ⟨(1,0),Side.east⟩ = 4 →
      edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ + 4 ≤ 18) := by
  have hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20 ∨
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 24 := by
    rcases eighteen_lap_origin_splits u v hu hv huv h18 h with
      ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b] <;> decide
  have hQ : ∀ i : Int, edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 10 := fun i => by
    have b := north_plus_origin_bound u v hu hv huv h i
    have n := north_weight_le_half_origin u v hu hv huv h i
    omega
  have hD : v - u = 18 := by omega
  have k := outward_weights u v hu hv huv h hQ
  rwa [hD] at k

/-- **The origin sum.** The three splits of sum 24 are impossible. -/
theorem eighteen_lap_origin_sum (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20 := by
  obtain ⟨hr, hr', hs⟩ := reduction_inputs u v hu hv huv h18 h
  have no24 : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ≠ 24 := fun hW =>
    w24_impossible hW (west_side u v hu hv huv h) (east_side u v hu hv huv h) hr hr' hs
      (singles_le_eleven u v hu hv huv h18 h) (west_marked_spacing u v hu hv huv h) (east_marked_spacing u v hu hv huv h)
  rcases eighteen_lap_origin_splits u v hu hv huv h18 h with
    ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
  · rw [a, b]
  · rw [a, b]
  · exact absurd (by rw [a, b]) no24
  · exact absurd (by rw [a, b]) no24
  · exact absurd (by rw [a, b]) no24

/-- **The profiles.** The first alternative has the heavier origin side west, the second east. The neighbour on the heavier
side has six marked single visits, and either no outward use and no mark or outward weight 4 and one mark. -/
theorem eighteen_lap_cases (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v) :
    (OriginCounts u v 12 8 0 2 ∧
      (WestCounts u v 0 6 6 0 ∨ WestCounts u v 4 10 6 1) ∧ EastCounts u v 0 4 4 0) ∨
    (OriginCounts u v 8 12 2 0 ∧ WestCounts u v 0 4 4 0 ∧
      (EastCounts u v 0 6 6 0 ∨ EastCounts u v 4 10 6 1)) := by
  have hW := eighteen_lap_origin_sum u v hu hv huv h18 h
  obtain ⟨hr, hr', hs⟩ := reduction_inputs u v hu hv huv h18 h
  have hX := west_side u v hu hv huv h
  have hY := east_side u v hu hv huv h
  have hH := singles_le_eleven u v hu hv huv h18 h
  rcases eighteen_lap_origin_splits u v hu hv huv h18 h with
    hO | hO | ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
  · obtain ⟨a, b, dL, dR⟩ := id hO
    rw [a, dR] at hX
    rw [b, dL] at hY
    exact Or.inl ⟨hO, w20_sides hX hY hr hr' hs hH (west_marked_spacing u v hu hv huv h)⟩
  · obtain ⟨a, b, dL, dR⟩ := id hO
    rw [a, dR] at hX
    rw [b, dL] at hY
    have k := w20_sides hY hX hr' hr (fun p q => by rw [Nat.add_comm (edgeWeight u v ⟨(1,0),Side.south⟩)]; exact hs q p)
      (by rw [Nat.add_comm]; exact hH) (by rw [Nat.add_comm]; exact east_marked_spacing u v hu hv huv h)
    exact Or.inr ⟨hO, k.2, k.1⟩
  · rw [a, b] at hW; exact absurd hW (by decide)
  · rw [a, b] at hW; exact absurd hW (by decide)
  · rw [a, b] at hW; exact absurd hW (by decide)

/-- **North weights.** In every alternative the two neighbours have ten marked single visits together, so every column of row
zero has north weight at most eight. -/
theorem eighteen_lap_north_le_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (i : Int) : edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 8 := by
  have hH : lapTally u (blockSingle (-1,0) .left) (v-u) + lapTally u (blockSingle (1,0) .right) (v-u) = 10 := by
    rcases eighteen_lap_cases u v hu hv huv h18 h with
      ⟨-, ⟨-, -, a, -⟩ | ⟨-, -, a, -⟩, ⟨-, -, b, -⟩⟩ | ⟨-, ⟨-, -, a, -⟩, ⟨-, -, b, -⟩ | ⟨-, -, b, -⟩⟩ <;> rw [a, b]
  have m := north_plus_singles_le u v hu hv huv h i
  omega

end TurmiteLean.Highways.PlateauEighteenLap
