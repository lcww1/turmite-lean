import TurmiteLean.Highways.PlateauRowZero.MirrorPairing

/-!
# Row-zero reduction for gaps g ≤ 8

Under the common return-pair binders plus `v ≤ u + ρ + 8` (so, by `gap_bound`, `2 ≤ g = v − (u + ρ) ≤ 8`; no bound on
`v − u`):

* `even_mask_rigidity_eight` (4): an even-column row-zero mask cell has one visit, even symbol at `u`, south weight 0
  and north weight 1;
* `row_support_eight` (5): every row-zero mask cell has exactly one horizontal side with label difference 1, of weight
  1; for odd columns the neighbour across it is a mask cell in a nonzero even column, for even columns the other
  horizontal weight is 0;
* `odd_mask_reduction_eight` (6): an odd-column row-zero mask cell has even symbol at `u` and one or five visits; its
  horizontal side with label difference 0 has weight 0 or 4 and the visit total is one more;
* `five_visit_neighbour` (7): a five-visit row-zero mask cell is in an odd column, and across its non-supporting side
  lies a non-mask cell of a nonzero even column of row zero with eight visits and both horizontal weights four.

**Route.** An even mask cell never uses south (`even_south_zero`) and uses north neither before nor at ρ
(`zero_below`, `north_off_at_rho`), so it has at most `g − 1 ≤ 7` visits; the residues modulo eight leave 1 (even
symbol) or 7 (odd symbol), and 7 needs `g = 8` with north used at the even lap `u + ρ + 1`, where the north counter is
still the odd one of `u`, against `countAt_mod_two_on_gamma`. At an odd mask cell the supporting weight transfers to
the even mask neighbour (cross consistency). The other edge is unused before ρ; at its even neighbour each lap gives at
most one visit and the exact west count (`west_count_exact`) makes at most four uses of one side in at most eight
visits, so `nonsupport_four_dvd` leaves 0 or 4. The initial parity follows from `field_eq_toggle`. Weight four
excludes the neighbour from the mask, so `off_mask_eight_dvd` and the exact counts give eight visits. No stage is
evaluated.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact PlateauSixLap
open Classical

/-! ## Local arithmetic of indicator sums -/

theorem indSum_add (u : Nat) (p : LatticeHalfEdge) (m : Nat) :
    ∀ n, indSum u p (m + n) = indSum u p m + indSum (u + m) p n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show indSum u p (m + n) + ind u (m + n) p = indSum u p m + (indSum (u + m) p n + ind (u + m) n p)
    rw [ih, ind_shift]
    omega

theorem indSum_le (w : Nat) (p : LatticeHalfEdge) : ∀ n, indSum w p n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show indSum w p n + ind w n p ≤ n + 1
    have := ind_le_one w n p
    omega

theorem countAt_growth (p : LatticeHalfEdge) {t₁ t₂ : Nat} (h12 : t₁ ≤ t₂) :
    countAt t₂ p ≤ countAt t₁ p + (t₂ - t₁) := by
  have e := countAt_offset t₁ p (t₂ - t₁)
  rw [Nat.add_sub_of_le h12] at e
  have := indSum_le t₁ p (t₂ - t₁)
  omega

theorem flip0_val_eq : ∀ a : Symbol,
    (flip0 a).val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := by decide

/-! ## Even nonzero columns of row zero -/

/-- The total and the exact west count, in division form. -/
theorem even_col_data (t : Nat) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) :
    countAt t ⟨(j, 0), Side.east⟩ + countAt t ⟨(j, 0), Side.west⟩ = countAt t ⟨(j, 0), Side.north⟩ ∧
    countAt t ⟨(j, 0), Side.west⟩ =
      2 * (countAt t ⟨(j, 0), Side.north⟩ / 4) + countAt t ⟨(j, 0), Side.north⟩ % 4 / 3 := by
  constructor
  · rw [← blankVisitTotal_eq_count, even_column_total_eq_north t j hj hj0]
  · rw [west_count_exact t j hj hj0]
    split <;> omega

/-- At most eight further visits give at most four uses of each horizontal side. -/
theorem window_le_four (N₁ N₂ E₁ E₂ W₁ W₂ : Nat) (hN : N₁ ≤ N₂) (h8 : N₂ ≤ N₁ + 8)
    (e₁ : E₁ + W₁ = N₁) (w₁ : W₁ = 2 * (N₁ / 4) + N₁ % 4 / 3)
    (e₂ : E₂ + W₂ = N₂) (w₂ : W₂ = 2 * (N₂ / 4) + N₂ % 4 / 3) :
    W₂ - W₁ ≤ 4 ∧ E₂ - E₁ ≤ 4 := by
  omega

/-- A multiple of eight further visits splits evenly between the horizontal sides. -/
theorem window_eight (N₁ N₂ E₁ E₂ W₁ W₂ : Nat) (hN : N₁ ≤ N₂) (h8 : 8 ∣ N₂ - N₁)
    (e₁ : E₁ + W₁ = N₁) (w₁ : W₁ = 2 * (N₁ / 4) + N₁ % 4 / 3)
    (e₂ : E₂ + W₂ = N₂) (w₂ : W₂ = 2 * (N₂ / 4) + N₂ % 4 / 3) :
    2 * (W₂ - W₁) = N₂ - N₁ ∧ 2 * (E₂ - E₁) = N₂ - N₁ := by
  omega

/-! ## Mask cells -/

theorem delta_split (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (i : Int)
    (hx : returnMask u v (i, 0)) :
    (labelDifference u v ⟨(i, 0), Side.east⟩ = 1 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 0) ∨
      (labelDifference u v ⟨(i, 0), Side.east⟩ = 0 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 1) := by
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h i
  have m := (mask_sum' u v (i, 0)).1 hx
  have lE := (labelDifference u v ⟨(i, 0), Side.east⟩).isLt
  have lW := (labelDifference u v ⟨(i, 0), Side.west⟩).isLt
  rcases (show (labelDifference u v ⟨(i, 0), Side.east⟩).val = 1 ∨
      (labelDifference u v ⟨(i, 0), Side.east⟩).val = 0 by omega) with a | a
  · left; exact ⟨Fin.ext a, Fin.ext (by show _ = 0; omega)⟩
  · right; exact ⟨Fin.ext a, Fin.ext (by show _ = 1; omega)⟩

/-! ## Target 4 -/

/-- **Even-column rigidity for g ≤ 8.** -/
theorem even_mask_rigidity_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) → i % 2 = 0 →
      visitTotal u v (i, 0) = 1 ∧ (lapIter u Parity.blank (i, 0)).val % 2 = 0 ∧
      edgeWeight u v ⟨(i, 0), Side.south⟩ = 0 ∧ edgeWeight u v ⟨(i, 0), Side.north⟩ = 1 := by
  intro i hx he
  obtain ⟨h0, _, _⟩ := mask_ne u v hu hv h i hx
  have gb := gap_bound u v ρ hu hv huv h hρ
  have wS : edgeWeight u v ⟨(i, 0), Side.south⟩ = 0 := by
    rw [edgeWeight_eq u v (Nat.le_of_lt huv)]
    exact indSum_zero u _ _ (fun k _ => even_south_zero u k i he h0)
  have hns := indSum_ns_ew u (i, 0) (v - u)
  rw [← edgeWeight_eq u v (Nat.le_of_lt huv), ← edgeWeight_eq u v (Nat.le_of_lt huv),
    ← edgeWeight_eq u v (Nat.le_of_lt huv), ← edgeWeight_eq u v (Nat.le_of_lt huv)] at hns
  have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i, 0)
  have hsplit : v - u = (ρ + 1) + (v - u - (ρ + 1)) := by omega
  have wN := edgeWeight_eq u v (Nat.le_of_lt huv) ⟨(i, 0), Side.north⟩
  rw [hsplit, indSum_add] at wN
  have z : indSum u ⟨(i, 0), Side.north⟩ (ρ + 1) = 0 := by
    apply indSum_zero
    intro k hk
    rcases (show k < ρ ∨ k = ρ by omega) with hk' | rfl
    · have a := zero_below u v ρ hu hv h hρ k hk' _ hx
      have b := ind_ns u k (i, 0)
      have c : vis u k (i, 0) = 0 := a
      omega
    · exact north_off_at_rho u v hu hv h k hρ i hx
  rw [z] at wN
  have le := indSum_le (u + (ρ + 1)) ⟨(i, 0), Side.north⟩ (v - u - (ρ + 1))
  have sym := blank_symbol_val_eq_visitTotal_mod_four u (i, 0)
  have tot := even_column_total_eq_north u i he h0
  by_cases ha : (lapIter u Parity.blank (i, 0)).val % 2 = 0
  · have m := mask_even_visit_mod_eight u v hu hv huv h i he h0 hx ha
    exact ⟨by omega, ha, wS, by omega⟩
  · exfalso
    have ha1 : (lapIter u Parity.blank (i, 0)).val % 2 = 1 := by omega
    have m := mask_odd_visit_mod_eight u v hu hv huv h i he h0 hx ha1
    have h7 : v - u - (ρ + 1) = 7 := by omega
    rw [h7] at wN
    have s1 : indSum (u + (ρ + 1)) ⟨(i, 0), Side.north⟩ 7 =
        indSum (u + (ρ + 1)) ⟨(i, 0), Side.north⟩ 1 + indSum (u + (ρ + 1) + 1) ⟨(i, 0), Side.north⟩ 6 :=
      indSum_add _ _ 1 6
    have le6 := indSum_le (u + (ρ + 1) + 1) ⟨(i, 0), Side.north⟩ 6
    have one : indSum (u + (ρ + 1)) ⟨(i, 0), Side.north⟩ 1 = ind (u + (ρ + 1)) 0 ⟨(i, 0), Side.north⟩ := by
      show 0 + ind (u + (ρ + 1)) 0 ⟨(i, 0), Side.north⟩ = _
      omega
    have l1 := ind_le_one (u + (ρ + 1)) 0 ⟨(i, 0), Side.north⟩
    have hind : ind (u + (ρ + 1)) 0 ⟨(i, 0), Side.north⟩ = 1 := by omega
    have hgm := (ind_one_iff _ 0 _).mp hind
    rw [Nat.add_zero] at hgm
    have c := countAt_mod_two_on_gamma _ _ hgm
    have off := countAt_offset u ⟨(i, 0), Side.north⟩ (ρ + 1)
    rw [z] at off
    omega

/-! ## Target 5 -/

theorem even_support_weight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) (i : Int) (hx : returnMask u v (i, 0))
    (he : i % 2 = 0) (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i, 0), s⟩ = 1) :
    edgeWeight u v ⟨(i, 0), s⟩ = 1 := by
  obtain ⟨D1, -, -, -⟩ := even_mask_rigidity_eight u v hu hv huv h ρ hρ hg i hx he
  have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i, 0)
  have o := edgeWeight_odd u v huv _ hd
  rcases hs with rfl | rfl <;> omega

theorem odd_support_weight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) (i : Int)
    (ho : i % 2 = 1) (s : Side) (hs : s = Side.east ∨ s = Side.west) (hd : labelDifference u v ⟨(i, 0), s⟩ = 1) :
    edgeWeight u v ⟨(i, 0), s⟩ = 1 := by
  rcases hs with rfl | rfl
  · obtain ⟨hx', d'⟩ := support_neighbour_east u v hu hv h i hd
    have w := even_support_weight u v hu hv huv h ρ hρ hg (i + 1) hx' (by omega) Side.west (Or.inr rfl) d'
    rw [edgeWeight_east_west]
    exact w
  · obtain ⟨hx', d'⟩ := support_neighbour_west u v hu hv h i hd
    have w := even_support_weight u v hu hv huv h ρ hρ hg (i - 1) hx' (by omega) Side.east (Or.inl rfl) d'
    have ew := edgeWeight_east_west u v (i - 1)
    rw [show i - 1 + 1 = i by omega] at ew
    rw [← ew]
    exact w

/-- **Row-zero support for g ≤ 8.** -/
theorem row_support_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) →
      ((labelDifference u v ⟨(i, 0), Side.east⟩ = 1 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 0 ∧
          edgeWeight u v ⟨(i, 0), Side.east⟩ = 1) ∨
        (labelDifference u v ⟨(i, 0), Side.east⟩ = 0 ∧ labelDifference u v ⟨(i, 0), Side.west⟩ = 1 ∧
          edgeWeight u v ⟨(i, 0), Side.west⟩ = 1)) ∧
      (i % 2 = 1 →
        (labelDifference u v ⟨(i, 0), Side.east⟩ = 1 →
          returnMask u v (i + 1, 0) ∧ (i + 1) % 2 = 0 ∧ i + 1 ≠ 0 ∧
            labelDifference u v ⟨(i + 1, 0), Side.west⟩ = 1) ∧
        (labelDifference u v ⟨(i, 0), Side.west⟩ = 1 →
          returnMask u v (i - 1, 0) ∧ (i - 1) % 2 = 0 ∧ i - 1 ≠ 0 ∧
            labelDifference u v ⟨(i - 1, 0), Side.east⟩ = 1)) ∧
      (i % 2 = 0 →
        (labelDifference u v ⟨(i, 0), Side.east⟩ = 1 → edgeWeight u v ⟨(i, 0), Side.west⟩ = 0) ∧
        (labelDifference u v ⟨(i, 0), Side.west⟩ = 1 → edgeWeight u v ⟨(i, 0), Side.east⟩ = 0)) := by
  intro i hx
  have hEW := delta_split u v hu hv h i hx
  have wt : ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 1 →
      edgeWeight u v ⟨(i, 0), s⟩ = 1 := by
    intro s hs hd
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with e | e
    · exact even_support_weight u v hu hv huv h ρ hρ hg i hx e s hs hd
    · exact odd_support_weight u v hu hv huv h ρ hρ hg i e s hs hd
  refine ⟨?_, ?_, ?_⟩
  · rcases hEW with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b, wt Side.east (Or.inl rfl) a⟩
    · exact Or.inr ⟨a, b, wt Side.west (Or.inr rfl) b⟩
  · intro ho
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · obtain ⟨hx', d'⟩ := support_neighbour_east u v hu hv h i hd
      obtain ⟨n0, _, _⟩ := mask_ne u v hu hv h (i + 1) hx'
      exact ⟨hx', by omega, n0, d'⟩
    · obtain ⟨hx', d'⟩ := support_neighbour_west u v hu hv h i hd
      obtain ⟨n0, _, _⟩ := mask_ne u v hu hv h (i - 1) hx'
      exact ⟨hx', by omega, n0, d'⟩
  · intro he
    obtain ⟨D1, -, -, -⟩ := even_mask_rigidity_eight u v hu hv huv h ρ hρ hg i hx he
    have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i, 0)
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · have := wt Side.east (Or.inl rfl) hd; omega
    · have := wt Side.west (Or.inr rfl) hd; omega

/-! ## Target 6 -/

/-- A horizontal edge of an odd-column row-zero mask cell has weight at most four. -/
theorem odd_mask_edge_le_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) (i : Int) (hx : returnMask u v (i, 0))
    (ho : i % 2 = 1) (s : Side) (hs : s = Side.east ∨ s = Side.west) :
    edgeWeight u v ⟨(i, 0), s⟩ ≤ 4 := by
  obtain ⟨h0, h1, hm1⟩ := mask_ne u v hu hv h i hx
  have gb := gap_bound u v ρ hu hv huv h hρ
  have pre : countAt (u + ρ) ⟨(i, 0), s⟩ = countAt u ⟨(i, 0), s⟩ := by
    have off := countAt_offset u ⟨(i, 0), s⟩ ρ
    have z : indSum u ⟨(i, 0), s⟩ ρ = 0 := by
      apply indSum_zero
      intro k hk
      have a : vis u k (i, 0) = 0 := zero_below u v ρ hu hv h hρ k hk _ hx
      have b := ind_ew u k (i, 0)
      rcases hs with rfl | rfl <;> omega
    omega
  have add := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i, 0), s⟩
  have hrv : u + ρ ≤ v := by omega
  rcases hs with rfl | rfl
  · have j2 : (i + 1) % 2 = 0 := by omega
    have j0 : i + 1 ≠ 0 := by omega
    obtain ⟨a1, b1⟩ := even_col_data (u + ρ) (i + 1) j2 j0
    obtain ⟨a2, b2⟩ := even_col_data v (i + 1) j2 j0
    have nm := countAt_mono hrv ⟨(i + 1, 0), Side.north⟩
    have ng := countAt_growth ⟨(i + 1, 0), Side.north⟩ hrv
    have e1 := countAt_east_eq_west (u + ρ) i
    have e2 := countAt_east_eq_west v i
    have w := window_le_four _ _ _ _ _ _ nm (by omega) a1 b1 a2 b2
    omega
  · have j2 : (i - 1) % 2 = 0 := by omega
    have j0 : i - 1 ≠ 0 := by omega
    obtain ⟨a1, b1⟩ := even_col_data (u + ρ) (i - 1) j2 j0
    obtain ⟨a2, b2⟩ := even_col_data v (i - 1) j2 j0
    have nm := countAt_mono hrv ⟨(i - 1, 0), Side.north⟩
    have ng := countAt_growth ⟨(i - 1, 0), Side.north⟩ hrv
    have e1 := countAt_east_eq_west (u + ρ) (i - 1)
    have e2 := countAt_east_eq_west v (i - 1)
    rw [show i - 1 + 1 = i by omega] at e1 e2
    have w := window_le_four _ _ _ _ _ _ nm (by omega) a1 b1 a2 b2
    omega

/-- **Odd-column reduction for g ≤ 8.** -/
theorem odd_mask_reduction_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) → i % 2 = 1 →
      ((lapIter u Parity.blank (i, 0)).val % 2 = 0 ∧ (visitTotal u v (i, 0) = 1 ∨ visitTotal u v (i, 0) = 5)) ∧
      ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 0 →
        visitTotal u v (i, 0) = 1 + edgeWeight u v ⟨(i, 0), s⟩ ∧
        (edgeWeight u v ⟨(i, 0), s⟩ = 0 ∨ edgeWeight u v ⟨(i, 0), s⟩ = 4) := by
  intro i hx ho
  have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (i, 0)
  have hEW := delta_split u v hu hv h i hx
  have part2 : ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 0 →
      visitTotal u v (i, 0) = 1 + edgeWeight u v ⟨(i, 0), s⟩ ∧
      (edgeWeight u v ⟨(i, 0), s⟩ = 0 ∨ edgeWeight u v ⟨(i, 0), s⟩ = 4) := by
    intro s hs hd
    have d4 := nonsupport_four_dvd u v hu hv huv h i s hs hd
    have l4 := odd_mask_edge_le_four u v hu hv huv h ρ hρ hg i hx ho s hs
    rcases hs with rfl | rfl
    · rcases hEW with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a] at hd; exact absurd hd (by decide)
      · have w1 := odd_support_weight u v hu hv huv h ρ hρ hg i ho Side.west (Or.inr rfl) b
        omega
    · rcases hEW with ⟨a, b⟩ | ⟨a, b⟩
      · have w1 := odd_support_weight u v hu hv huv h ρ hρ hg i ho Side.east (Or.inl rfl) a
        omega
      · rw [b] at hd; exact absurd hd (by decide)
  have hD : visitTotal u v (i, 0) = 1 ∨ visitTotal u v (i, 0) = 5 := by
    rcases hEW with ⟨a, b⟩ | ⟨a, b⟩
    · have := part2 Side.west (Or.inr rfl) b; omega
    · have := part2 Side.east (Or.inl rfl) a; omega
  refine ⟨⟨?_, hD⟩, part2⟩
  have add := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (i, 0)
  have su := blank_symbol_val_eq_visitTotal_mod_four u (i, 0)
  have sv := blank_symbol_val_eq_visitTotal_mod_four v (i, 0)
  have hf := congrFun (field_eq_toggle u v hu hv h) (i, 0)
  rw [toggleOn_of _ hx] at hf
  rw [hf, flip0_val_eq] at sv
  have := (lapIter u Parity.blank (i, 0)).isLt
  split at sv <;> omega

/-! ## Target 7 -/

/-- An even nonzero row-zero column with a horizontal weight four: off the mask, eight visits, both weights four. -/
theorem even_four_core (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0)
    (h4 : edgeWeight u v ⟨(j, 0), Side.east⟩ = 4 ∨ edgeWeight u v ⟨(j, 0), Side.west⟩ = 4) :
    ¬ returnMask u v (j, 0) ∧ visitTotal u v (j, 0) = 8 ∧
      edgeWeight u v ⟨(j, 0), Side.east⟩ = 4 ∧ edgeWeight u v ⟨(j, 0), Side.west⟩ = 4 := by
  have vt := visitTotal_eq_east_add_west (Nat.le_of_lt huv) (j, 0)
  have nm : ¬ returnMask u v (j, 0) := by
    intro hm
    have := (even_mask_rigidity_eight u v hu hv huv h ρ hρ hg j hm hj).1
    omega
  have d8 := off_mask_eight_dvd u v hu hv huv h j hj hj0 nm
  obtain ⟨a1, b1⟩ := even_col_data u j hj hj0
  obtain ⟨a2, b2⟩ := even_col_data v j hj hj0
  have mN := countAt_mono (Nat.le_of_lt huv) ⟨(j, 0), Side.north⟩
  have tu := even_column_total_eq_north u j hj hj0
  have tv := even_column_total_eq_north v j hj hj0
  have av := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (j, 0)
  have aE := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(j, 0), Side.east⟩
  have aW := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(j, 0), Side.west⟩
  have w := window_eight _ _ _ _ _ _ mN (by omega) a1 b1 a2 b2
  refine ⟨nm, ?_⟩
  omega

/-- **The neighbour of a five-visit row-zero mask cell.** -/
theorem five_visit_neighbour (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ρ : Nat) (hρ : FirstSinglePass u v ρ) (hg : v ≤ u + ρ + 8) :
    ∀ i : Int, returnMask u v (i, 0) ∧ visitTotal u v (i, 0) = 5 →
      i % 2 = 1 ∧
      ∀ s : Side, (s = Side.east ∨ s = Side.west) → labelDifference u v ⟨(i, 0), s⟩ = 0 →
        (neighbour (i, 0) s).2 = 0 ∧ (neighbour (i, 0) s).1 % 2 = 0 ∧ (neighbour (i, 0) s).1 ≠ 0 ∧
        ¬ returnMask u v (neighbour (i, 0) s) ∧ visitTotal u v (neighbour (i, 0) s) = 8 ∧
        edgeWeight u v ⟨neighbour (i, 0) s, Side.east⟩ = 4 ∧
        edgeWeight u v ⟨neighbour (i, 0) s, Side.west⟩ = 4 := by
  intro i ⟨hx, h5⟩
  have ho : i % 2 = 1 := by
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with e | e
    · have := (even_mask_rigidity_eight u v hu hv huv h ρ hρ hg i hx e).1
      omega
    · exact e
  refine ⟨ho, ?_⟩
  intro s hs hd
  obtain ⟨_, red⟩ := odd_mask_reduction_eight u v hu hv huv h ρ hρ hg i hx ho
  obtain ⟨hD, -⟩ := red s hs hd
  have w4 : edgeWeight u v ⟨(i, 0), s⟩ = 4 := by omega
  obtain ⟨h0, h1, hm1⟩ := mask_ne u v hu hv h i hx
  rcases hs with rfl | rfl
  · show (0 : Int) = 0 ∧ (i + 1) % 2 = 0 ∧ i + 1 ≠ 0 ∧ ¬ returnMask u v (i + 1, 0) ∧
      visitTotal u v (i + 1, 0) = 8 ∧ edgeWeight u v ⟨(i + 1, 0), Side.east⟩ = 4 ∧
      edgeWeight u v ⟨(i + 1, 0), Side.west⟩ = 4
    rw [edgeWeight_east_west] at w4
    obtain ⟨a, b, c, d⟩ := even_four_core u v hu hv huv h ρ hρ hg (i + 1) (by omega) (by omega) (Or.inr w4)
    exact ⟨rfl, by omega, by omega, a, b, c, d⟩
  · show (0 : Int) = 0 ∧ (i - 1) % 2 = 0 ∧ i - 1 ≠ 0 ∧ ¬ returnMask u v (i - 1, 0) ∧
      visitTotal u v (i - 1, 0) = 8 ∧ edgeWeight u v ⟨(i - 1, 0), Side.east⟩ = 4 ∧
      edgeWeight u v ⟨(i - 1, 0), Side.west⟩ = 4
    have ew := edgeWeight_east_west u v (i - 1)
    rw [show i - 1 + 1 = i by omega] at ew
    rw [← ew] at w4
    obtain ⟨a, b, c, d⟩ := even_four_core u v hu hv huv h ρ hρ hg (i - 1) (by omega) (by omega) (Or.inl w4)
    exact ⟨rfl, by omega, by omega, a, b, c, d⟩

end TurmiteLean.Highways.PlateauRowZero
