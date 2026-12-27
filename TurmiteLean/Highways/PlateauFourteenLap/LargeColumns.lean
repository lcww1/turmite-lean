import TurmiteLean.Highways.PlateauTwelveLap.LargeColumns

/-!
# Large even columns and the outer south crossing at every separation

**Conventions.** All tallies are over the window `[u, v)` of the blank history. The symbol, the tile and the curve of a lap
`t` are read from `lapIter t Parity.blank`, that is, before that lap; the lap at `v` is not counted. `edgeWeight u v p` is
the number of laps of the window whose curve uses the half-edge `p`, and `axisHalfEdge z` is the south side of `(z, 0)`.

* `LargeColumn u v i`: the column `i` of row zero is nonzero and even and has north weight at least seven. There is no upper
  cutoff on the weight, and the column may lie on the return mask or off it.
* `OuterLargeColumn u v i z`: either `i ≤ -2` is the least large column and `z = i - 1`, or `i ≥ 2` is the greatest large
  column and `z = i + 1`. The odd column `z` lies immediately outside the large column `i`.

**Hypotheses.** Every theorem is conditional on two odd stages `u < v` with equal blank return data. The separation `v - u`
is arbitrary: no value, bound or residue of it is assumed, and nothing is assumed about a first single pass, about the
initial symbols or about the mask.

**What the hypotheses force.** A nonzero even column has north weight at most one with both horizontal weights at most one,
or north weight at least seven with both horizontal weights at least three. A large column exists, and on at least one side
of the origin an extreme one exists. The odd column immediately outside any extreme one is crossed to the south on at least
two laps of the window. The two neighbours of the origin therefore have at most `v - u - 2` south uses together; the bound is
stated as an addition, so that no truncated subtraction occurs.

**Scope.** Nothing is asserted about large columns on both sides of the origin, about symmetry, contiguity or uniqueness of
the large columns, about consecutive crossings, or about the history outside the window. The file does not assert that such a
pair of returns occurs, and it excludes no separation.
-/

namespace TurmiteLean.Highways.PlateauFourteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap PlateauSeparation PlateauFirstContact

/-- A large column over `[u, v)`: a nonzero even column of row zero with north weight at least seven. -/
def LargeColumn (u v : Nat) (i : Int) : Prop :=
  i ≠ 0 ∧ i % 2 = 0 ∧ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩

/-- A large column `i` that is extreme on its own side of the origin, with the odd column `z` immediately outside it. On the
negative side `i` is the least large column and `z = i - 1`; on the positive side it is the greatest and `z = i + 1`. -/
def OuterLargeColumn (u v : Nat) (i z : Int) : Prop :=
  LargeColumn u v i ∧
    ((i ≤ -2 ∧ z = i - 1 ∧ ∀ j : Int, LargeColumn u v j → i ≤ j) ∨
     (2 ≤ i ∧ z = i + 1 ∧ ∀ j : Int, LargeColumn u v j → j ≤ i))

/-! ## The dichotomy at an even column -/

/-- **Even-column dichotomy.** A nonzero even column has north weight at most one and both horizontal weights at most one, or
north weight at least seven and both horizontal weights at least three. The north weight is the visit total, which is 0, 1
or 7 modulo eight. -/
theorem even_column_dichotomy (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 1 ∧
     edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1) ∨
    (7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ ∧
     3 ≤ edgeWeight u v ⟨(i,0),Side.east⟩ ∧ 3 ≤ edgeWeight u v ⟨(i,0),Side.west⟩) := by
  have hle := Nat.le_of_lt huv
  have hN : edgeWeight u v ⟨(i,0),Side.north⟩ = visitTotal u v (i,0) := by
    unfold edgeWeight visitTotal
    rw [even_column_total_eq_north v i hi hne, even_column_total_eq_north u i hi hne]
  have h8 : visitTotal u v (i,0) % 8 = 0 ∨ visitTotal u v (i,0) % 8 = 1 ∨ visitTotal u v (i,0) % 8 = 7 := by
    by_cases hm : returnMask u v (i,0)
    · by_cases hp : (lapIter u Parity.blank (i,0)).val % 2 = 0
      · exact Or.inr (Or.inl (mask_even_visit_mod_eight u v hu hv huv h i hi hne hm hp))
      · exact Or.inr (Or.inr (mask_odd_visit_mod_eight u v hu hv huv h i hi hne hm (by omega)))
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (off_mask_eight_dvd u v hu hv huv h i hi hne hm))
  rw [← hN] at h8
  obtain ⟨su, wu⟩ := even_col_data u i hi hne
  obtain ⟨sv, wv⟩ := even_col_data v i hi hne
  have aN := countAt_add_edgeWeight hle ⟨(i,0),Side.north⟩
  have aE := countAt_add_edgeWeight hle ⟨(i,0),Side.east⟩
  have aW := countAt_add_edgeWeight hle ⟨(i,0),Side.west⟩
  by_cases h1 : edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 1
  · exact Or.inl ⟨h1, by omega, by omega⟩
  · have h7 : 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := by omega
    exact Or.inr ⟨h7, by omega, by omega⟩

/-! ## South crossings lap by lap -/

/-- On each lap exactly one odd column of row zero has a south use. -/
private theorem lap_south (u k : Nat) : ∃ a : Int, a % 2 = 1 ∧ ind u k ⟨(a,0),Side.south⟩ = 1 ∧
    ∀ j : Int, j % 2 = 1 → j ≠ a → ind u k ⟨(j,0),Side.south⟩ = 0 := by
  obtain ⟨a, ha, hiff⟩ := lap_crossings u k
  refine ⟨a, ha, (ind_one_iff u k _).mpr ((hiff a).mpr (Or.inr rfl)), fun j hj hne => ?_⟩
  refine (ind_zero_iff u k _).mpr fun g => ?_
  rcases (hiff j).mp g with h0 | h1
  · omega
  · exact hne h1

/-- Three distinct odd columns share at most one south use per lap. -/
private theorem three_souths (u : Nat) (z : Int) (hz : z % 2 = 1) (h1 : z ≠ -1) (h2 : z ≠ 1) : ∀ n,
    indSum u ⟨(-1,0),Side.south⟩ n + indSum u ⟨(1,0),Side.south⟩ n + indSum u ⟨(z,0),Side.south⟩ n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := three_souths u z hz h1 h2 n
    obtain ⟨a, _, _, h0⟩ := lap_south u n
    have la := ind_le_one u n ⟨(-1,0),Side.south⟩
    have lb := ind_le_one u n ⟨(1,0),Side.south⟩
    have lc := ind_le_one u n ⟨(z,0),Side.south⟩
    have hm := h0 (-1) (by decide)
    have hp := h0 1 (by decide)
    have hq := h0 z hz
    show indSum u ⟨(-1,0),Side.south⟩ n + ind u n ⟨(-1,0),Side.south⟩ +
      (indSum u ⟨(1,0),Side.south⟩ n + ind u n ⟨(1,0),Side.south⟩) +
      (indSum u ⟨(z,0),Side.south⟩ n + ind u n ⟨(z,0),Side.south⟩) ≤ n + 1
    by_cases ea : (-1 : Int) = a
    · have := hp (by omega)
      have := hq (by omega)
      omega
    · have := hm ea
      by_cases eb : (1 : Int) = a
      · have := hq (by omega)
        omega
      · have := hp eb
        omega

/-- If no other odd column has a south use, the neighbours of the origin share one south use on every lap. -/
private theorem two_souths (u : Nat) : ∀ n,
    (∀ j : Int, j % 2 = 1 → j ≠ -1 → j ≠ 1 → ∀ k, k < n → ind u k ⟨(j,0),Side.south⟩ = 0) →
    n ≤ indSum u ⟨(-1,0),Side.south⟩ n + indSum u ⟨(1,0),Side.south⟩ n
  | 0, _ => Nat.zero_le _
  | n + 1, hz => by
    have ih := two_souths u n fun j hj h1 h2 k hk => hz j hj h1 h2 k (by omega)
    obtain ⟨a, ha, hone, _⟩ := lap_south u n
    show n + 1 ≤ indSum u ⟨(-1,0),Side.south⟩ n + ind u n ⟨(-1,0),Side.south⟩ +
      (indSum u ⟨(1,0),Side.south⟩ n + ind u n ⟨(1,0),Side.south⟩)
    by_cases ea : a = -1
    · subst ea; omega
    · by_cases eb : a = 1
      · subst eb; omega
      · have := hz a ha ea eb n (by omega)
        omega

/-- A positive tally has a lap. -/
private theorem one_witness (u : Nat) (p : LatticeHalfEdge) : ∀ n, 1 ≤ indSum u p n → ∃ a, a < n ∧ ind u a p = 1
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, h => by
    have h' : 1 ≤ indSum u p n + ind u n p := h
    have hl := ind_le_one u n p
    by_cases h1 : ind u n p = 1
    · exact ⟨n, by omega, h1⟩
    · obtain ⟨a, ha, h2⟩ := one_witness u p n (by omega)
      exact ⟨a, by omega, h2⟩

/-- A tally of at least two has two ordered laps. -/
private theorem two_witnesses (u : Nat) (p : LatticeHalfEdge) : ∀ n, 2 ≤ indSum u p n →
    ∃ a b, a < b ∧ b < n ∧ ind u a p = 1 ∧ ind u b p = 1
  | 0, h => absurd h (Nat.not_succ_le_zero 1)
  | n + 1, h => by
    have h' : 2 ≤ indSum u p n + ind u n p := h
    have hl := ind_le_one u n p
    by_cases h1 : ind u n p = 1
    · obtain ⟨a, ha, h2⟩ := one_witness u p n (by omega)
      exact ⟨a, n, ha, by omega, h2, h1⟩
    · obtain ⟨a, b, hab, hb, h2, h3⟩ := two_witnesses u p n (by omega)
      exact ⟨a, b, hab, by omega, h2, h3⟩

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

/-! ## Weights over the window -/

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- Both horizontal weights of a large column are at least three. -/
private theorem large_weights (i : Int) (hl : LargeColumn u v i) :
    3 ≤ edgeWeight u v ⟨(i,0),Side.east⟩ ∧ 3 ≤ edgeWeight u v ⟨(i,0),Side.west⟩ := by
  obtain ⟨hne, hi, hn⟩ := hl
  rcases even_column_dichotomy u v hu hv huv h i hi hne with ⟨h1, -⟩ | ⟨-, h3⟩
  · omega
  · exact h3

/-- Both horizontal weights of a nonzero even column that is not large are at most one. -/
private theorem small_weights (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (hl : ¬ LargeColumn u v i) :
    edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1 := by
  rcases even_column_dichotomy u v hu hv huv h i hi hne with ⟨-, h1⟩ | ⟨h7, -⟩
  · exact h1
  · exact absurd ⟨hne, hi, h7⟩ hl

/-- The south weight of any column of row zero is even. -/
private theorem south_even (z : Int) : edgeWeight u v ⟨(z,0),Side.south⟩ % 2 = 0 :=
  edgeWeight_even u v huv _ (delta_south u v hu hv h z)

/-- A column of row zero whose two horizontal weights are at most one has no south use. -/
private theorem small_south_zero (z : Int) (hE : edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1)
    (hW : edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1) : edgeWeight u v ⟨(z,0),Side.south⟩ = 0 := by
  have hle := Nat.le_of_lt huv
  have hS := south_even u v hu hv huv h z
  have hns := indSum_ns_ew u (z,0) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hns
  obtain ⟨e1, e2⟩ := row_delta u v hu hv h z
  have dN := delta_val u v ⟨(z,0),Side.north⟩
  have dE := delta_val u v ⟨(z,0),Side.east⟩
  have dW := delta_val u v ⟨(z,0),Side.west⟩
  have aN := countAt_add_edgeWeight hle ⟨(z,0),Side.north⟩
  have aE := countAt_add_edgeWeight hle ⟨(z,0),Side.east⟩
  have aW := countAt_add_edgeWeight hle ⟨(z,0),Side.west⟩
  omega

/-- If the outward sides of the two neighbours of the origin have weight at most one, the neighbours have fewer than `v - u`
south uses together. The outward weights are multiples of four, hence zero, and each south weight is then at most half the
weight of the side shared with the origin. -/
private theorem neighbours_lt (hW : edgeWeight u v ⟨(-1,0),Side.west⟩ ≤ 1) (hE : edgeWeight u v ⟨(1,0),Side.east⟩ ≤ 1) :
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ < v - u := by
  have hle := Nat.le_of_lt huv
  have mW : ¬ returnMask u v (-1,0) := fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl
  have mE : ¬ returnMask u v (1,0) := fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl
  have fW : lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0) := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of_not _ mW]
  have fE : lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0) := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of_not _ mE]
  have dW := (off_mask_four_dvd u v hu hv huv h (-1) mW).2
  have dE := (off_mask_four_dvd u v hu hv huv h 1 mE).1
  have cW := west_neighbour_counts u v hle fW
  have cE := east_neighbour_counts u v hle fE
  have ho := origin_weights_strict u v hu hv huv h
  omega

/-- Large columns lie in a bounded interval: a large cell has been visited by the return `v`. -/
private theorem large_bounded : ∃ B : Nat, ∀ i : Int, LargeColumn u v i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := (large_weights u v hu hv huv h i hm).2
  cases hvis : visitedIter v Parity.blank emptyVisited (i,0) with
  | false =>
    have hz := (blank_unvisited_counters_zero v (i,0) hvis .west).1
    rw [← countAt_eq] at hz
    have := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(i,0),Side.west⟩
    omega
  | true =>
    have hmem := (hl (i,0)).mp hvis
    have a : i < (B1 : Int) := h1 _ hmem
    have b : -i < (B2 : Int) := h2 _ hmem
    omega

end Window

/-! ## Existence -/

/-- **A large column exists.** Two odd returns `u < v` with equal data have a nonzero even column of row zero with north
weight at least seven. Otherwise only the neighbours of the origin could be crossed to the south at an odd column, and they
have fewer than `v - u` south uses together. -/
theorem large_column_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    ∃ i : Int, LargeColumn u v i := by
  apply Classical.byContradiction
  intro hno
  have hle := Nat.le_of_lt huv
  have small := fun i hi hne => small_weights u v hu hv huv h i hi hne fun g => hno ⟨i, g⟩
  have sW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have sE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  have bW := (small (-2) (by decide) (by decide)).1
  have bE := (small 2 (by decide) (by decide)).2
  have hlt := neighbours_lt u v hu hv huv h (by omega) (by omega)
  have hz : ∀ j : Int, j % 2 = 1 → j ≠ -1 → j ≠ 1 → ∀ k, k < v - u → ind u k ⟨(j,0),Side.south⟩ = 0 := by
    intro j hj h1 h2
    have eE := edgeWeight_east_west u v j
    have eW := edgeWeight_east_west u v (j-1)
    rw [Int.sub_add_cancel] at eW
    have nE := (small (j+1) (by omega) (by omega)).2
    have nW := (small (j-1) (by omega) (by omega)).1
    have h0 := small_south_zero u v hu hv huv h j (by omega) (by omega)
    rw [edgeWeight_eq u v hle] at h0
    exact indSum_zero_terms u _ (v-u) h0
  have hsum := two_souths u (v-u) hz
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hsum
  omega

/-- **An extreme large column exists** on at least one side of the origin. -/
theorem outer_large_column_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    ∃ i z : Int, OuterLargeColumn u v i z := by
  obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
  obtain ⟨B, hB⟩ := large_bounded u v hu hv huv h
  have hne := hw.1
  have hev := hw.2.1
  by_cases hpos : 0 < w
  · obtain ⟨b, hb, hmax⟩ := greatest_exists (LargeColumn u v) B (fun i hi => (hB i hi).2) w hw
    have := hmax w hw
    exact ⟨b, b + 1, hb, Or.inr ⟨by omega, rfl, hmax⟩⟩
  · obtain ⟨a, ha, hmax⟩ := greatest_exists (fun i => LargeColumn u v (-i)) B
      (fun i hi => by have := (hB _ hi).1; omega) (-w) (by simpa using hw)
    have hmin : ∀ j : Int, LargeColumn u v j → -a ≤ j := fun j hj => by
      have := hmax (-j) (by simpa using hj)
      omega
    have := hmin w hw
    exact ⟨-a, -a - 1, ha, Or.inl ⟨by omega, rfl, hmin⟩⟩

/-! ## The column outside an extreme one -/

/-- **Weights outside an extreme large column.** The column `z` is odd and is not a neighbour of the origin. Its side towards
the large column has weight at least three and its outward side at most one. -/
theorem outer_large_column_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : OuterLargeColumn u v i z) :
    z % 2 = 1 ∧ (z ≤ -3 ∨ 3 ≤ z) ∧
    ((z = i - 1 ∧ 3 ≤ edgeWeight u v ⟨(z,0),Side.east⟩ ∧
      edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1) ∨
     (z = i + 1 ∧ 3 ≤ edgeWeight u v ⟨(z,0),Side.west⟩ ∧
      edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1)) := by
  obtain ⟨hl, hside⟩ := ho
  have hi := hl.2.1
  have hw := large_weights u v hu hv huv h i hl
  rcases hside with ⟨hi2, rfl, hmin⟩ | ⟨hi2, rfl, hmax⟩
  · have e1 := edgeWeight_east_west u v (i-1)
    have e2 := edgeWeight_east_west u v (i-1-1)
    rw [Int.sub_add_cancel] at e1 e2
    have hs := (small_weights u v hu hv huv h (i-1-1) (by omega) (by omega)
      fun g => by have := hmin _ g; omega).1
    exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
  · have e1 := edgeWeight_east_west u v i
    have e2 := edgeWeight_east_west u v (i+1)
    have hs := (small_weights u v hu hv huv h (i+1+1) (by omega) (by omega)
      fun g => by have := hmax _ g; omega).2
    exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩

/-- **The outer south crossing.** The odd column immediately outside any extreme large column has south weight at least two.
Two ordered laps `a < b` of the window `[u, v)` cross the mirror line there. They need not be consecutive. -/
theorem outer_south_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : OuterLargeColumn u v i z) :
    2 ≤ edgeWeight u v ⟨(z,0),Side.south⟩ ∧
    ∃ a b : Nat, u ≤ a ∧ a < b ∧ b < v ∧
      OnGamma (lapIter a Parity.blank) (axisHalfEdge z) ∧
      OnGamma (lapIter b Parity.blank) (axisHalfEdge z) := by
  have hle := Nat.le_of_lt huv
  obtain ⟨hz, -, hw⟩ := outer_large_column_weights u v hu hv huv h i z ho
  have hS := south_even u v hu hv huv h z
  have h2 : 2 ≤ edgeWeight u v ⟨(z,0),Side.south⟩ := by
    by_cases h0 : edgeWeight u v ⟨(z,0),Side.south⟩ = 0
    · have := odd_no_south_horizontal_balance u v hle z hz (h.2.1 (z,0)) h0
      omega
    · omega
  refine ⟨h2, ?_⟩
  rw [edgeWeight_eq u v hle] at h2
  obtain ⟨a, b, hab, hb, ga, gb⟩ := two_witnesses u _ (v-u) h2
  exact ⟨u + a, u + b, by omega, by omega, by omega, (ind_one_iff u a _).mp ga, (ind_one_iff u b _).mp gb⟩

/-- **Neighbour south bound.** The south weights of the two neighbours of the origin and two further uses fit in the window:
an odd column at distance at least three from the origin is crossed to the south on at least two other laps. -/
theorem neighbour_south_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ + 2 ≤ v-u := by
  have hle := Nat.le_of_lt huv
  obtain ⟨i, z, ho⟩ := outer_large_column_exists u v hu hv huv h
  obtain ⟨hz, hfar, -⟩ := outer_large_column_weights u v hu hv huv h i z ho
  have hS := (outer_south_crossing u v hu hv huv h i z ho).1
  have hsum := three_souths u z hz (by omega) (by omega) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hsum
  omega

end TurmiteLean.Highways.PlateauFourteenLap
