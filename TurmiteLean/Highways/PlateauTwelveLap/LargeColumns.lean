import TurmiteLean.Highways.PlateauTwelveLap.EvenColumns

/-!
# Large even columns and the crossing outside an extreme one

**Conventions.** All tallies are over the window `[u, v)` of the blank history. The symbol, the tile and the curve of a lap
`t` are read from `lapIter t Parity.blank`, that is, before that lap; the lap at `v` is not counted. `edgeWeight u v p` is
the number of laps of the window whose curve uses the half-edge `p`, and `axisHalfEdge z` is the south side of `(z, 0)`.

* `TwelveLarge u v i`: the column `i` of row zero is nonzero and even and has north weight seven or eight.
* `TwelveOuter u v i z`: either `i ≤ -2` is the least large column and `z = i - 1`, or `i ≥ 2` is the greatest large column
  and `z = i + 1`. The odd column `z` lies immediately outside the large column `i` and is different from it.

**Scope.** `odd_no_south_horizontal_balance` holds for every window `u ≤ v` of the blank history. It assumes only that the
column is odd, that its rotors at `u` and `v` agree and that its south side is not used in the window. It uses no parity of
the stages, no equality of return data and no particular separation.

The other five public theorems are conditional on two odd stages `u < v` with equal return data and `v = u + 12`. They are
necessary consequences of such a pair: a large column exists, an extreme one exists on at least one side, and the odd column
immediately outside any extreme one is crossed to the south on at least two laps of the window. The last theorem bounds the
south weights of the two neighbours of the origin and shows that at least one of them has no outward use.

The separation `v - u = 12` is not the gap after a first single pass, and nothing is assumed about first contact. Nothing is
asserted about large columns on both sides, about contiguity of the large columns or about laps on which several of them are
used. The file does not assert that such a pair of returns occurs, and it does not exclude a separation of twelve.
-/

namespace TurmiteLean.Highways.PlateauTwelveLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauSeparation PlateauFirstContact
open Classical

/-- A large column over `[u, v)`: a nonzero even column of row zero with north weight seven or eight. -/
def TwelveLarge (u v : Nat) (i : Int) : Prop :=
  i ≠ 0 ∧ i % 2 = 0 ∧
    (edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∨ edgeWeight u v ⟨(i,0),Side.north⟩ = 8)

/-- A large column `i` that is extreme on its own side of the origin, with the odd column `z` immediately outside it. On the
negative side `i` is the least large column and `z = i - 1`; on the positive side it is the greatest and `z = i + 1`. -/
def TwelveOuter (u v : Nat) (i z : Int) : Prop :=
  TwelveLarge u v i ∧
    ((i ≤ -2 ∧ z = i - 1 ∧ ∀ j : Int, TwelveLarge u v j → i ≤ j) ∨
     (2 ≤ i ∧ z = i + 1 ∧ ∀ j : Int, TwelveLarge u v j → j ≤ i))

/-! ## The balance at an odd column without south use -/

/-- The potential 0, 1, 2, 1 at the symbols 0, 1, 2, 3. -/
private def height (a : Symbol) : Nat := if a = 0 then 0 else if a = 2 then 2 else 1

/-- At most one visit raises the potential by the visit count at the rotor `left` and lowers it at `right`. -/
private theorem height_table : ∀ (a : Symbol) (m : Fin 2),
    (rotorOf a = .left ∧ height (a + increment m.val) = height a + m.val) ∨
    (rotorOf a = .right ∧ height (a + increment m.val) + m.val = height a) := by decide

/-- Symbols with the same rotor have potentials that differ by at most one. -/
private theorem height_close : ∀ a b : Symbol, rotorOf a = rotorOf b →
    height a ≤ height b + 1 ∧ height b ≤ height a + 1 := by decide

/-- One lap at an odd column without south use. -/
private theorem balance_lap (u k : Nat) (z : Int) (hz : z % 2 = 1) (hs : ind u k ⟨(z,0),Side.south⟩ = 0) :
    height (lapIter (u+(k+1)) Parity.blank (z,0)) + ind u k ⟨(z,0),Side.east⟩ =
      height (lapIter (u+k) Parity.blank (z,0)) + ind u k ⟨(z,0),Side.west⟩ := by
  have hc : oddColour (z,0) = true := by unfold oddColour; simp [hz]
  have ns := ind_ns u k (z,0)
  have ew := ind_ew u k (z,0)
  have hN := ind_le_one u k ⟨(z,0),Side.north⟩
  have hE := gammaIndicator_mate (lapIter (u+k) Parity.blank) (z,0) Side.east
  have hW := gammaIndicator_mate (lapIter (u+k) Parity.blank) (z,0) Side.west
  rw [symbol_step]
  rcases height_table (lapIter (u+k) Parity.blank (z,0)) ⟨vis u k (z,0), by omega⟩ with ⟨hr, hp⟩ | ⟨hr, hp⟩
  · rw [tiling_apply, hc, hr] at hE
    have e : ind u k ⟨(z,0),Side.south⟩ = ind u k ⟨(z,0),Side.east⟩ := hE
    simp only at hp
    omega
  · rw [tiling_apply, hc, hr] at hW
    have e : ind u k ⟨(z,0),Side.south⟩ = ind u k ⟨(z,0),Side.west⟩ := hW
    simp only at hp
    omega

private theorem balance_sum (u : Nat) (z : Int) (hz : z % 2 = 1) : ∀ n,
    (∀ k, k < n → ind u k ⟨(z,0),Side.south⟩ = 0) →
    height (lapIter (u+n) Parity.blank (z,0)) + indSum u ⟨(z,0),Side.east⟩ n =
      height (lapIter u Parity.blank (z,0)) + indSum u ⟨(z,0),Side.west⟩ n
  | 0, _ => rfl
  | n + 1, hs => by
    have ih := balance_sum u z hz n fun k hk => hs k (by omega)
    have h := balance_lap u n z hz (hs n (by omega))
    show _ + (indSum u ⟨(z,0),Side.east⟩ n + ind u n ⟨(z,0),Side.east⟩) =
      _ + (indSum u ⟨(z,0),Side.west⟩ n + ind u n ⟨(z,0),Side.west⟩)
    omega

/-- **Horizontal balance.** Over any window of the blank history, an odd column with the same rotor at both ends and no south
use has horizontal weights that differ by at most one. -/
theorem odd_no_south_horizontal_balance (u v : Nat) (huv : u ≤ v) (z : Int) (hz : z % 2 = 1)
    (hr : rotorOf (lapIter v Parity.blank (z,0)) = rotorOf (lapIter u Parity.blank (z,0)))
    (hs : edgeWeight u v ⟨(z,0),Side.south⟩ = 0) :
    edgeWeight u v ⟨(z,0),Side.east⟩ ≤ edgeWeight u v ⟨(z,0),Side.west⟩ + 1 ∧
    edgeWeight u v ⟨(z,0),Side.west⟩ ≤ edgeWeight u v ⟨(z,0),Side.east⟩ + 1 := by
  rw [edgeWeight_eq u v huv] at hs
  have hb := balance_sum u z hz (v-u) (indSum_zero_terms u _ (v-u) hs)
  rw [Nat.add_sub_of_le huv] at hb
  have hc := height_close _ _ hr
  rw [edgeWeight_eq u v huv, edgeWeight_eq u v huv]
  omega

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

/-! ## Weights at separation twelve -/

section Twelve
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
include hu hv huv h12 h

/-- Both horizontal weights of a large column are three or four. -/
private theorem large_weights (i : Int) (hl : TwelveLarge u v i) :
    (edgeWeight u v ⟨(i,0),Side.east⟩ = 3 ∨ edgeWeight u v ⟨(i,0),Side.east⟩ = 4) ∧
    (edgeWeight u v ⟨(i,0),Side.west⟩ = 3 ∨ edgeWeight u v ⟨(i,0),Side.west⟩ = 4) := by
  obtain ⟨hne, hi, hn⟩ := hl
  obtain ⟨-, hN, hc⟩ := twelve_lap_even_weights u v hu hv huv h12 h i hi hne
  omega

/-- Both horizontal weights of a nonzero even column that is not large are at most one. -/
private theorem small_weights (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (hl : ¬ TwelveLarge u v i) :
    edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1 := by
  have hn : ¬ (edgeWeight u v ⟨(i,0),Side.north⟩ = 7 ∨ edgeWeight u v ⟨(i,0),Side.north⟩ = 8) :=
    fun g => hl ⟨hne, hi, g⟩
  obtain ⟨-, hN, hc⟩ := twelve_lap_even_weights u v hu hv huv h12 h i hi hne
  omega

omit h12 in
/-- The south weight of any column of row zero is even. -/
private theorem south_even (z : Int) : edgeWeight u v ⟨(z,0),Side.south⟩ % 2 = 0 :=
  edgeWeight_even u v huv _ (delta_south u v hu hv h z)

/-- Each neighbour of the origin has outward weight 0 and south weight 4, or outward weight 4 and south weight at least 6. -/
private theorem neighbour_counts :
    ((edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∧ edgeWeight u v ⟨(-1,0),Side.south⟩ = 4) ∨
     (edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 ∧ 6 ≤ edgeWeight u v ⟨(-1,0),Side.south⟩)) ∧
    ((edgeWeight u v ⟨(1,0),Side.east⟩ = 0 ∧ edgeWeight u v ⟨(1,0),Side.south⟩ = 4) ∨
     (edgeWeight u v ⟨(1,0),Side.east⟩ = 4 ∧ 6 ≤ edgeWeight u v ⟨(1,0),Side.south⟩)) := by
  have hle := Nat.le_of_lt huv
  have fW : lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0) := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of_not _ fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl]
  have fE : lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0) := by
    rw [field_eq_toggle u v hu hv h, toggleOn_of_not _ fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl]
  have ho := twelve_lap_origin_counts u v hu hv huv h12 h
  have hr := twelve_lap_outward_weights u v hu hv huv h12 h
  have cW := west_neighbour_counts u v hle fW
  have cE := east_neighbour_counts u v hle fE
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  exact ⟨by omega, by omega⟩

omit h12 in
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

/-- Large columns lie in a bounded interval: a large cell has been visited by the return `v`. -/
private theorem large_bounded : ∃ B : Nat, ∀ i : Int, TwelveLarge u v i → -(B : Int) ≤ i ∧ i ≤ (B : Int) := by
  obtain ⟨l, hl⟩ := exists_visited_list v
  obtain ⟨B1, h1⟩ := exists_int_bound_on_list l (fun c => c.1)
  obtain ⟨B2, h2⟩ := exists_int_bound_on_list l (fun c => -c.1)
  refine ⟨B1 + B2, fun i hm => ?_⟩
  have hw := (large_weights u v hu hv huv h12 h i hm).2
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

end Twelve

/-! ## Existence -/

/-- **A large column exists.** Two odd returns with equal data twelve laps apart have a nonzero even column of row zero with
north weight seven or eight. -/
theorem twelve_lap_large_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    ∃ i : Int, TwelveLarge u v i := by
  apply Classical.byContradiction
  intro hno
  have hle := Nat.le_of_lt huv
  have small := fun i hi hne => small_weights u v hu hv huv h12 h i hi hne fun g => hno ⟨i, g⟩
  have hc := neighbour_counts u v hu hv huv h12 h
  have sW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have sE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  have bW := (small (-2) (by decide) (by decide)).1
  have bE := (small 2 (by decide) (by decide)).2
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
theorem twelve_lap_outer_exists (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    ∃ i z : Int, TwelveOuter u v i z := by
  obtain ⟨w, hw⟩ := twelve_lap_large_exists u v hu hv huv h12 h
  obtain ⟨B, hB⟩ := large_bounded u v hu hv huv h12 h
  have hne := hw.1
  have hev := hw.2.1
  by_cases hpos : 0 < w
  · obtain ⟨b, hb, hmax⟩ := greatest_exists (TwelveLarge u v) B (fun i hi => (hB i hi).2) w hw
    have := hmax w hw
    exact ⟨b, b + 1, hb, Or.inr ⟨by omega, rfl, hmax⟩⟩
  · obtain ⟨a, ha, hmax⟩ := greatest_exists (fun i => TwelveLarge u v (-i)) B
      (fun i hi => by have := (hB _ hi).1; omega) (-w) (by simpa using hw)
    have hmin : ∀ j : Int, TwelveLarge u v j → -a ≤ j := fun j hj => by
      have := hmax (-j) (by simpa using hj)
      omega
    have := hmin w hw
    exact ⟨-a, -a - 1, ha, Or.inl ⟨by omega, rfl, hmin⟩⟩

/-! ## The column outside an extreme one -/

/-- **Weights outside an extreme large column.** The column `z` is odd and is not a neighbour of the origin. Its side towards
the large column has weight three or four and its outward side at most one. -/
theorem twelve_lap_outer_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : TwelveOuter u v i z) :
    z % 2 = 1 ∧ (z ≤ -3 ∨ 3 ≤ z) ∧
    ((z = i - 1 ∧ (edgeWeight u v ⟨(z,0),Side.east⟩ = 3 ∨ edgeWeight u v ⟨(z,0),Side.east⟩ = 4) ∧
      edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1) ∨
     (z = i + 1 ∧ (edgeWeight u v ⟨(z,0),Side.west⟩ = 3 ∨ edgeWeight u v ⟨(z,0),Side.west⟩ = 4) ∧
      edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1)) := by
  obtain ⟨hl, hside⟩ := ho
  have hi := hl.2.1
  have hw := large_weights u v hu hv huv h12 h i hl
  rcases hside with ⟨hi2, rfl, hmin⟩ | ⟨hi2, rfl, hmax⟩
  · have e1 := edgeWeight_east_west u v (i-1)
    have e2 := edgeWeight_east_west u v (i-1-1)
    rw [Int.sub_add_cancel] at e1 e2
    have hs := (small_weights u v hu hv huv h12 h (i-1-1) (by omega) (by omega)
      fun g => by have := hmin _ g; omega).1
    exact ⟨by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
  · have e1 := edgeWeight_east_west u v i
    have e2 := edgeWeight_east_west u v (i+1)
    have hs := (small_weights u v hu hv huv h12 h (i+1+1) (by omega) (by omega)
      fun g => by have := hmax _ g; omega).2
    exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega, by omega⟩⟩

/-- **The outer crossing.** The odd column immediately outside an extreme large column has south weight at least two. Two
ordered laps `a < b` of the window `[u, v)` cross the mirror line there. They need not be consecutive. -/
theorem twelve_lap_outer_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : TwelveOuter u v i z) :
    2 ≤ edgeWeight u v ⟨(z,0),Side.south⟩ ∧
    ∃ a b : Nat, u ≤ a ∧ a < b ∧ b < v ∧
      OnGamma (lapIter a Parity.blank) (axisHalfEdge z) ∧
      OnGamma (lapIter b Parity.blank) (axisHalfEdge z) := by
  have hle := Nat.le_of_lt huv
  obtain ⟨hz, -, hw⟩ := twelve_lap_outer_weights u v hu hv huv h12 h i z ho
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

/-- **Neighbour bound.** The two neighbours of the origin have at most ten south uses together, and at least one of them has
no outward use. -/
theorem twelve_lap_neighbour_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h12 : v = u + 12) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ ≤ 10 ∧
    (edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∨ edgeWeight u v ⟨(1,0),Side.east⟩ = 0) := by
  have hle := Nat.le_of_lt huv
  obtain ⟨i, z, ho⟩ := twelve_lap_outer_exists u v hu hv huv h12 h
  obtain ⟨hz, hfar, -⟩ := twelve_lap_outer_weights u v hu hv huv h12 h i z ho
  have hS := (twelve_lap_outer_crossing u v hu hv huv h12 h i z ho).1
  have hsum := three_souths u z hz (by omega) (by omega) (v-u)
  rw [← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle, ← edgeWeight_eq u v hle] at hsum
  have hc := neighbour_counts u v hu hv huv h12 h
  exact ⟨by omega, by omega⟩

end TurmiteLean.Highways.PlateauTwelveLap
