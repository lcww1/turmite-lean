import TurmiteLean.Highways.PlateauBoundary.Threshold

/-!
# Levels of even columns and the crossings between them

**Conventions.** Columns are signed physical `Int` coordinates on row zero. Weights and tallies cover the laps t of the
half-open interval [u, v). The *level* J(i) of a column i is (Q + 1) / 8, where Q is the north weight of (i, 0). Results on
levels assume that u < v are odd returns of the blank LLRR history with equal return data. The counting identities do not.

**Definitions.**
* `columnLevel u v i`: the level J(i). It is used at even columns, including the origin.
* `CrossesBetween i j t`: the lap at t crosses row zero at an odd column c with i < c < j. The columns c = -1 and c = 1 are
  counted when they lie strictly inside. The south use of the origin on every lap is not counted.
* `crossingsBetween u v i j`: the number of laps of [u, v) with `CrossesBetween i j`.
* `BeyondOnRay i t`, `CrossesRay i t`: the lap at t has an active crossing on the ray of i, beyond i or anywhere on the ray.
  The existing `OuterCrossing` also includes the other ray.

**Results.**
* `adjacent_level_bound`: 2|J(i) - J(i+2)| is at most the south weight of (i+1, 0), for every even i.
* `crossings_between_adjacent`, `crossings_between_add`: the counts on adjacent intervals.
* `crossings_between_levels`: 2|J(i) - J(j)| is at most the number of crossings between even columns i ≤ j.
* `ray_crossings_split`, `ray_crossings_levels`: the active crossings on one ray, split at a nonzero even column i.

**Scope.** The separation v - u is arbitrary. The origin has a level by the same formula, but it is not a `LargeColumn` and no
residue of its north weight modulo eight is asserted. It is not shown that a pair of returns with equal data exists, and no
stage is evaluated. Bounds on differences are stated as pairs of additive inequalities.

**Route.** At a nonzero even column i, each horizontal weight differs from 4J(i) by at most one. When both even endpoints
are nonzero, apply the link bound A ≤ 2S + B + 1 in both directions at the intervening odd column. This gives
4|J(i) - J(i+2)| ≤ 2S + 3, and S is even. At a neighbour of the origin write W and R for its inward and outward weights
and T for its marked doubles. Then 2S + 4T = W + 3R and 2T ≤ R give W + R ≤ 2S. Here R is four times the level at distance
two, and W is at least the north weight of the origin, since every lap uses the south side of the origin.

Longer intervals follow by addition. On a ray, compare i with the column at distance two for the inner bound. For the
bound beyond i, a non-large i already has level zero. If i is large, compare it with the next even column two units
farther out than the outermost large column on its ray. That next even column has level zero.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## Definitions -/

/-- The level of the column i over [u, v): its north weight plus one, divided by eight and rounded down. -/
noncomputable def columnLevel (u v : Nat) (i : Int) : Nat :=
  (edgeWeight u v ⟨(i,0),Side.north⟩ + 1) / 8

/-- The lap at t crosses row zero at an odd column strictly between i and j. -/
def CrossesBetween (i j : Int) (t : Nat) : Prop :=
  ∃ c : Int, c % 2 = 1 ∧ i < c ∧ c < j ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge c)

/-- The number of laps of [u, v) with `CrossesBetween i j`. -/
noncomputable def crossingsBetween (u v : Nat) (i j : Int) : Nat :=
  lapTally u (CrossesBetween i j) (v-u)

/-- The lap at t has an active crossing on the ray of i, strictly farther from the origin than i. -/
def BeyondOnRay (i : Int) (t : Nat) : Prop :=
  ∃ c : Int, ActiveCrossing t c ∧ ((0 < i ∧ i < c) ∨ (c < i ∧ i < 0))

/-- The lap at t has an active crossing on the ray of i. -/
def CrossesRay (i : Int) (t : Nat) : Prop :=
  ∃ c : Int, ActiveCrossing t c ∧ ((0 < i ∧ 0 < c) ∨ (c < 0 ∧ i < 0))

/-! ## Tallies -/

open Classical in
/-- The contribution of the lap at t to a tally. -/
private noncomputable def bit (P : Nat → Prop) (t : Nat) : Nat := if P t then 1 else 0

private theorem lapTally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + bit P (u+n) := rfl

private theorem bit_one {P : Nat → Prop} {t : Nat} (h : P t) : bit P t = 1 := by
  unfold bit; exact ite_eq_left h

private theorem bit_zero {P : Nat → Prop} {t : Nat} (h : ¬ P t) : bit P t = 0 := by
  unfold bit; exact ite_eq_right h

/-- The tally of a disjoint union is the sum of the tallies. -/
private theorem lapTally_union (u : Nat) (P Q R : Nat → Prop) (h : ∀ t, P t ↔ Q t ∨ R t)
    (hd : ∀ t, Q t → ¬ R t) : ∀ n, lapTally u P n = lapTally u Q n + lapTally u R n
  | 0 => rfl
  | n + 1 => by
    have ih := lapTally_union u P Q R h hd n
    have s : bit P (u+n) = bit Q (u+n) + bit R (u+n) := by
      by_cases hQ : Q (u+n)
      · rw [bit_one hQ, bit_zero (hd _ hQ), bit_one ((h _).mpr (Or.inl hQ))]
      · by_cases hR : R (u+n)
        · rw [bit_zero hQ, bit_one hR, bit_one ((h _).mpr (Or.inr hR))]
        · rw [bit_zero hQ, bit_zero hR, bit_zero fun g => ((h _).mp g).elim hQ hR]
    rw [lapTally_step, lapTally_step, lapTally_step]
    omega

/-- The tally of the uses of a half-edge is its weight. -/
private theorem lapTally_weight (u v : Nat) (huv : u ≤ v) (e : LatticeHalfEdge) :
    lapTally u (fun t => OnGamma (lapIter t Parity.blank) e) (v-u) = edgeWeight u v e := by
  rw [edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    show _ = indSum u e n + ind u n e
    rw [lapTally_step, ih]
    by_cases g : OnGamma (lapIter (u+n) Parity.blank) e
    · rw [bit_one g, (ind_one_iff u n e).mpr g]
    · rw [bit_zero g, (ind_zero_iff u n e).mpr g]

/-- A lap crosses row zero at only one odd column. -/
private theorem odd_crossing_unique {t : Nat} {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (ga : OnGamma (lapIter t Parity.blank) (axisHalfEdge a))
    (gb : OnGamma (lapIter t Parity.blank) (axisHalfEdge b)) : a = b := by
  obtain ⟨c, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have h1 := (hiff a).mp ga
  have h2 := (hiff b).mp gb
  omega

/-- The column of an active crossing is odd. -/
private theorem active_odd {t : Nat} {a : Int} (ha : ActiveCrossing t a) : a % 2 = 1 := by
  obtain ⟨c, hc, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have h1 := (hiff a).mp ha.2
  have h2 := ha.1
  omega

/-! ## Counting crossings -/

/-- **One odd column.** The crossings between i and i + 2 are the south uses of (i + 1, 0). -/
theorem crossings_between_adjacent (u v : Nat) (huv : u ≤ v) (i : Int) (hi : i % 2 = 0) :
    crossingsBetween u v i (i+2) = edgeWeight u v (axisHalfEdge (i+1)) := by
  have e : CrossesBetween i (i+2) = fun t => OnGamma (lapIter t Parity.blank) (axisHalfEdge (i+1)) := by
    funext t
    refine propext ⟨?_, fun g => ⟨i+1, by omega, by omega, by omega, g⟩⟩
    rintro ⟨c, -, h1, h2, g⟩
    have : c = i + 1 := by omega
    rw [this] at g
    exact g
  unfold crossingsBetween
  rw [e]
  exact lapTally_weight u v huv _

/-- **Additivity.** The crossings of an interval split at an even column. -/
theorem crossings_between_add (u v : Nat) (i j k : Int) (hij : i ≤ j) (hjk : j ≤ k) (hj : j % 2 = 0) :
    crossingsBetween u v i k = crossingsBetween u v i j + crossingsBetween u v j k := by
  refine lapTally_union u _ _ _ (fun t => ⟨?_, ?_⟩) ?_ (v-u)
  · rintro ⟨c, hc, h1, h2, g⟩
    by_cases hcj : c < j
    · exact Or.inl ⟨c, hc, h1, hcj, g⟩
    · exact Or.inr ⟨c, hc, by omega, h2, g⟩
  · rintro (⟨c, hc, h1, h2, g⟩ | ⟨c, hc, h1, h2, g⟩)
    · exact ⟨c, hc, h1, by omega, g⟩
    · exact ⟨c, hc, by omega, h2, g⟩
  · rintro t ⟨c, hc, -, h2, g⟩ ⟨d, hd, h3, -, g'⟩
    have := odd_crossing_unique hc hd g g'
    omega

/-- **Splitting a ray.** The active crossings on the ray of a nonzero even column i are the inner ones and those beyond i.
The hypothesis i ≠ 0 fixes the ray in question. The proof does not need it, since at i = 0 all three tallies vanish. -/
theorem ray_crossings_split (u v : Nat) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    lapTally u (CrossesRay i) (v-u) = lapTally u (InnerCrossing i) (v-u) + lapTally u (BeyondOnRay i) (v-u) := by
  have _ := hne
  refine lapTally_union u _ _ _ (fun t => ⟨?_, ?_⟩) ?_ (v-u)
  · rintro ⟨c, hc, h⟩
    have ho := active_odd hc
    by_cases hin : (0 < c ∧ c < i) ∨ (i < c ∧ c < 0)
    · exact Or.inl ⟨c, hc, hin⟩
    · exact Or.inr ⟨c, hc, by omega⟩
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, hc, by omega⟩
    · exact ⟨c, hc, by omega⟩
  · rintro t ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    have := odd_crossing_unique (active_odd hc) (active_odd hd) hc.2 hd.2
    omega

/-! ## Levels over the window -/

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- The horizontal weights of a nonzero even column differ from four times its level by at most one. -/
private theorem level_sides (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 4 * columnLevel u v i + 1 ∧
      4 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.east⟩ + 1) ∧
    (edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 4 * columnLevel u v i + 1 ∧
      4 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.west⟩ + 1) := by
  have m := north_weight_mod_eight u v hu hv huv h i hi hne
  have b := even_side_balance u v huv h i hi hne
  unfold columnLevel
  omega

/-- The bound for adjacent even columns, neither of which is the origin. -/
private theorem adjacent_nonzero (i : Int) (hi : i % 2 = 0) (h0 : i ≠ 0) (h2 : i + 2 ≠ 0) :
    2 * columnLevel u v i ≤ 2 * columnLevel u v (i+2) + edgeWeight u v ⟨(i+1,0),Side.south⟩ ∧
    2 * columnLevel u v (i+2) ≤ 2 * columnLevel u v i + edgeWeight u v ⟨(i+1,0),Side.south⟩ := by
  have a := (level_sides u v hu hv huv h i hi h0).1
  have b := (level_sides u v hu hv huv h (i+2) (by omega) h2).2
  have xa := edgeWeight_east_west u v i
  have xb := edgeWeight_east_west u v (i+1)
  rw [show i + 1 + 1 = i + 2 by omega] at xb
  have s := edgeWeight_even u v huv _ (delta_south u v hu hv h (i+1))
  have la := (link_upper_bounds u v hu hv huv h i (i+1)).2
  have lb := (link_upper_bounds u v hu hv huv h (i+2) (i+1)).2
  have ea : linkSide i (i+1) = Side.west := by unfold linkSide; exact ite_eq_left (by omega)
  have eb : linkSide (i+2) (i+1) = Side.east := by unfold linkSide; exact ite_eq_right (by omega)
  rw [ea, show Side.west.opposite = Side.east from rfl] at la
  rw [eb, show Side.east.opposite = Side.west from rfl] at lb
  omega

omit hu hv h in
/-- The north weight of the origin is at most each of its horizontal weights, since every lap uses its south side. -/
private theorem origin_north_le :
    edgeWeight u v ⟨(0,0),Side.north⟩ ≤ edgeWeight u v ⟨(0,0),Side.west⟩ ∧
    edgeWeight u v ⟨(0,0),Side.north⟩ ≤ edgeWeight u v ⟨(0,0),Side.east⟩ := by
  simp only [edgeWeight_eq u v (Nat.le_of_lt huv)]
  generalize v - u = n
  induction n with
  | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ n ih =>
    have hS : ind u n ⟨(0,0),Side.south⟩ = 1 := ind_axis_zero u n
    have ns := ind_ns u n (0,0)
    have ew := ind_ew u n (0,0)
    have lE := ind_le_one u n ⟨(0,0),Side.east⟩
    have lW := ind_le_one u n ⟨(0,0),Side.west⟩
    simp only [show ∀ p, indSum u p (n+1) = indSum u p n + ind u n p from fun _ => rfl]
    omega

omit huv in
/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (x : Cell) (hx : ¬ returnMask u v x) :
    lapIter v Parity.blank x = lapIter u Parity.blank x := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

/-- At a neighbour of the origin the inward and outward weights together are at most twice the south weight. -/
private theorem neighbour_south :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(-1,0),Side.west⟩ ≤ 2 * edgeWeight u v ⟨(-1,0),Side.south⟩ ∧
    edgeWeight u v ⟨(0,0),Side.east⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ ≤ 2 * edgeWeight u v ⟨(1,0),Side.south⟩ := by
  have hle := Nat.le_of_lt huv
  have cW := west_neighbour_counts u v hle
    (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl)
  have cE := east_neighbour_counts u v hle
    (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl)
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  omega

/-- The bounds for the two pairs of adjacent even columns that contain the origin. Each level is bounded separately. -/
private theorem adjacent_origin :
    (2 * columnLevel u v (-2) ≤ edgeWeight u v ⟨(-1,0),Side.south⟩ ∧
      2 * columnLevel u v 0 ≤ edgeWeight u v ⟨(-1,0),Side.south⟩) ∧
    (2 * columnLevel u v 2 ≤ edgeWeight u v ⟨(1,0),Side.south⟩ ∧
      2 * columnLevel u v 0 ≤ edgeWeight u v ⟨(1,0),Side.south⟩) := by
  have q := origin_north_le u v huv
  have n := neighbour_south u v hu hv huv h
  have d := neighbour_outward_four_dvd u v hu hv huv h
  have a := (level_sides u v hu hv huv h (-2) (by decide) (by decide)).1
  have b := (level_sides u v hu hv huv h 2 (by decide) (by decide)).2
  have eW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have eE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  have z : 8 * columnLevel u v 0 ≤ edgeWeight u v ⟨(0,0),Side.north⟩ + 1 := by unfold columnLevel; omega
  omega

omit hu hv huv h in
/-- A nonzero even column that is not large has level zero. -/
private theorem level_zero_of_not_large (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (hl : ¬ LargeColumn u v i) :
    columnLevel u v i = 0 := by
  have : ¬ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := fun g => hl ⟨hne, hi, g⟩
  unfold columnLevel
  omega

end Window

/-- **Adjacent levels.** For every even i, the levels of i and i + 2 differ by at most half the south weight of (i + 1, 0).
Either column may be the origin. -/
theorem adjacent_level_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) :
    2 * columnLevel u v i ≤ 2 * columnLevel u v (i+2) + edgeWeight u v (axisHalfEdge (i+1)) ∧
    2 * columnLevel u v (i+2) ≤ 2 * columnLevel u v i + edgeWeight u v (axisHalfEdge (i+1)) := by
  have o := adjacent_origin u v hu hv huv h
  by_cases h0 : i = 0
  · subst h0
    show 2 * columnLevel u v 0 ≤ 2 * columnLevel u v 2 + edgeWeight u v ⟨(1,0),Side.south⟩ ∧
      2 * columnLevel u v 2 ≤ 2 * columnLevel u v 0 + edgeWeight u v ⟨(1,0),Side.south⟩
    omega
  · by_cases h2 : i = -2
    · subst h2
      show 2 * columnLevel u v (-2) ≤ 2 * columnLevel u v 0 + edgeWeight u v ⟨(-1,0),Side.south⟩ ∧
        2 * columnLevel u v 0 ≤ 2 * columnLevel u v (-2) + edgeWeight u v ⟨(-1,0),Side.south⟩
      omega
    · exact adjacent_nonzero u v hu hv huv h i hi h0 (by omega)

/-- **Levels and crossings.** For even columns i ≤ j, twice the difference of the levels is at most the number of laps that
cross row zero strictly between them. The interval may contain the origin. -/
theorem crossings_between_levels (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i j : Int) (hi : i % 2 = 0) (hj : j % 2 = 0) (hij : i ≤ j) :
    2 * columnLevel u v i ≤ 2 * columnLevel u v j + crossingsBetween u v i j ∧
    2 * columnLevel u v j ≤ 2 * columnLevel u v i + crossingsBetween u v i j := by
  have key : ∀ n : Nat,
      2 * columnLevel u v i ≤ 2 * columnLevel u v (i + 2 * (n : Int)) + crossingsBetween u v i (i + 2 * (n : Int)) ∧
      2 * columnLevel u v (i + 2 * (n : Int)) ≤ 2 * columnLevel u v i + crossingsBetween u v i (i + 2 * (n : Int)) := by
    intro n
    induction n with
    | zero =>
      rw [show i + 2 * ((0 : Nat) : Int) = i by omega]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    | succ n ih =>
      rw [show i + 2 * ((n + 1 : Nat) : Int) = i + 2 * (n : Int) + 2 by omega]
      have he : (i + 2 * (n : Int)) % 2 = 0 := by omega
      have a := adjacent_level_bound u v hu hv huv h (i + 2 * (n : Int)) he
      rw [← crossings_between_adjacent u v (Nat.le_of_lt huv) _ he] at a
      have s := crossings_between_add u v i (i + 2 * (n : Int)) (i + 2 * (n : Int) + 2) (by omega) (by omega) he
      omega
  have k := key ((j - i) / 2).toNat
  rw [show i + 2 * (((j - i) / 2).toNat : Int) = j by omega] at k
  exact k

/-- **Levels on a ray.** Let i be a nonzero even column and a the level of the column at distance two on its ray. The level of
i differs from a by at most half the number of inner crossings, and is at most half the number of crossings beyond i. -/
theorem ray_crossings_levels (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    let a := columnLevel u v (if i < 0 then -2 else 2)
    (2 * columnLevel u v i ≤ 2 * a + lapTally u (InnerCrossing i) (v-u) ∧
      2 * a ≤ 2 * columnLevel u v i + lapTally u (InnerCrossing i) (v-u)) ∧
    2 * columnLevel u v i ≤ lapTally u (BeyondOnRay i) (v-u) := by
  intro a
  by_cases hneg : i < 0
  · have ea : a = columnLevel u v (-2) := congrArg (columnLevel u v) (ite_eq_left hneg)
    rw [ea]
    refine ⟨?_, ?_⟩
    · have b := crossings_between_levels u v hu hv huv h i (-2) hi (by decide) (by omega)
      have m : crossingsBetween u v i (-2) ≤ lapTally u (InnerCrossing i) (v-u) :=
        window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
      omega
    · by_cases hl : LargeColumn u v i
      · obtain ⟨e, z, ho, he⟩ := (outer_end_exists u v huv i hl).1 hneg
        have hee := ho.1.2.1
        have hm : ∀ j : Int, LargeColumn u v j → e ≤ j := by
          rcases ho.2 with ⟨-, -, g⟩ | ⟨g, -⟩
          · exact g
          · omega
        have hei := hm i hl
        have z0 := level_zero_of_not_large u v (e-2) (by omega) (by omega)
          fun g => by have := hm _ g; omega
        have b := (crossings_between_levels u v hu hv huv h (e-2) i (by omega) hi (by omega)).2
        have m : crossingsBetween u v (e-2) i ≤ lapTally u (BeyondOnRay i) (v-u) :=
          window_tally_mono u v _ _ fun t _ _ ⟨c, _, _, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
        omega
      · rw [level_zero_of_not_large u v i hi hne hl]
        exact Nat.zero_le _
  · have ea : a = columnLevel u v 2 := congrArg (columnLevel u v) (ite_eq_right hneg)
    rw [ea]
    refine ⟨?_, ?_⟩
    · have b := crossings_between_levels u v hu hv huv h 2 i (by decide) hi (by omega)
      have m : crossingsBetween u v 2 i ≤ lapTally u (InnerCrossing i) (v-u) :=
        window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
      omega
    · by_cases hl : LargeColumn u v i
      · obtain ⟨e, z, ho, he⟩ := (outer_end_exists u v huv i hl).2 (by omega)
        have hee := ho.1.2.1
        have hm : ∀ j : Int, LargeColumn u v j → j ≤ e := by
          rcases ho.2 with ⟨g, -⟩ | ⟨-, -, g⟩
          · omega
          · exact g
        have hei := hm i hl
        have z0 := level_zero_of_not_large u v (e+2) (by omega) (by omega)
          fun g => by have := hm _ g; omega
        have b := (crossings_between_levels u v hu hv huv h i (e+2) hi (by omega) (by omega)).1
        have m : crossingsBetween u v i (e+2) ≤ lapTally u (BeyondOnRay i) (v-u) :=
          window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, _, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
        omega
      · rw [level_zero_of_not_large u v i hi hne hl]
        exact Nat.zero_le _

end TurmiteLean.Highways.PlateauBoundary
