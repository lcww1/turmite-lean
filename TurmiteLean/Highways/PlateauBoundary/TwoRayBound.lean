import TurmiteLean.Highways.PlateauBoundary.DirectionalCut

/-!
# The bound for two even columns on opposite rays

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u is arbitrary. Columns are
signed physical `Int` coordinates on row zero, and i < 0 < j are even. Either column may be interior, at distance two, of
level zero or unvisited. Neither is assumed to be an end, and the two levels are not compared. Write

* k = `columnLevel u v i` and l = `columnLevel u v j`;
* F for the number of laps with an active crossing (at distance at least three) on either ray;
* s for the sum of the levels of the columns -2 and 2;
* d for the double visits to the origin, in both blocks;
* T for the double visits to (-1, 0) in the block `left` plus those to (1, 0) in the block `right`.

**Results.**
* `ray_crossings_total`: F plus the south weights of (-1, 0) and (1, 0) is D. This needs only u ≤ v, with no parity or
  return data, and i and j enter only through their signs.
* `ray_level_lower`: four times the level of a nonzero even column is at most the number of active crossings on its ray plus
  twice the level at distance two on that ray. This is (6).
* `ray_crossings_balance`: 2F + d + 12s = D + 4T.
* `two_ray_bound_with_deficit`: 10(k + l) + 6s ≤ D + 2 + 3T. This is (8) in additive form.
* `two_ray_bound`: 10(k + l) ≤ D + 2.

**Route.** Each lap crosses row zero at exactly one odd column, which is at most -3, at least 3, or one of -1 and 1. Summing
over the window gives the total. The origin and its two neighbours are off the return mask, so their symbols at u and v agree
and the orientation counts apply. With W and E the horizontal weights of the origin, S and r the south and outward weights of
a neighbour and x its marked doubles, they give W + E = D + d and, on the west, 2S + 4x = W + 3r, and similarly on the east.
The outward weights sum to 4s, and the balance follows from the total. For the bound, (6) and the directional cut (7) are
added on each ray. F is then counted twice, the origin doubles in the two cuts have opposite blocks and sum to d, and the
marked doubles sum to T. The balance eliminates 2F + d. Finally each marked double count is at most half the outward weight of
its neighbour, so T ≤ 2s and the terms 6s and 3T can be dropped together.

**Limits.** The bound is a necessary condition on a pair of returns with equal data. It is not shown that such a pair exists.
Levels are rounded down, so the bound controls north weights only up to that rounding. A pair of columns on the same ray is
not covered. No fixed value of D is assumed, no stage is evaluated and no claim of sharpness is made.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## The partition of the laps -/

/-- One more lap adds its own one-lap tally. -/
private theorem lapTally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + lapTally (u+n) P 1 :=
  congrArg (lapTally u P n + ·) (Nat.zero_add _).symm

private theorem lapTally_one {P : Nat → Prop} {t : Nat} (h : P t) : lapTally t P 1 = 1 :=
  (Nat.zero_add _).trans (ite_eq_left h)

private theorem lapTally_none {P : Nat → Prop} {t : Nat} (h : ¬ P t) : lapTally t P 1 = 0 :=
  (Nat.zero_add _).trans (ite_eq_right h)

/-- One lap has exactly one of: an active crossing on the negative ray, one on the positive ray, a crossing at -1, a crossing
at 1. -/
private theorem lap_partition (t : Nat) (i j : Int) (hi0 : i < 0) (hj0 : 0 < j) :
    lapTally t (CrossesRay i) 1 + lapTally t (CrossesRay j) 1 +
      ind t 0 ⟨(-1,0),Side.south⟩ + ind t 0 ⟨(1,0),Side.south⟩ = 1 := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have cls := (active_crossing_classes t a ha ((hiff a).mpr (Or.inr rfl))).2.1
  have rW : CrossesRay i t ↔ a ≤ -3 := by
    refine ⟨?_, fun g => ⟨a, (cls a).mpr ⟨Or.inl g, rfl⟩, by omega⟩⟩
    rintro ⟨c, hc, hs⟩
    have := (cls c).mp hc
    omega
  have rE : CrossesRay j t ↔ 3 ≤ a := by
    refine ⟨?_, fun g => ⟨a, (cls a).mpr ⟨Or.inr g, rfl⟩, by omega⟩⟩
    rintro ⟨c, hc, hs⟩
    have := (cls c).mp hc
    omega
  have sW : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩ ↔ a = -1 :=
    (hiff (-1)).trans ⟨fun g => by omega, fun g => by omega⟩
  have sE : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩ ↔ a = 1 :=
    (hiff 1).trans ⟨fun g => by omega, fun g => by omega⟩
  have tW : lapTally t (CrossesRay i) 1 = if a ≤ -3 then 1 else 0 := by
    split
    · next g => exact lapTally_one (rW.mpr g)
    · next g => exact lapTally_none (mt rW.mp g)
  have tE : lapTally t (CrossesRay j) 1 = if 3 ≤ a then 1 else 0 := by
    split
    · next g => exact lapTally_one (rE.mpr g)
    · next g => exact lapTally_none (mt rE.mp g)
  have iW : ind t 0 ⟨(-1,0),Side.south⟩ = if a = -1 then 1 else 0 := by
    split
    · next g => exact (ind_one_iff t 0 _).mpr (sW.mpr g)
    · next g => exact (ind_zero_iff t 0 _).mpr (mt sW.mp g)
  have iE : ind t 0 ⟨(1,0),Side.south⟩ = if a = 1 then 1 else 0 := by
    split
    · next g => exact (ind_one_iff t 0 _).mpr (sE.mpr g)
    · next g => exact (ind_zero_iff t 0 _).mpr (mt sE.mp g)
  rw [tW, tE, iW, iE]
  clear hiff cls rW rE sW sE tW tE iW iE
  repeat' split
  all_goals omega

/-- **The total.** Over any window [u, v), the active crossings on the two rays and the south uses of the two neighbours of
the origin number exactly v - u. Only the signs of i and j matter. -/
theorem ray_crossings_total (u v : Nat) (huv : u ≤ v) (i j : Int) (hi0 : i < 0) (hj0 : 0 < j) :
    lapTally u (CrossesRay i) (v-u) + lapTally u (CrossesRay j) (v-u) +
      edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ = v-u := by
  rw [edgeWeight_eq u v huv, edgeWeight_eq u v huv]
  generalize v - u = n
  induction n with
  | zero => rfl
  | succ n ih =>
    have s : ∀ p, indSum u p (n+1) = indSum u p n + ind (u+n) 0 p := fun _ => rfl
    have k := lap_partition (u+n) i j hi0 hj0
    rw [s, s, lapTally_succ u (CrossesRay i), lapTally_succ u (CrossesRay j)]
    omega

/-! ## One ray -/

/-- **The level bound (6).** Four times the level of i is at most the number of active crossings on the ray of i plus twice
the level of the column at distance two on that ray. -/
theorem ray_level_lower (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    4 * columnLevel u v i ≤ lapTally u (CrossesRay i) (v-u) +
      2 * columnLevel u v (if i < 0 then -2 else 2) := by
  have inner := (ray_crossings_levels u v hu hv huv h i hi hne).1.1
  have beyond := (ray_crossings_levels u v hu hv huv h i hi hne).2
  have split := ray_crossings_split u v i hi hne
  omega

/-! ## The balance -/

/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (x : Cell)
    (hx : ¬ returnMask u v x) : lapIter v Parity.blank x = lapIter u Parity.blank x := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

/-- The outward weights of the two neighbours of the origin are four times the levels at distance two. -/
private theorem outward_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) ∧
    edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
  have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
  have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
  rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
  rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
  exact ⟨w, e⟩

/-- **The balance.** With F the active crossings on both rays, d the double visits to the origin, s the sum of the levels at
distance two and T the marked double visits to the two neighbours, 2F + d + 12s = (v - u) + 4T. -/
theorem ray_crossings_balance (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i j : Int) (hi0 : i < 0) (hj0 : 0 < j) :
    let F := lapTally u (CrossesRay i) (v-u) + lapTally u (CrossesRay j) (v-u)
    let d := lapTally u (blockDouble (0,0) .left) (v-u) + lapTally u (blockDouble (0,0) .right) (v-u)
    let s := columnLevel u v (-2) + columnLevel u v 2
    let T := lapTally u (blockDouble (-1,0) .left) (v-u) + lapTally u (blockDouble (1,0) .right) (v-u)
    2 * F + d + 12 * s = (v-u) + 4 * T := by
  intro F d s T
  have hle := Nat.le_of_lt huv
  have total := ray_crossings_total u v hle i j hi0 hj0
  have cO := origin_double_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 0 hx).1 rfl)
  have cW := west_neighbour_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl)
  have cE := east_neighbour_counts u v hle (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl)
  have out := outward_weights u v hu hv huv h
  omega

/-! ## Two rays -/

/-- The cut (7) with the locations written out, for a column on the negative ray. -/
private theorem west_cut (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hi0 : i < 0) :
    6 * columnLevel u v i + lapTally u (blockDouble (-1,0) .left) (v-u) ≤
      lapTally u (CrossesRay i) (v-u) + 1 + 4 * columnLevel u v (-2) +
        lapTally u (blockDouble (0,0) .right) (v-u) := by
  have c := directional_cut u v hu hv huv h i hi (by omega)
  rw [rayBlock_neg hi0, ite_eq_left hi0] at c
  exact c

/-- The cut (7) with the locations written out, for a column on the positive ray. -/
private theorem east_cut (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (j : Int) (hj : j % 2 = 0) (hj0 : 0 < j) :
    6 * columnLevel u v j + lapTally u (blockDouble (1,0) .right) (v-u) ≤
      lapTally u (CrossesRay j) (v-u) + 1 + 4 * columnLevel u v 2 +
        lapTally u (blockDouble (0,0) .left) (v-u) := by
  have c := directional_cut u v hu hv huv h j hj (by omega)
  rw [rayBlock_pos hj0, ite_eq_right (by omega : ¬ j < 0)] at c
  exact c

/-- **The bound (8) with its deficit terms.** For even columns i < 0 < j, ten times the sum of the two levels plus 6s is at
most (v - u) + 2 + 3T. The additive form avoids a truncated subtraction. -/
theorem two_ray_bound_with_deficit (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i j : Int) (hi : i % 2 = 0) (hj : j % 2 = 0) (hi0 : i < 0) (hj0 : 0 < j) :
    let s := columnLevel u v (-2) + columnLevel u v 2
    let T := lapTally u (blockDouble (-1,0) .left) (v-u) + lapTally u (blockDouble (1,0) .right) (v-u)
    10 * (columnLevel u v i + columnLevel u v j) + 6 * s ≤ (v-u) + 2 + 3 * T := by
  intro s T
  have balance := ray_crossings_balance u v hu hv huv h i j hi0 hj0
  have lW := ray_level_lower u v hu hv huv h i hi (by omega)
  have lE := ray_level_lower u v hu hv huv h j hj (by omega)
  rw [ite_eq_left hi0] at lW
  rw [ite_eq_right (by omega : ¬ j < 0)] at lE
  have cW := west_cut u v hu hv huv h i hi hi0
  have cE := east_cut u v hu hv huv h j hj hj0
  omega

/-- **The bound (8).** For even columns i < 0 < j on opposite rays, ten times the sum of the two levels is at most
(v - u) + 2. The marked doubles T are at most 2s, so 3T is absorbed by 6s. -/
theorem two_ray_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i j : Int) (hi : i % 2 = 0) (hj : j % 2 = 0) (hi0 : i < 0) (hj0 : 0 < j) :
    10 * (columnLevel u v i + columnLevel u v j) ≤ (v-u) + 2 := by
  have deficit := two_ray_bound_with_deficit u v hu hv huv h i j hi hj hi0 hj0
  have out := outward_weights u v hu hv huv h
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  omega

end TurmiteLean.Highways.PlateauBoundary
