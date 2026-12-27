import TurmiteLean.Highways.PlateauBoundary.EightProfiles

/-!
# One side of level zero, and the one-level case of D = 8V + 8

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, and D = v - u. Laps are absolute and lie
in [u, v). Columns are signed physical `Int` coordinates on row zero, negative to the west.

**Notation.**
* J is `columnLevel u v`, a = J (-2), b = J 2 and s = a + b.
* V = `rayRises u v true + rayRises u v false`, the sum of the level rises on the west and east rays.
* F is the sum of the tallies of `CrossesRay (-2)` and `CrossesRay 2`.
* x and y are the tallies of the marks: double visits to (-1, 0) from the block `left`, and to (1, 0) from the block `right`.
* W and E are the west and east edge weights of the origin, and B = 4(V + 1).
* dL and dR are the tallies of double visits to the origin from the blocks `left` and `right`, one per double.

**Results.** In the first three c is -1 or 1 and J (2c) = 0. Nothing is assumed about J (-2c).
* `zero_side_selected_interface`: there is a selected interface (i, z) with i - z = c and |z| ≥ 3. The other even neighbour
  2z - i of z is not large and has level zero, and the outward side of (c, 0) has weight zero. Tightness is not assumed.
* `tight_zero_side_two_parities`: if `ray_rises_bound` is an equality on each ray, then for each parity some lap of [u, v)
  crosses row zero at c, is not a reflected loop, and visits the origin twice from the block `rayBlock (-c)`.
* `tight_zero_side_double_bound`: under the same hypotheses there are at least two such double visits to the origin.
* `eight_equality_one_mark`: if D = 8V + 8 and s = 1, then x = a and y = b, so there is exactly one mark. A west mark gives
  dL ≥ 2 and an east mark gives dR ≥ 2.
* `eight_equality_one_orientation`: in that case F + 2 = 4V and dL + dR = 4. A west mark goes with (W, E) = (B, B + 4) and
  (dL, dR) = (3, 1), an east mark with (W, E) = (B + 4, B) and (dL, dR) = (1, 3).

**Route.** For c = -1 take the near end on the west ray if that ray has a large column, and otherwise the outer end on the east
ray, and for c = 1 the reverse. So the sign of i need not be that of c. Equality on the ray of z makes the south weight of z
equal to 2 J i, and `tight_interface_two_parities` applies to this interface. Its two laps have different parities, hence are
different. For D = 8V + 8 and s = 1 both ray bounds are equalities, and the two doubles exclude the profile without marks.

**Scope.** D is arbitrary in the first three results. The large columns need not be contiguous, and the history is not assumed
periodic. The conclusions are necessary conditions. The split of the four origin doubles is by block only, and no order in time
is asserted. It is not shown that the case s = 1 occurs, nor that it or D = 8V + 8 is impossible.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The interface -/

/-- A large column has positive level, and a nonzero even column that is not large has level zero. Copied from the private
`level_large` in RiseSeparation.lean. -/
private theorem level_large (u v : Nat) (i : Int) :
    (LargeColumn u v i → 1 ≤ columnLevel u v i) ∧
    (i % 2 = 0 → i ≠ 0 → ¬ LargeColumn u v i → columnLevel u v i = 0) := by
  unfold columnLevel
  refine ⟨fun l => ?_, fun hi hne hl => ?_⟩
  · have := l.2.2
    omega
  · have : ¬ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := fun g => hl ⟨hne, hi, g⟩
    omega

/-- If J (-2) = 0 there is a selected interface with z = i + 1, at a near end on the west ray or at the outer end on the east
ray. Adapted from the first half of `zero_selected_interfaces` and from `zero_selected_geometry` in OddCharges.lean, using
only the level at -2. -/
private theorem west_zero_interface (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hz : columnLevel u v (-2) = 0) :
    ∃ i : Int, SelectedInterface u v i (i+1) ∧ LargeColumn u v i ∧
      (i+1 ≤ -3 ∨ 3 ≤ i+1) ∧ ¬ LargeColumn u v (2*(i+1)-i) := by
  by_cases hex : ∃ k : Int, LargeColumn u v k ∧ k < 0
  · obtain ⟨k, hk, hk0⟩ := hex
    obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).1 hk0
    rcases hn.2 with ⟨g, e, hm⟩ | ⟨g, -⟩
    · subst e
      have he := hn.1.2.1
      have hne : i ≠ -2 := fun e => by
        have pos := (level_large u v i).1 hn.1
        rw [e] at pos
        omega
      exact ⟨i, Or.inl hn, hn.1, by omega, fun l => by have := hm _ l (by omega); omega⟩
    · omega
  · have pos : ∀ k : Int, LargeColumn u v k → 0 < k := fun k hk => by
      have := hk.1
      have : ¬ k < 0 := fun g => hex ⟨k, hk, g⟩
      omega
    obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
    obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).2 (pos w hw)
    rcases ho.2 with ⟨g, -⟩ | ⟨g, e, hm⟩
    · omega
    · subst e
      exact ⟨i, Or.inr ⟨ho, fun k hk => by rw [rayBlock_pos (pos k hk), rayBlock_pos hi]⟩, ho.1, by omega,
        fun l => by have := hm _ l; omega⟩

/-- If J 2 = 0 there is a selected interface with z = i - 1, at a near end on the east ray or at the outer end on the west ray.
Adapted from the second half of `zero_selected_interfaces` and from `zero_selected_geometry` in OddCharges.lean, using only
the level at 2. -/
private theorem east_zero_interface (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (hz : columnLevel u v 2 = 0) :
    ∃ i : Int, SelectedInterface u v i (i-1) ∧ LargeColumn u v i ∧
      (i-1 ≤ -3 ∨ 3 ≤ i-1) ∧ ¬ LargeColumn u v (2*(i-1)-i) := by
  by_cases hex : ∃ k : Int, LargeColumn u v k ∧ 0 < k
  · obtain ⟨k, hk, hk0⟩ := hex
    obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).2 hk0
    rcases hn.2 with ⟨g, -⟩ | ⟨g, e, hm⟩
    · omega
    · subst e
      have he := hn.1.2.1
      have hne : i ≠ 2 := fun e => by
        have pos := (level_large u v i).1 hn.1
        rw [e] at pos
        omega
      exact ⟨i, Or.inl hn, hn.1, by omega, fun l => by have := hm _ l (by omega); omega⟩
  · have neg : ∀ k : Int, LargeColumn u v k → k < 0 := fun k hk => by
      have := hk.1
      have : ¬ 0 < k := fun g => hex ⟨k, hk, g⟩
      omega
    obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
    obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).1 (neg w hw)
    rcases ho.2 with ⟨g, e, hm⟩ | ⟨g, -⟩
    · subst e
      exact ⟨i, Or.inr ⟨ho, fun k hk => by rw [rayBlock_neg (neg k hk), rayBlock_neg hi]⟩, ho.1, by omega,
        fun l => by have := hm _ l; omega⟩
    · omega

/-- **The interface.** Let c be -1 or 1 with J (2c) = 0. Then there is a selected interface (i, z) with i - z = c, at distance
|z| ≥ 3, whose other even neighbour 2z - i is not large and has level zero. The side of (c, 0) pointing away from the origin has
weight zero. Neither tightness nor a condition on J (-2c) is assumed, and i may lie on either ray. -/
theorem zero_side_selected_interface (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (c : Int) (hc : c = -1 ∨ c = 1) (hz : columnLevel u v (2*c) = 0) :
    ∃ i z : Int, SelectedInterface u v i z ∧ i - z = c ∧ LargeColumn u v i ∧
      (z ≤ -3 ∨ 3 ≤ z) ∧ ¬ LargeColumn u v (2*z-i) ∧ columnLevel u v (2*z-i) = 0 ∧
      edgeWeight u v ⟨(c,0),linkSide i z⟩ = 0 := by
  have out := neighbour_outward_zero u v hu hv huv h
  rcases hc with rfl | rfl
  · have hz' : columnLevel u v (-2) = 0 := hz
    obtain ⟨i, hs, hl, hfar, hsmall⟩ := west_zero_interface u v hu hv huv h hz'
    have he := hl.2.1
    refine ⟨i, i+1, hs, by omega, hl, hfar, hsmall, (level_large u v _).2 (by omega) (by omega) hsmall, ?_⟩
    rcases link_cases i (i+1) (Or.inr rfl) with ⟨e, -⟩ | ⟨-, e, -⟩
    · omega
    · rw [e]
      exact out.1 fun l => by
        have := (level_large u v (-2)).1 l
        omega
  · have hz' : columnLevel u v 2 = 0 := hz
    obtain ⟨i, hs, hl, hfar, hsmall⟩ := east_zero_interface u v hu hv huv h hz'
    have he := hl.2.1
    refine ⟨i, i-1, hs, by omega, hl, hfar, hsmall, (level_large u v _).2 (by omega) (by omega) hsmall, ?_⟩
    rcases link_cases i (i-1) (Or.inl rfl) with ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e]
      exact out.2 fun l => by
        have := (level_large u v 2).1 l
        omega
    · omega

/-! ## The two parities -/

/-- If `ray_rises_bound` is an equality on each ray, the south weight of an odd column z of distance at least three is twice the
difference of the levels of its two even neighbours. Adapted from the private `tight_south` in RiseSeparation.lean, with the two
equalities as hypotheses. Only the one on the ray of z is used. -/
private theorem tight_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : ∀ west : Bool, 4 * rayRises u v west =
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0)
    (z : Int) (hodd : z % 2 = 1) (hfar : z ≤ -3 ∨ 3 ≤ z) :
    edgeWeight u v (axisHalfEdge z) =
      2 * ((columnLevel u v (z-1) - columnLevel u v (z+1)) + (columnLevel u v (z+1) - columnLevel u v (z-1))) := by
  rcases hfar with hz | hz
  · have k : edgeWeight u v (axisHalfEdge (riseColumn true ((-z-3)/2).toNat - 1)) =
        2 * ((columnLevel u v (riseColumn true (((-z-3)/2).toNat+1)) - columnLevel u v (riseColumn true ((-z-3)/2).toNat)) +
          (columnLevel u v (riseColumn true ((-z-3)/2).toNat) - columnLevel u v (riseColumn true (((-z-3)/2).toNat+1)))) :=
      ray_rises_tight u v hu hv huv h true (ht true) _
    have c0 : riseColumn true ((-z-3)/2).toNat = z + 1 := by
      show -(2 * ((((-z-3)/2).toNat : Int) + 1)) = z + 1
      omega
    have c1 : riseColumn true (((-z-3)/2).toNat+1) = z - 1 := by
      show -(2 * (((((-z-3)/2).toNat+1 : Nat) : Int) + 1)) = z - 1
      omega
    rw [c0, c1, Int.add_sub_cancel] at k
    exact k
  · have k : edgeWeight u v (axisHalfEdge (riseColumn false ((z-3)/2).toNat + 1)) =
        2 * ((columnLevel u v (riseColumn false (((z-3)/2).toNat+1)) - columnLevel u v (riseColumn false ((z-3)/2).toNat)) +
          (columnLevel u v (riseColumn false ((z-3)/2).toNat) - columnLevel u v (riseColumn false (((z-3)/2).toNat+1)))) :=
      ray_rises_tight u v hu hv huv h false (ht false) _
    have c0 : riseColumn false ((z-3)/2).toNat = z - 1 := by
      show 2 * ((((z-3)/2).toNat : Int) + 1) = z - 1
      omega
    have c1 : riseColumn false (((z-3)/2).toNat+1) = z + 1 := by
      show 2 * (((((z-3)/2).toNat+1 : Nat) : Int) + 1) = z + 1
      omega
    rw [c0, c1, Int.sub_add_cancel] at k
    omega

/-- **Both parities.** Let `ray_rises_bound` be an equality on each ray, and let c be -1 or 1 with J (2c) = 0. Then for each
parity p there is a lap t of [u, v) with t % 2 = p that crosses row zero at c, is not a reflected loop, and visits the origin
twice from the block `rayBlock (-c)`. It is not asserted that this lap visits a large column. -/
theorem tight_zero_side_two_parities (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : ∀ west : Bool, 4 * rayRises u v west =
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0)
    (c : Int) (hc : c = -1 ∨ c = 1) (hz : columnLevel u v (2*c) = 0) :
    ∀ p : Nat, p < 2 → ∃ t : Nat, u ≤ t ∧ t < v ∧ t % 2 = p ∧
      OnGamma (lapIter t Parity.blank) (axisHalfEdge c) ∧
      ¬ (WestLoopAt t ∨ EastLoopAt t) ∧ blockDouble (0,0) (rayBlock (-c)) t := by
  obtain ⟨i, z, hsel, e, hl, hfar, hsmall, zero, hout⟩ := zero_side_selected_interface u v hu hv huv h c hc hz
  have he := hl.2.1
  have south := tight_south u v hu hv huv h ht z (by omega) hfar
  have weight : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v i := by
    rcases hc with hc | hc
    · rw [show 2*z-i = z+1 by omega] at zero
      rw [zero, show z-1 = i by omega] at south
      omega
    · rw [show 2*z-i = z-1 by omega] at zero
      rw [zero, show z+1 = i by omega] at south
      omega
  have key := tight_interface_two_parities u v hu hv huv h i z hsel hfar hsmall weight (by rw [e]; exact hout)
  rw [e, show z - i = -c by omega] at key
  exact key

/-! ## Two doubles -/

open Classical in
/-- Copied from the private `tally_step` in EqualityProfiles.lean. -/
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- A lap with P makes the tally positive. Copied from the private `tally_pos` in EqualityProfiles.lean. -/
private theorem tally_pos (u : Nat) (P : Nat → Prop) (t : Nat) (ht : u ≤ t) (hP : P t) :
    ∀ n, t < u + n → 0 < lapTally u P n
  | 0, h => by omega
  | n+1, h => by
    rw [tally_step]
    by_cases e : t = u + n
    · rw [← e, ite_eq_left hP]
      omega
    · have := tally_pos u P t ht hP n (by omega)
      omega

/-- With a tally of at most one, any two laps with P in the window agree. Copied from the private `tally_unique` in
EqualityProfiles.lean. -/
private theorem tally_unique (u : Nat) (P : Nat → Prop) (p q : Nat) (hp : u ≤ p) (hq : u ≤ q) (hP : P p) (hQ : P q) :
    ∀ n, lapTally u P n ≤ 1 → p < u + n → q < u + n → p = q
  | 0, _, h, _ => by omega
  | n+1, h1, h2, h3 => by
    rw [tally_step] at h1
    by_cases e : p = u + n
    · by_cases e' : q = u + n
      · omega
      · have := tally_pos u P q hq hQ n (by omega)
        rw [← e, ite_eq_left hP] at h1
        omega
    · by_cases e' : q = u + n
      · have := tally_pos u P p hp hP n (by omega)
        rw [← e', ite_eq_left hQ] at h1
        omega
      · exact tally_unique u P p q hp hq hP hQ n (by omega) (by omega) (by omega)

/-- **Two doubles.** Let `ray_rises_bound` be an equality on each ray, and let c be -1 or 1 with J (2c) = 0. Then the origin has
at least two double visits from the block `rayBlock (-c)` in [u, v). -/
theorem tight_zero_side_double_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : ∀ west : Bool, 4 * rayRises u v west =
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0)
    (c : Int) (hc : c = -1 ∨ c = 1) (hz : columnLevel u v (2*c) = 0) :
    2 ≤ lapTally u (blockDouble (0,0) (rayBlock (-c))) (v-u) := by
  have key := tight_zero_side_two_parities u v hu hv huv h ht c hc hz
  obtain ⟨t, h1, h2, h3, -, -, h4⟩ := key 0 (by omega)
  obtain ⟨t', h1', h2', h3', -, -, h4'⟩ := key 1 (by omega)
  apply Classical.byContradiction
  intro hlt
  have e := tally_unique u _ t t' h1 h1' h4 h4' (v-u) (by omega) (by omega) (by omega)
  omega

/-! ## The one-level case of D = 8V + 8 -/

/-- **One mark.** If v - u = 8V + 8 and s = 1, the marks agree with the levels, x = a and y = b, so there is exactly one mark. If
it is at (-1, 0) there are at least two origin doubles from `left`, and if it is at (1, 0) at least two from `right`. The
existence of a mark is a conclusion. -/
theorem eight_equality_one_mark (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    let dL := lapTally u (blockDouble (0,0) .left) (v-u)
    let dR := lapTally u (blockDouble (0,0) .right) (v-u)
    x = a ∧ y = b ∧ x + y = 1 ∧ (x = 1 → 2 ≤ dL) ∧ (y = 1 → 2 ≤ dR) := by
  intro a b x y dL dR
  have hs' : a + b = 1 := hs
  have ht := eight_equality_positive_ray u v hu hv huv h heq (by omega)
  have left : b = 0 → 2 ≤ dL := fun hb => by
    have k := tight_zero_side_double_bound u v hu hv huv h ht 1 (Or.inr rfl) hb
    rw [rayBlock_neg (by decide)] at k
    exact k
  have right : a = 0 → 2 ≤ dR := fun ha => by
    have k := tight_zero_side_double_bound u v hu hv huv h ht (-1) (Or.inl rfl) ha
    rw [rayBlock_pos (by decide)] at k
    exact k
  have key : (dL = 0 ∧ dR = 0) ∨ (a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0) ∨ (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1) ∨ a + b ≠ 1 := by
    rcases eight_equality_profiles u v hu hv huv h heq with
      ⟨_, _, _, _, _, _, _, hL, hR⟩ | ⟨_, _, _, _, _, _, hL, hR⟩ | ⟨hab | hab, _⟩ | ⟨ha, hb, _⟩
    · exact Or.inl ⟨hL, hR⟩
    · exact Or.inl ⟨hL, hR⟩
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr (Or.inl hab))
    · have ha' : a = 1 := ha
      have hb' : b = 1 := hb
      exact Or.inr (Or.inr (Or.inr (by omega)))
  clear_value a b x y dL dR
  omega

/-- **The orientation.** If v - u = 8V + 8 and s = 1, then F + 2 = 4V, there is one mark, and the origin has four double visits. If
a = 1 the mark is at (-1, 0), W = B, E = B + 4, and three of the four doubles are from `left`. If b = 1 the mark is at (1, 0),
W = B + 4, E = B, and three are from `right`. These are necessary conditions. The order of the four doubles is not determined,
and neither alternative is shown to occur. -/
theorem eight_equality_one_orientation (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    let W := edgeWeight u v ⟨(0,0),Side.west⟩
    let E := edgeWeight u v ⟨(0,0),Side.east⟩
    let dL := lapTally u (blockDouble (0,0) .left) (v-u)
    let dR := lapTally u (blockDouble (0,0) .right) (v-u)
    let B := 4 * (V + 1)
    F + 2 = 4 * V ∧ x + y = 1 ∧ dL + dR = 4 ∧
    ((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0 ∧ W = B ∧ E = B + 4 ∧ dL = 3 ∧ dR = 1) ∨
     (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1 ∧ W = B + 4 ∧ E = B ∧ dL = 1 ∧ dR = 3)) := by
  intro V F a b x y W E dL dR B
  have hs' : a + b = 1 := hs
  obtain ⟨xa, yb, one, left, right⟩ :
      x = a ∧ y = b ∧ x + y = 1 ∧ (x = 1 → 2 ≤ dL) ∧ (y = 1 → 2 ≤ dR) :=
    eight_equality_one_mark u v hu hv huv h heq hs
  have key : (x = 0 ∧ y = 0) ∨ (a = 1 ∧ b = 1) ∨
      (F + 2 = 4 * V ∧ ((W = B ∧ E = B + 4 ∧ dL = 3 ∧ dR = 1) ∨ (W = B + 4 ∧ E = B ∧ dL = 1 ∧ dR = 3))) := by
    rcases eight_equality_profiles u v hu hv huv h heq with
      ⟨_, _, hx, hy, _⟩ | ⟨_, hx, hy, _⟩ | ⟨_, hF, hw⟩ | ⟨ha, hb, _⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inr ⟨hF, hw⟩)
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
  clear_value B V F a b x y W E dL dR
  omega

end TurmiteLean.Highways.PlateauBoundary
