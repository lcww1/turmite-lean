import TurmiteLean.Highways.PlateauBoundary.CumulativeRises

/-!
# Boundary charges, the origin weights and the separation bound D ≥ 8V + 4

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u is arbitrary. Columns are
signed physical `Int` coordinates on row zero, and weights and tallies cover the laps of [u, v).

**Conventions.** J i is `columnLevel u v i`, a = J (-2), b = J 2 and s = a + b. V is the sum of `rayRises` over the two rays,
where the first rise on each ray is from a fictitious level zero. F is the number of laps with an odd crossing at distance at
least three from the origin, on either ray, so ±1 are excluded. *Tight* means 4V = F + 2s, equality in `two_ray_rises_bound`.
`linkCount u v i z` counts laps using `linkSide i z` at (z, 0) without using the south side of that cell.

**Results.**
* `link_le_alone_add_south`: the link weight is at most the link count plus the south weight, for all u ≤ v and all i, z.
* `tight_interface_charge`: in the tight case, 2 J i ≤ L + 1 for the link count L of a large column i and an adjacent odd z of
  distance at least three whose other even neighbour is not large.
* `tight_near_charge`: at a near end with |i| ≥ 4, L is also bounded above by the number of double visits to the origin
  in the block pointing away from i.
* `tight_outer_charge`: when all large columns are on one ray, the outer end has the lower bound above and the corresponding
  upper bound in the block pointing towards i.
* `tight_origin_charges`: in the tight case with s = 0, the origin has double visits in both blocks.
* `origin_rise_bounds`: both horizontal weights of the origin are at least 4(V + 1).
* `general_rise_bound`: 8V + 4 ≤ D.

**Route.** Tightness on both rays together forces it on each, so the south weight at the interface is 2 J i, while the link
weight is at least 4 J i - 1. For the last two results let x and y be the marked double visits to (-1, 0) and (1, 0), let
T = x + y ≤ 2s, let dL and dR be the double visits to the origin in its two blocks, and let R + 4V + 2T = F + 6s. Then the west
and east weights are 4V + R + 2dR and 4V + R + 2dL, and D = 8V + 2R + dL + dR. Both weights are multiples of four. They exceed
4V if R > 0. If R = 0 the case is tight with x = 2a, y = 2b and a = b, and dL and dR are positive, by x ≤ dR and y ≤ dL if
s > 0 and by the charges if s = 0.

**Scope.** The first theorem needs no return data. Tightness is a hypothesis only of the four theorems named `tight_`, and the
last two theorems have no such hypothesis and no restriction on s. An upper charge is stated at near and outer ends only, not
at an arbitrary interior interface. Levels need not be monotone and large columns need not be contiguous. The bounds are
necessary conditions. It is not shown that such a pair of returns exists or that equality is attained.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## The link and the south side -/

/-- One more lap adds its own one-lap tally. -/
private theorem lapTally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + lapTally (u+n) P 1 :=
  congrArg (lapTally u P n + ·) (Nat.zero_add _).symm

private theorem lapTally_one {P : Nat → Prop} {t : Nat} (h : P t) : lapTally t P 1 = 1 :=
  (Nat.zero_add _).trans (ite_eq_left h)

/-- If P holds on every lap that uses p and not q, the uses of p are at most the tally of P plus the uses of q. -/
private theorem uses_le_tally_add (u : Nat) (p q : LatticeHalfEdge) (P : Nat → Prop)
    (hP : ∀ t, OnGamma (lapIter t Parity.blank) p → ¬ OnGamma (lapIter t Parity.blank) q → P t) :
    ∀ n, indSum u p n ≤ lapTally u P n + indSum u q n
  | 0 => Nat.zero_le _
  | n+1 => by
    have ih := uses_le_tally_add u p q P hP n
    have e : ∀ r, indSum u r (n+1) = indSum u r n + ind u n r := fun _ => rfl
    have hp := ind_le_one u n p
    rw [e, e, lapTally_succ]
    by_cases h0 : ind u n p = 0
    · omega
    · by_cases h1 : ind u n q = 0
      · have := lapTally_one (hP (u+n) ((ind_one_iff u n p).mp (by omega)) ((ind_zero_iff u n q).mp h1))
        omega
      · omega

/-- **The link bound.** The weight of the side of (z, 0) towards i is at most the number of laps that use it without the south
side of (z, 0), plus the south weight of (z, 0). -/
theorem link_le_alone_add_south (u v : Nat) (huv : u ≤ v) (i z : Int) :
    edgeWeight u v ⟨(z,0),linkSide i z⟩ ≤ linkCount u v i z + edgeWeight u v (axisHalfEdge z) := by
  rw [edgeWeight_eq u v huv, edgeWeight_eq u v huv]
  exact uses_le_tally_add u _ _ _ (fun _ a b => ⟨a, b⟩) (v-u)

/-! ## The arithmetic at the origin -/

/-- The origin weights and the separation from the counts, with the notation of the file header. W and E are the west and east
weights. The last hypothesis is needed only in the tight case with s = 0. -/
private theorem origin_arithmetic {D V F W E dL dR x y a b : Nat}
    (oR : 4 * dR + 2 * D = 3 * W + E) (oL : 4 * dL + 2 * D = W + 3 * E)
    (balance : 2 * F + (dL + dR) + 12 * (a + b) = D + 4 * (x + y))
    (rises : 4 * V ≤ F + 2 * (a + b))
    (hx : x ≤ 2 * a) (hy : y ≤ 2 * b) (hxs : x ≤ a + b) (hys : y ≤ a + b)
    (hxR : x ≤ dR) (hyL : y ≤ dL) (hW : 4 ∣ W) (hE : 4 ∣ E)
    (tight : 4 * V = F + 2 * (a + b) → a + b = 0 → 0 < dL ∧ 0 < dR) :
    4 * (V + 1) ≤ W ∧ 4 * (V + 1) ≤ E ∧ 8 * V + 4 ≤ D := by
  obtain ⟨R, hR⟩ : ∃ R, R + 4 * V + 2 * (x + y) = F + 6 * (a + b) :=
    ⟨F + 6 * (a + b) - (4 * V + 2 * (x + y)), by omega⟩
  have eD : D = 8 * V + 2 * R + (dL + dR) := by omega
  have eW : W = 4 * V + R + 2 * dR := by omega
  have eE : E = 4 * V + R + 2 * dL := by omega
  have pos : 0 < R + dL ∧ 0 < R + dR := by
    by_cases hR0 : R = 0
    · have ex : x = 2 * a := by omega
      have ey : y = 2 * b := by omega
      by_cases hs : a + b = 0
      · have := tight (by omega) hs
        omega
      · omega
    · omega
  clear oR oL balance rises tight hR
  have gW : 4 * (V + 1) ≤ W := by omega
  have gE : 4 * (V + 1) ≤ E := by omega
  exact ⟨gW, gE, by omega⟩

/-! ## Levels and tightness -/

/-- A large column has positive level, and a nonzero even column that is not large has level zero. -/
private theorem level_large (u v : Nat) (i : Int) :
    (LargeColumn u v i → 1 ≤ columnLevel u v i) ∧
    (i % 2 = 0 → i ≠ 0 → ¬ LargeColumn u v i → columnLevel u v i = 0) := by
  unfold columnLevel
  refine ⟨fun l => ?_, fun hi hne hl => ?_⟩
  · have := l.2.2
    omega
  · have : ¬ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := fun g => hl ⟨hne, hi, g⟩
    omega

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

omit hu hv in
/-- The weight of the link at a nonzero even column i is at least 4 J i - 1. -/
private theorem link_lower (i z : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (hz : z = i - 1 ∨ z = i + 1) :
    4 * columnLevel u v i ≤ edgeWeight u v ⟨(z,0),linkSide i z⟩ + 1 := by
  have b := even_side_balance u v huv h i hi hne
  have floor : 8 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1 := Nat.mul_div_le _ 8
  rcases link_cases i z hz with ⟨rfl, r, -⟩ | ⟨rfl, r, -⟩
  · have x := edgeWeight_east_west u v (i-1)
    rw [Int.sub_add_cancel] at x
    rw [r]
    omega
  · have x := edgeWeight_east_west u v i
    rw [r]
    omega

/-- In the tight case the south weight of an odd column z of distance at least three is twice the difference of the levels of
its two even neighbours. -/
private theorem tight_south
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (z : Int) (hodd : z % 2 = 1) (hfar : z ≤ -3 ∨ 3 ≤ z) :
    edgeWeight u v (axisHalfEdge z) =
      2 * ((columnLevel u v (z-1) - columnLevel u v (z+1)) + (columnLevel u v (z+1) - columnLevel u v (z-1))) := by
  have w : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have e : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  rcases hfar with hz | hz
  · have hw : 4 * rayRises u v true = lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) := by omega
    have k : edgeWeight u v (axisHalfEdge (riseColumn true ((-z-3)/2).toNat - 1)) =
        2 * ((columnLevel u v (riseColumn true (((-z-3)/2).toNat+1)) - columnLevel u v (riseColumn true ((-z-3)/2).toNat)) +
          (columnLevel u v (riseColumn true ((-z-3)/2).toNat) - columnLevel u v (riseColumn true (((-z-3)/2).toNat+1)))) :=
      ray_rises_tight u v hu hv huv h true hw _
    have c0 : riseColumn true ((-z-3)/2).toNat = z + 1 := by
      show -(2 * ((((-z-3)/2).toNat : Int) + 1)) = z + 1
      omega
    have c1 : riseColumn true (((-z-3)/2).toNat+1) = z - 1 := by
      show -(2 * (((((-z-3)/2).toNat+1 : Nat) : Int) + 1)) = z - 1
      omega
    rw [c0, c1, Int.add_sub_cancel] at k
    exact k
  · have he : 4 * rayRises u v false = lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 := by omega
    have k : edgeWeight u v (axisHalfEdge (riseColumn false ((z-3)/2).toNat + 1)) =
        2 * ((columnLevel u v (riseColumn false (((z-3)/2).toNat+1)) - columnLevel u v (riseColumn false ((z-3)/2).toNat)) +
          (columnLevel u v (riseColumn false ((z-3)/2).toNat) - columnLevel u v (riseColumn false (((z-3)/2).toNat+1)))) :=
      ray_rises_tight u v hu hv huv h false he _
    have c0 : riseColumn false ((z-3)/2).toNat = z - 1 := by
      show 2 * ((((z-3)/2).toNat : Int) + 1) = z - 1
      omega
    have c1 : riseColumn false (((z-3)/2).toNat+1) = z + 1 := by
      show 2 * (((((z-3)/2).toNat+1 : Nat) : Int) + 1) = z + 1
      omega
    rw [c0, c1, Int.sub_add_cancel] at k
    omega

end Window

/-! ## The charges in the tight case -/

/-- **The interface charge.** In the tight case let i be a large column and z an adjacent odd column of distance at least three
whose other even neighbour 2z - i is not large. Then the link count is at least 2 J i - 1. The interface may be interior. -/
theorem tight_interface_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (i z : Int) (hi : LargeColumn u v i) (hz : z = i-1 ∨ z = i+1)
    (hfar : z ≤ -3 ∨ 3 ≤ z) (hsmall : ¬ LargeColumn u v (2*z-i)) :
    2 * columnLevel u v i ≤ linkCount u v i z + 1 := by
  have he := hi.2.1
  have lower := link_lower u v huv h i z he hi.1 hz
  have upper := link_le_alone_add_south u v (Nat.le_of_lt huv) i z
  have south := tight_south u v hu hv huv h ht z (by omega) hfar
  have zero := (level_large u v (2*z-i)).2 (by omega) (by omega) hsmall
  rcases hz with hz | hz
  · rw [show 2*z-i = z-1 by omega] at zero
    rw [zero, show z+1 = i by omega] at south
    omega
  · rw [show 2*z-i = z+1 by omega] at zero
    rw [zero, show z-1 = i by omega] at south
    omega

/-- **The near charge.** In the tight case, at a near end i of distance at least four, the link count is at least 2 J i - 1 and
at most the number of double visits to the origin in the block that points away from i. -/
theorem tight_near_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (i z : Int) (hn : NearLargeColumn u v i z) (hd : i ≤ -4 ∨ 4 ≤ i) :
    2 * columnLevel u v i ≤ linkCount u v i z + 1 ∧
    linkCount u v i z ≤ lapTally u (blockDouble (0,0) (rayBlock (-i))) (v-u) := by
  refine ⟨?_, near_link_charge u v hu hv huv h i z hn hd⟩
  obtain ⟨hl, hside⟩ := hn
  refine tight_interface_charge u v hu hv huv h ht i z hl ?_ ?_ fun l => ?_
  · rcases hside with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
  · rcases hside with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
  · rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · have := hm _ l (by omega)
      omega
    · have := hm _ l (by omega)
      omega

/-- **The outer charge.** In the tight case, at an outer end i with all large columns on its ray, the link count is at least
2 J i - 1 and at most the number of double visits to the origin in the block that points towards i. -/
theorem tight_outer_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (i z : Int) (ho : OuterLargeColumn u v i z)
    (hone : ∀ k : Int, LargeColumn u v k → rayBlock k = rayBlock i) :
    2 * columnLevel u v i ≤ linkCount u v i z + 1 ∧
    linkCount u v i z ≤ lapTally u (blockDouble (0,0) (rayBlock i)) (v-u) := by
  refine ⟨?_, outer_link_charge u v hu hv huv h i z ho hone⟩
  obtain ⟨hl, hside⟩ := ho
  refine tight_interface_charge u v hu hv huv h ht i z hl ?_ ?_ fun l => ?_
  · rcases hside with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
  · rcases hside with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
  · rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · have := hm _ l
      omega
    · have := hm _ l
      omega

/-- **Both blocks are charged.** In the tight case with both columns at distance two of level zero, the origin has a double
visit in each block. With large columns on both rays the two near ends are charged. With one occupied ray the near and the
outer end of that ray are charged, and these may be the same column. -/
theorem tight_origin_charges (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (ht : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2))
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    0 < lapTally u (blockDouble (0,0) .left) (v-u) ∧
    0 < lapTally u (blockDouble (0,0) .right) (v-u) := by
  have near : ∀ i z : Int, NearLargeColumn u v i z →
      0 < lapTally u (blockDouble (0,0) (rayBlock (-i))) (v-u) := fun i z hn => by
    have pos := (level_large u v i).1 hn.1
    have he := hn.1.2.1
    have h0 := hn.1.1
    have hW : i ≠ -2 := fun e => by rw [e] at pos; omega
    have hE : i ≠ 2 := fun e => by rw [e] at pos; omega
    have c := tight_near_charge u v hu hv huv h ht i z hn (by omega)
    omega
  have outer : ∀ i z : Int, OuterLargeColumn u v i z → (∀ k : Int, LargeColumn u v k → rayBlock k = rayBlock i) →
      0 < lapTally u (blockDouble (0,0) (rayBlock i)) (v-u) := fun i z ho hone => by
    have pos := (level_large u v i).1 ho.1
    have c := tight_outer_charge u v hu hv huv h ht i z ho hone
    omega
  obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
  have hw0 := hw.1
  refine ⟨?_, ?_⟩
  · by_cases hex : ∃ k : Int, LargeColumn u v k ∧ 0 < k
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).2 hk0
      have c := near i z hn
      rw [rayBlock_neg (by omega)] at c
      exact c
    · have neg : ∀ k : Int, LargeColumn u v k → k < 0 := fun k hk => by
        have := hk.1
        have : ¬ 0 < k := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).1 (neg w hw)
      have c := outer i z ho fun k hk => by rw [rayBlock_neg (neg k hk), rayBlock_neg hi]
      rw [rayBlock_neg hi] at c
      exact c
  · by_cases hex : ∃ k : Int, LargeColumn u v k ∧ k < 0
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).1 hk0
      have c := near i z hn
      rw [rayBlock_pos (by omega)] at c
      exact c
    · have pos : ∀ k : Int, LargeColumn u v k → 0 < k := fun k hk => by
        have := hk.1
        have : ¬ k < 0 := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).2 (pos w hw)
      have c := outer i z ho fun k hk => by rw [rayBlock_pos (pos k hk), rayBlock_pos hi]
      rw [rayBlock_pos hi] at c
      exact c

/-! ## The origin weights and the separation -/

/-- The three conclusions together, from the real counts. -/
private theorem rise_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 * ((rayRises u v true + rayRises u v false) + 1) ≤ edgeWeight u v ⟨(0,0),Side.west⟩ ∧
    4 * ((rayRises u v true + rayRises u v false) + 1) ≤ edgeWeight u v ⟨(0,0),Side.east⟩ ∧
    8 * (rayRises u v true + rayRises u v false) + 4 ≤ v - u := by
  have hle := Nat.le_of_lt huv
  have off : ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have same : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) := by
    rw [field_eq_toggle u v hu hv h]
    exact toggleOn_of_not _ off
  have origin := origin_double_counts u v hle same
  have four := off_mask_four_dvd u v hu hv huv h 0 off
  have outW : edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) := by
    have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
    exact w
  have outE : edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
    have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
    exact e
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  have sW := PlateauEighteenLap.west_marked_spacing u v hu hv huv h
  have sE := PlateauEighteenLap.east_marked_spacing u v hu hv huv h
  rw [outW] at pW sW sE
  rw [outE] at pE sW sE
  exact origin_arithmetic origin.1 origin.2
    (ray_crossings_balance u v hu hv huv h (-2) 2 (by decide) (by decide))
    (two_ray_rises_bound u v hu hv huv h)
    (by omega) (by omega) (by omega) (by omega)
    (west_orientation_bounds u v hle).2.1 (east_orientation_bounds u v hle).2.1 four.2 four.1
    (tight_origin_charges u v hu hv huv h)

/-- **The origin weights.** Each horizontal weight of the origin is at least 4(V + 1), where V is the sum of the level rises on
the two rays. -/
theorem origin_rise_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 * ((rayRises u v true + rayRises u v false) + 1) ≤ edgeWeight u v ⟨(0,0),Side.west⟩ ∧
    4 * ((rayRises u v true + rayRises u v false) + 1) ≤ edgeWeight u v ⟨(0,0),Side.east⟩ :=
  have b := rise_bounds u v hu hv huv h
  ⟨b.1, b.2.1⟩

/-- **The separation bound.** The separation v - u is at least 8V + 4, where V is the sum of the level rises on the two
rays. -/
theorem general_rise_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    8 * (rayRises u v true + rayRises u v false) + 4 ≤ v - u :=
  (rise_bounds u v hu hv huv h).2.2

end TurmiteLean.Highways.PlateauBoundary
