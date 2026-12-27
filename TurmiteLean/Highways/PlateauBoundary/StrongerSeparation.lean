import TurmiteLean.Highways.PlateauBoundary.MarkedDoubles

/-!
# The strengthened separation bound D ≥ 8V + 6

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u. Weights and tallies cover
the laps of [u, v), and columns are signed physical `Int` coordinates on row zero.

**Notation.**
* V = `rayRises u v true + rayRises u v false`, the sum of the level rises on the west and east rays, where the first rise on
  each ray is from a fictitious level zero. Rises and descents are arbitrary.
* a = `columnLevel u v (-2)`, b = `columnLevel u v 2` and s = a + b.
* F is the sum of the tallies of `CrossesRay (-2)` and `CrossesRay 2`.
* x and y are the tallies of the marks at (-1, 0) and (1, 0), that is, of the double visits from the blocks `left` and `right`
  respectively, and T = x + y.
* d is the number of double visits to the origin, from either block.

**Result.** `strengthened_general_rise_bound`: 8V + 6 ≤ D. This improves the constant 4 of `general_rise_bound`.

**Route.** The inputs are
* 2F + d + 12s = D + 4T, from `ray_crossings_balance`;
* 4V ≤ F + 2s, from `two_ray_rises_bound`;
* 2T ≤ d, from `general_marked_double_bound`;
* x ≤ 2a, y ≤ 2b, x ≤ s and y ≤ s, from the paired outward bounds and the marked spacing, as the outward weights are 4a and 4b;
* 8V + 8 ≤ D + d, as D + d is the sum of the two horizontal weights of the origin, and each is at least 4(V + 1);
* 4V + 2 ≤ F if s = 0, from `zero_rise_gap`.

If s = 0, then T = 0 and the balance gives 8V + 4 + d ≤ D. Adding the origin bound cancels d and gives 8V + 6 ≤ D.
If s > 0, the first three inputs give 8V + 8s ≤ D + 2T. For a ≥ 1 use x ≤ s and y ≤ 2b, so D ≥ 8V + 6a + 2b. For b ≥ 1 use
x ≤ 2a and y ≤ s, so D ≥ 8V + 2a + 6b. No parity rounding is used.

**Scope.** The only hypotheses are that u and v are odd, u < v, and the return data agree. Nothing is assumed about levels,
contiguity of large columns, tightness, weights, the return mask or the size of D. The bound is a necessary condition. It is
not shown here that such a pair of returns exists or that equality is attained.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The linear arithmetic of the route, in the notation of the module header. -/
private theorem separation_arithmetic {D V F a b x y d : Nat}
    (balance : 2 * F + d + 12 * (a + b) = D + 4 * (x + y))
    (rises : 4 * V ≤ F + 2 * (a + b))
    (marked : 2 * (x + y) ≤ d)
    (xa : x ≤ 2 * a) (yb : y ≤ 2 * b) (xs : x ≤ a + b) (ys : y ≤ a + b)
    (origin : 8 * V + 8 ≤ D + d)
    (gap : a + b = 0 → 4 * V + 2 ≤ F) :
    8 * V + 6 ≤ D := by
  by_cases hs : a + b = 0
  · have g := gap hs
    omega
  · by_cases ha : a = 0
    · omega
    · omega

/-- D + d is the sum of the two horizontal weights of the origin, so it is at least 8V + 8. -/
private theorem origin_separation (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    8 * (rayRises u v true + rayRises u v false) + 8 ≤ (v-u) +
      (lapTally u (blockDouble (0,0) .left) (v-u) + lapTally u (blockDouble (0,0) .right) (v-u)) := by
  have off : ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have same : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) := by
    rw [field_eq_toggle u v hu hv h]
    exact toggleOn_of_not _ off
  have counts := origin_double_counts u v (Nat.le_of_lt huv) same
  have weights := origin_rise_bounds u v hu hv huv h
  omega

/-- **The strengthened separation bound.** The separation v - u is at least 8V + 6, where V is the sum of the level rises on
the two rays. -/
theorem strengthened_general_rise_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    8 * (rayRises u v true + rayRises u v false) + 6 ≤ v - u := by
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
  have sW := west_marked_spacing u v hu hv huv h
  have sE := east_marked_spacing u v hu hv huv h
  rw [outW] at pW sW sE
  rw [outE] at pE sW sE
  exact separation_arithmetic
    (ray_crossings_balance u v hu hv huv h (-2) 2 (by decide) (by decide))
    (two_ray_rises_bound u v hu hv huv h)
    (general_marked_double_bound u v hu hv huv h)
    (by omega) (by omega) (by omega) (by omega)
    (origin_separation u v hu hv huv h)
    (zero_rise_gap u v hu hv huv h)

end TurmiteLean.Highways.PlateauBoundary
