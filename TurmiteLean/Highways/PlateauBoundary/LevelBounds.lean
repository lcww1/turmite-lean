import TurmiteLean.Highways.PlateauBoundary.TwoRayBound

/-!
# Two bounds on the levels of even columns

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u, which is even. Columns are
signed physical `Int` coordinates on row zero. The level of a column i is `columnLevel u v i`, its north weight plus one,
divided by eight and rounded down.

**Results.**
* `two_ray_level_bound`: 10(k + l) ≤ D for the levels k and l of any even columns i < 0 < j. This removes the 2 from
  `two_ray_bound`.
* `column_level_bound`: 44M ≤ 3D for the level M of any nonzero even column, on either ray.

**Notation.** X is a ray and Y the opposite one. The columns at distance two on X and Y have levels a and b, and s = a + b.
F_X and F_Y count the laps with an active crossing on X and on Y, and F = F_X + F_Y. S_X and S_Y are the south weights of the
neighbours of the origin. x and y are the double visits to the neighbour on X and on Y in the block of its own ray (`left` on
the west, `right` on the east), and T = x + y. d_X and d_Y are the double visits to the origin in the blocks of X and Y. W is
the west weight of the origin.

**Route for the first bound.** X is the west ray. As D is even, a violation forces 10(k + l) = D + 2. The deficit form of the
earlier bound then gives x = 2a and y = 2b, and the balance makes the level bounds and directional cuts on both rays
equalities. Hence d_Y + 1 = 2k and d_X + 1 = 2l, and the origin counts give W + 2 = 8k + 4l. The west neighbour satisfies
2S_X + 4x = W + 12a, so S_X + 1 = 4k + 2l + 2a. This is impossible because S_X is even.

**Route for the second bound.** X is the ray of the column. F is even because D, S_X and S_Y are. Three inequalities are used.
1. The general omission inequality and the total give 8M ≤ F + 4s + 1, and 8M ≤ F + 4s as F is even.
2. The directional cut and F_Y ≥ 2b give 6M + 2b + x ≤ F + 1 + 4a + d_Y.
3. x ≤ 2a, y ≤ 2b and x ≤ s give 3T ≤ 4a + 8b.

With the balance, y ≤ d_X and x ≤ d_Y they give 44M ≤ 3D + 2. A violation forces equality here and in inequality (2),
with d_Y = x. Then 6M + 2b = F + 1 + 4a, which is impossible because F is even.

**Scope.** Both bounds are necessary conditions on a pair of returns with equal data. It is not shown that such a pair exists
or that equality is attained. The levels may be zero and the columns unvisited, neither column is assumed to be extremal, and
D is arbitrary.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-! ## The arithmetic -/

/-- The parity step for two rays. X is the west ray, W and E are the horizontal weights of the origin and S is the south
weight of the west neighbour. -/
private theorem two_ray_arithmetic {D k l a b FX FY x y dX dY W E S : Nat}
    (hD : D % 2 = 0) (hS : S % 2 = 0)
    (bound : 10 * (k + l) ≤ D + 2)
    (deficit : 10 * (k + l) + 6 * (a + b) ≤ D + 2 + 3 * (x + y))
    (balance : 2 * (FX + FY) + (dX + dY) + 12 * (a + b) = D + 4 * (x + y))
    (hx : x ≤ 2 * a) (hy : y ≤ 2 * b)
    (lX : 4 * k ≤ FX + 2 * a) (lY : 4 * l ≤ FY + 2 * b)
    (cX : 6 * k + x ≤ FX + 1 + 4 * a + dY) (cY : 6 * l + y ≤ FY + 1 + 4 * b + dX)
    (oY : 4 * dY + 2 * D = 3 * W + E) (oX : 4 * dX + 2 * D = W + 3 * E)
    (west : 2 * S + 4 * x = W + 12 * a) : 10 * (k + l) ≤ D := by
  refine Nat.le_of_not_lt fun violation => ?_
  have tight : 10 * (k + l) = D + 2 := by omega
  have ex : x = 2 * a := by omega
  have ey : y = 2 * b := by omega
  have eY : dY + 1 = 2 * k := by omega
  have eX : dX + 1 = 2 * l := by omega
  have origin : 2 * W + dX = D + 3 * dY := by omega
  have eW : W + 2 = 8 * k + 4 * l := by omega
  have odd : S + 1 = 4 * k + 2 * l + 2 * a := by omega
  omega

/-- The parity step for one column, on the ray X. Q is its north weight and M its level. -/
private theorem column_arithmetic {D Q M a b FX FY SX SY x y dX dY : Nat}
    (hD : D % 2 = 0) (hSX : SX % 2 = 0) (hSY : SY % 2 = 0)
    (total : FX + FY + SX + SY = D)
    (balance : 2 * (FX + FY) + (dX + dY) + 12 * (a + b) = D + 4 * (x + y))
    (floor : 8 * M ≤ Q + 1)
    (omission : Q + SX + SY ≤ D + 4 * a + 4 * b)
    (cut : 6 * M + x ≤ FX + 1 + 4 * a + dY)
    (opposite : 4 * b ≤ FY + 2 * b)
    (hx : x ≤ 2 * a) (hy : y ≤ 2 * b) (hs : x ≤ a + b)
    (hX : y ≤ dX) (hY : x ≤ dY) : 44 * M ≤ 3 * D := by
  have even : (FX + FY) % 2 = 0 := by omega
  have north : 8 * M ≤ FX + FY + 4 * (a + b) := by omega
  have cut' : 6 * M + 2 * b + x ≤ FX + FY + 1 + 4 * a + dY := by omega
  have marks : 3 * (x + y) ≤ 4 * a + 8 * b := by omega
  refine Nat.le_of_not_lt fun violation => ?_
  have tight : 44 * M = 3 * D + 2 := by omega
  have eY : dY = x := by omega
  have odd : 6 * M + 2 * b = FX + FY + 1 + 4 * a := by omega
  omega

/-! ## The real counts -/

/-- Off the return mask the symbol at v is that at u. -/
private theorem symbol_eq (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v) (x : Cell)
    (hx : ¬ returnMask u v x) : lapIter v Parity.blank x = lapIter u Parity.blank x := by
  rw [field_eq_toggle u v hu hv h]
  exact toggleOn_of_not _ hx

/-- South weights in row zero are even. -/
private theorem south_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) : edgeWeight u v ⟨(i,0),Side.south⟩ % 2 = 0 :=
  edgeWeight_even u v huv _ (delta_south u v hu hv h i)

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

/-- Each marked double count is at most twice the level at distance two on its own ray. -/
private theorem marked_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    lapTally u (blockDouble (-1,0) .left) (v-u) ≤ 2 * columnLevel u v (-2) ∧
    lapTally u (blockDouble (1,0) .right) (v-u) ≤ 2 * columnLevel u v 2 := by
  have out := outward_weights u v hu hv huv h
  have w := west_paired_outward_bound u v hu hv huv h
  have e := east_paired_outward_bound u v hu hv huv h
  omega

/-- The level bound and the directional cut for a column on the negative ray. -/
private theorem west_ray (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hi0 : i < 0) :
    4 * columnLevel u v i ≤ lapTally u (CrossesRay i) (v-u) + 2 * columnLevel u v (-2) ∧
    6 * columnLevel u v i + lapTally u (blockDouble (-1,0) .left) (v-u) ≤
      lapTally u (CrossesRay i) (v-u) + 1 + 4 * columnLevel u v (-2) +
        lapTally u (blockDouble (0,0) .right) (v-u) := by
  have l := ray_level_lower u v hu hv huv h i hi (by omega)
  have c := directional_cut u v hu hv huv h i hi (by omega)
  rw [ite_eq_left hi0] at l
  rw [rayBlock_neg hi0, ite_eq_left hi0] at c
  exact ⟨l, c⟩

/-- The level bound and the directional cut for a column on the positive ray. -/
private theorem east_ray (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (j : Int) (hj : j % 2 = 0) (hj0 : 0 < j) :
    4 * columnLevel u v j ≤ lapTally u (CrossesRay j) (v-u) + 2 * columnLevel u v 2 ∧
    6 * columnLevel u v j + lapTally u (blockDouble (1,0) .right) (v-u) ≤
      lapTally u (CrossesRay j) (v-u) + 1 + 4 * columnLevel u v 2 +
        lapTally u (blockDouble (0,0) .left) (v-u) := by
  have l := ray_level_lower u v hu hv huv h j hj (by omega)
  have c := directional_cut u v hu hv huv h j hj (by omega)
  rw [ite_eq_right (by omega : ¬ j < 0)] at l
  rw [rayBlock_pos hj0, ite_eq_right (by omega : ¬ j < 0)] at c
  exact ⟨l, c⟩

/-- The west neighbour satisfies 2S_X + 4x = W + 12a, relating its south weight and marked doubles to W and a. -/
private theorem west_south_weight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * edgeWeight u v ⟨(-1,0),Side.south⟩ + 4 * lapTally u (blockDouble (-1,0) .left) (v-u) =
      edgeWeight u v ⟨(0,0),Side.west⟩ + 12 * columnLevel u v (-2) := by
  have c := west_neighbour_counts u v (Nat.le_of_lt huv)
    (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl)
  have out := (outward_weights u v hu hv huv h).1
  omega

/-! ## The two bounds -/

/-- **Two opposite columns.** For even columns i < 0 < j, ten times the sum of the two levels is at most v - u. -/
theorem two_ray_level_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i j : Int) (hi : i % 2 = 0) (hj : j % 2 = 0) (hi0 : i < 0) (hj0 : 0 < j) :
    10 * (columnLevel u v i + columnLevel u v j) ≤ v - u := by
  have marks := marked_bounds u v hu hv huv h
  have west := west_ray u v hu hv huv h i hi hi0
  have east := east_ray u v hu hv huv h j hj hj0
  have origin := origin_double_counts u v (Nat.le_of_lt huv)
    (symbol_eq u v hu hv h _ fun hx => (mask_ne u v hu hv h 0 hx).1 rfl)
  exact two_ray_arithmetic (by omega) (south_even u v hu hv huv h (-1))
    (two_ray_bound u v hu hv huv h i j hi hj hi0 hj0)
    (two_ray_bound_with_deficit u v hu hv huv h i j hi hj hi0 hj0)
    (ray_crossings_balance u v hu hv huv h i j hi0 hj0)
    marks.1 marks.2 west.1 east.1 west.2 east.2 origin.1 origin.2
    (west_south_weight u v hu hv huv h)

/-- **One column.** For every nonzero even column i, 44 times its level is at most 3(v - u). -/
theorem column_level_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    44 * columnLevel u v i ≤ 3 * (v - u) := by
  have hle := Nat.le_of_lt huv
  have hD : (v - u) % 2 = 0 := by omega
  have sW := south_even u v hu hv huv h (-1)
  have sE := south_even u v hu hv huv h 1
  have out := outward_weights u v hu hv huv h
  have marks := marked_bounds u v hu hv huv h
  have floor : 8 * columnLevel u v i ≤ edgeWeight u v ⟨(i,0),Side.north⟩ + 1 := Nat.mul_div_le _ 8
  have omission := general_omission_inequality u v hu hv huv h i
  rw [out.1, out.2] at omission
  have yX := (east_orientation_bounds u v hle).2.1
  have xY := (west_orientation_bounds u v hle).2.1
  by_cases hi0 : i < 0
  · have spacing := PlateauEighteenLap.west_marked_spacing u v hu hv huv h
    exact column_arithmetic hD sW sE
      (ray_crossings_total u v hle i 2 hi0 (by decide))
      (ray_crossings_balance u v hu hv huv h i 2 hi0 (by decide))
      floor omission (west_ray u v hu hv huv h i hi hi0).2
      (east_ray u v hu hv huv h 2 (by decide) (by decide)).1
      marks.1 marks.2 (by omega) yX xY
  · have hi1 : 0 < i := by omega
    have spacing := PlateauEighteenLap.east_marked_spacing u v hu hv huv h
    have total := ray_crossings_total u v hle (-2) i (by decide) hi1
    have balance := ray_crossings_balance u v hu hv huv h (-2) i (by decide) hi1
    -- The rays are exchanged: X is now the east ray and Y the west ray.
    exact column_arithmetic (D := v - u) (a := columnLevel u v 2) (b := columnLevel u v (-2))
      (FX := lapTally u (CrossesRay i) (v-u)) (FY := lapTally u (CrossesRay (-2)) (v-u))
      (dX := lapTally u (blockDouble (0,0) .right) (v-u)) (dY := lapTally u (blockDouble (0,0) .left) (v-u))
      hD sE sW (by omega) (by omega)
      floor (by omega) (east_ray u v hu hv huv h i hi hi1).2
      (west_ray u v hu hv huv h (-2) (by decide) (by decide)).1
      marks.2 marks.1 (by omega) xY yX

end TurmiteLean.Highways.PlateauBoundary
