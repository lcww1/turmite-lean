import TurmiteLean.Highways.PlateauFourteenLap.GeneralOmission
import TurmiteLean.Highways.PlateauFourteenLap.LargeColumns

/-!
# The combined inequalities and the exclusion of fourteen laps

**What is counted.** `u` and `v` are odd stages with `u < v` and equal blank return data, and D = v - u. `edgeWeight u v p`
is the number of laps `t` of the window `[u, v)`, that is `u ≤ t < v`, whose curve uses the half-edge `p`. `lapTally u P D`
is the number of laps of the same window with the property P. Symbols and curves are read before the lap in question, and the
lap at `v` is not counted. O = (0, 0), X = (-1, 0) and Y = (1, 0). Q is the north weight of (i, 0) for an arbitrary integer
i, and W is the sum of the west and east weights of O. `blockSingle x b` and `blockDouble x b` are the laps that start with
the rotor b at x and visit x exactly once and exactly twice. The marked block is `left` at X and `right` at Y, and the
outward side is the west side of X and the east side of Y.

**General bounds.** `north_plus_origin_bound` (Q + W + 2 ≤ 2D) and `three_north_bound` (3Q + 2 ≤ 2D) hold at every
separation and at every column, on the return mask or off it. The outward weights of X and Y may be nonzero.

**Conditional intermediate results.** The three results `fourteen_lap_origin_sum`, `fourteen_lap_w16_counts` and
`fourteen_lap_w16_north_le_six` describe a hypothetical pair at separation 14. The last two also take W = 16 as a hypothesis
and are proved directly from it. Since `fourteen_lap_exclusion` shows that there is no such pair, they are steps of its
proof and not statements about an actual history. None of them uses the exclusion.

**Scope.** Distinct odd returns with equal blank data are at least sixteen laps apart. It is not shown that such a pair
exists, that the separation 16 is attained or that any larger separation is excluded. Nothing is asserted about first
contacts, repetition of the full state or growth. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauFourteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap PlateauSeparation PlateauFirstContact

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

/-! ## The counts at the two neighbours

With H the single and T the double visits in the marked block, r the outward weight, s the south weight and w the weight of
the side of O towards the neighbour: 2H + 4T = w + r, s = H + r and 2T ≤ r. -/

private theorem west_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockSingle (-1,0) .left) (v-u) + 4 * lapTally u (blockDouble (-1,0) .left) (v-u) =
      edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(-1,0),Side.west⟩ ∧
    edgeWeight u v ⟨(-1,0),Side.south⟩ =
      lapTally u (blockSingle (-1,0) .left) (v-u) + edgeWeight u v ⟨(-1,0),Side.west⟩ ∧
    2 * lapTally u (blockDouble (-1,0) .left) (v-u) ≤ edgeWeight u v ⟨(-1,0),Side.west⟩ := by
  have c := west_neighbour_counts u v (Nat.le_of_lt huv) (symbol_eq u v hu hv h _ (west_off u v hu hv h))
  have t := blockVisit_tally_split u (v-u) (-1,0) .left
  have p := west_paired_outward_bound u v hu hv huv h
  omega

private theorem east_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    2 * lapTally u (blockSingle (1,0) .right) (v-u) + 4 * lapTally u (blockDouble (1,0) .right) (v-u) =
      edgeWeight u v ⟨(0,0),Side.east⟩ + edgeWeight u v ⟨(1,0),Side.east⟩ ∧
    edgeWeight u v ⟨(1,0),Side.south⟩ =
      lapTally u (blockSingle (1,0) .right) (v-u) + edgeWeight u v ⟨(1,0),Side.east⟩ ∧
    2 * lapTally u (blockDouble (1,0) .right) (v-u) ≤ edgeWeight u v ⟨(1,0),Side.east⟩ := by
  have c := east_neighbour_counts u v (Nat.le_of_lt huv) (symbol_eq u v hu hv h _ (east_off u v hu hv h))
  have t := blockVisit_tally_split u (v-u) (1,0) .right
  have p := east_paired_outward_bound u v hu hv huv h
  omega

/-! ## The general bounds -/

/-- **Combined inequality.** At every separation D and every column i, the north weight of (i, 0) plus the west and east
weights of the origin plus 2 is at most 2D. -/
theorem north_plus_origin_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ +
      (edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩) + 2 ≤ 2 * (v-u) := by
  have cX := west_counts u v hu hv huv h
  have cY := east_counts u v hu hv huv h
  -- At each neighbour the single visits and the south uses together cover the origin side.
  have kX : edgeWeight u v ⟨(0,0),Side.west⟩ ≤
      lapTally u (blockSingle (-1,0) .left) (v-u) + edgeWeight u v ⟨(-1,0),Side.south⟩ := by
    clear cY; omega
  have kY : edgeWeight u v ⟨(0,0),Side.east⟩ ≤
      lapTally u (blockSingle (1,0) .right) (v-u) + edgeWeight u v ⟨(1,0),Side.south⟩ := by
    clear cX; omega
  have m := north_plus_singles_le u v hu hv huv h i
  have s := neighbour_south_bound u v hu hv huv h
  clear cX cY
  omega

/-- **North bound.** At every separation D and every column i, three times the north weight of (i, 0) plus 2 is at
most 2D. -/
theorem three_north_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) :
    3 * edgeWeight u v ⟨(i,0),Side.north⟩ + 2 ≤ 2 * (v-u) := by
  have b := north_plus_origin_bound u v hu hv huv h i
  have n := north_weight_le_half_origin u v hu hv huv h i
  omega

/-! ## Separation fourteen -/

/-- At separation 14 a large column has Q ≥ 7, so 14 ≤ W ≤ 19, and W is divisible by four. -/
theorem fourteen_lap_origin_sum (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h14 : v = u + 14) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16 := by
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have b := north_plus_origin_bound u v hu hv huv h i
  have n := north_weight_le_half_origin u v hu hv huv h i
  obtain ⟨dE, dW⟩ := off_mask_four_dvd u v hu hv huv h 0 (origin_off u v hu hv h)
  omega

/-- The origin at D = 14 and W = 16: both weights are 8 and there is one double visit in each block. -/
private theorem w16_origin (w e R L D : Nat) (hD : D = 14) (hW : w + e = 16) (dw : 4 ∣ w)
    (h1 : 4 * R + 2 * D = 3 * w + e) (h2 : 4 * L + 2 * D = w + 3 * e) : w = 8 ∧ e = 8 ∧ R = 1 ∧ L = 1 := by
  omega

/-- A neighbour whose origin side has weight 8 and which has at most one double visit has at least four single visits. If
there is a double visit, then the outward weight is at least 2, hence at least 4. -/
private theorem w16_neighbour (H T w r : Nat) (hw : w = 8) (hT : T ≤ 1) (hc : 2 * H + 4 * T = w + r)
    (hp : 2 * T ≤ r) (hr : 4 ∣ r) : 4 ≤ H := by
  rcases (show T = 0 ∨ T = 1 by omega) with h0 | h1
  · omega
  · have r4 : 4 ≤ r := by omega
    omega

/-- **The case W = 16.** At separation 14 with W = 16 the origin has west and east weight 8 and one double visit in each
block, and each neighbour has at least four single visits in its marked block. -/
theorem fourteen_lap_w16_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h14 : v = u + 14) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    edgeWeight u v ⟨(0,0),Side.west⟩ = 8 ∧ edgeWeight u v ⟨(0,0),Side.east⟩ = 8 ∧
    lapTally u (blockDouble (0,0) .right) (v-u) = 1 ∧
    lapTally u (blockDouble (0,0) .left) (v-u) = 1 ∧
    4 ≤ lapTally u (blockSingle (-1,0) .left) (v-u) ∧
    4 ≤ lapTally u (blockSingle (1,0) .right) (v-u) := by
  have hle := Nat.le_of_lt huv
  have oO := origin_off u v hu hv h
  have dO := (off_mask_four_dvd u v hu hv huv h 0 oO).2
  have cO := origin_double_counts u v hle (symbol_eq u v hu hv h _ oO)
  obtain ⟨w8, e8, R1, L1⟩ := w16_origin _ _ _ _ (v-u) (by omega) hW dO cO.1 cO.2
  -- A double visit to a neighbour needs a double visit to the origin in the opposite block.
  have tX := (west_orientation_bounds u v hle).2.1
  have tY := (east_orientation_bounds u v hle).2.1
  rw [R1] at tX
  rw [L1] at tY
  have dX := (off_mask_four_dvd u v hu hv huv h (-1) (west_off u v hu hv h)).2
  have dY := (off_mask_four_dvd u v hu hv huv h 1 (east_off u v hu hv h)).1
  obtain ⟨cX, -, pX⟩ := west_counts u v hu hv huv h
  obtain ⟨cY, -, pY⟩ := east_counts u v hu hv huv h
  exact ⟨w8, e8, R1, L1, w16_neighbour _ _ _ _ w8 tX cX pX dX, w16_neighbour _ _ _ _ e8 tY cY pY dY⟩

/-- At separation 14 with W = 16 every column of row zero has north weight at most six. -/
theorem fourteen_lap_w16_north_le_six (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h14 : v = u + 14) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 6 := by
  obtain ⟨-, -, -, -, hX, hY⟩ := fourteen_lap_w16_counts u v hu hv huv h14 h hW
  have m := north_plus_singles_le u v hu hv huv h i
  omega

/-- **Exclusion.** Two odd returns fourteen laps apart do not have equal data. -/
theorem fourteen_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h14 : v = u + 14) :
    ¬ BlankReturnDataEq u v := by
  intro h
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have hW := fourteen_lap_origin_sum u v hu hv huv h14 h
  have h6 := fourteen_lap_w16_north_le_six u v hu hv huv h14 h hW i
  omega

/-- **Lower bound.** Two different odd returns with equal data are at least sixteen laps apart. -/
theorem gap_sixteen (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    u + 16 ≤ v := by
  have g := gap_fourteen u v hu hv huv h
  have e : v ≠ u + 14 := fun e => fourteen_lap_exclusion u v hu hv huv e h
  omega

end TurmiteLean.Highways.PlateauFourteenLap
