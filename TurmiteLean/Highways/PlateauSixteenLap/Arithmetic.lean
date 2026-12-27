import TurmiteLean.Highways.PlateauFourteenLap.FourteenLap
import TurmiteLean.Highways.PlateauSixteenLap.BalanceAndClosure

/-!
# The arithmetic of a hypothetical pair at separation sixteen

**What is counted.** `u` and `v` are odd stages with v = u + 16 and equal blank return data. Every weight and every tally
covers the same half-open interval [u, v): the lap at v is not counted, and rotors are read before the lap in question.
`edgeWeight u v p` is the number of these laps whose curve uses the half-edge p. `blockSingle x b` and `blockDouble x b`
are the laps that start with the rotor b at x and visit x exactly once and exactly twice.

**Order of the entries.** The labels are physical sides and rotors, not the heavier and the lighter side.

* `OriginCounts u v w e dL dR`: the west and the east weight of O = (0, 0), then the double visits to O on laps that start
  there in the block `left` and in the block `right`.
* `WestCounts u v r s H T`: at (-1, 0) the outward (west) weight, the south weight, and the single and the double visits in
  the marked block `left`.
* `EastCounts u v r s H T`: at (1, 0) the outward (east) weight, the south weight, and the single and the double visits in
  the marked block `right`.

At the two neighbours H and T refer to the marked block only, not to both blocks.

**Conditional scope.** All results are necessary conditions on a hypothetical pair. `sixteen_lap_w16_counts` and
`sixteen_lap_w20_counts` also take the sum W of the two origin weights as a hypothesis. It is not shown that such a pair
exists, nor that one does not exist, nor that any of the three alternatives occurs. Nothing is assumed about first
contacts or about a symmetry between the two sides of the history. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The origin: west weight, east weight, double visits in the block `left`, double visits in the block `right`. -/
def OriginCounts (u v w e dL dR : Nat) : Prop :=
  edgeWeight u v ⟨(0,0),Side.west⟩ = w ∧
  edgeWeight u v ⟨(0,0),Side.east⟩ = e ∧
  lapTally u (blockDouble (0,0) .left) (v-u) = dL ∧
  lapTally u (blockDouble (0,0) .right) (v-u) = dR

/-- The cell (-1, 0): outward weight, south weight, single and double visits in the marked block `left`. -/
def WestCounts (u v r s H T : Nat) : Prop :=
  edgeWeight u v ⟨(-1,0),Side.west⟩ = r ∧
  edgeWeight u v ⟨(-1,0),Side.south⟩ = s ∧
  lapTally u (blockSingle (-1,0) .left) (v-u) = H ∧
  lapTally u (blockDouble (-1,0) .left) (v-u) = T

/-- The cell (1, 0): outward weight, south weight, single and double visits in the marked block `right`. -/
def EastCounts (u v r s H T : Nat) : Prop :=
  edgeWeight u v ⟨(1,0),Side.east⟩ = r ∧
  edgeWeight u v ⟨(1,0),Side.south⟩ = s ∧
  lapTally u (blockSingle (1,0) .right) (v-u) = H ∧
  lapTally u (blockDouble (1,0) .right) (v-u) = T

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

/-! ## Numerical form of the constraints at one neighbour -/

/-- The constraints at a neighbour: a is the weight of the side of O towards it, r the outward weight, s the south weight,
H and T the single and double visits in the marked block, and d the double visits to O in the opposite block. -/
private def SideArith (a d r s H T : Nat) : Prop :=
  2 * H + 4 * T = a + r ∧ s = H + r ∧ 2 * T ≤ r ∧ T ≤ d ∧ 4 ∣ r

private theorem west_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    SideArith (edgeWeight u v ⟨(0,0),Side.west⟩) (lapTally u (blockDouble (0,0) .right) (v-u))
      (edgeWeight u v ⟨(-1,0),Side.west⟩) (edgeWeight u v ⟨(-1,0),Side.south⟩)
      (lapTally u (blockSingle (-1,0) .left) (v-u)) (lapTally u (blockDouble (-1,0) .left) (v-u)) := by
  have hle := Nat.le_of_lt huv
  have hx := west_off u v hu hv h
  have c := west_neighbour_counts u v hle (symbol_eq u v hu hv h _ hx)
  have t := blockVisit_tally_split u (v-u) (-1,0) .left
  refine ⟨?_, ?_, west_paired_outward_bound u v hu hv huv h, (west_orientation_bounds u v hle).2.1,
    (off_mask_four_dvd u v hu hv huv h (-1) hx).2⟩
  · omega
  · omega

private theorem east_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) :
    SideArith (edgeWeight u v ⟨(0,0),Side.east⟩) (lapTally u (blockDouble (0,0) .left) (v-u))
      (edgeWeight u v ⟨(1,0),Side.east⟩) (edgeWeight u v ⟨(1,0),Side.south⟩)
      (lapTally u (blockSingle (1,0) .right) (v-u)) (lapTally u (blockDouble (1,0) .right) (v-u)) := by
  have hle := Nat.le_of_lt huv
  have hx := east_off u v hu hv h
  have c := east_neighbour_counts u v hle (symbol_eq u v hu hv h _ hx)
  have t := blockVisit_tally_split u (v-u) (1,0) .right
  refine ⟨?_, ?_, east_paired_outward_bound u v hu hv huv h, (east_orientation_bounds u v hle).2.1,
    (off_mask_four_dvd u v hu hv huv h 1 hx).1⟩
  · omega
  · omega

/-- At separation 16 the marked single visits of the two neighbours are at most nine together, by a large column. -/
private theorem singles_le_nine (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    lapTally u (blockSingle (-1,0) .left) (v-u) + lapTally u (blockSingle (1,0) .right) (v-u) ≤ 9 := by
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have m := north_plus_singles_le u v hu hv huv h i
  omega

/-- The two double counts of the origin at separation 16. -/
private theorem origin_doubles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    4 * lapTally u (blockDouble (0,0) .right) (v-u) + 32 =
      3 * edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ∧
    4 * lapTally u (blockDouble (0,0) .left) (v-u) + 32 =
      edgeWeight u v ⟨(0,0),Side.west⟩ + 3 * edgeWeight u v ⟨(0,0),Side.east⟩ := by
  have c := origin_double_counts u v (Nat.le_of_lt huv) (symbol_eq u v hu hv h _ (origin_off u v hu hv h))
  omega

/-! ## Numerical lemmas -/

private theorem w16_origin (w e dL dR : Nat) (hW : w + e = 16)
    (h1 : 4 * dR + 32 = 3 * w + e) (h2 : 4 * dL + 32 = w + 3 * e) : w = 8 ∧ e = 8 ∧ dL = 0 ∧ dR = 0 := by
  omega

/-- At W = 16 there are no double visits, so 2H = 8 + r at each neighbour. A nonzero r would give H ≥ 6 there. -/
private theorem w16_sides {r s H T r' s' H' T' : Nat} (hX : SideArith 8 0 r s H T) (hY : SideArith 8 0 r' s' H' T')
    (hH : H + H' ≤ 9) : (r = 0 ∧ s = 4 ∧ H = 4 ∧ T = 0) ∧ (r' = 0 ∧ s' = 4 ∧ H' = 4 ∧ T' = 0) := by
  obtain ⟨a1, a2, -, a4, k, rfl⟩ := hX
  obtain ⟨b1, b2, -, b4, l, rfl⟩ := hY
  omega

private theorem w20_origin (w e dL dR : Nat) (hW : w + e = 20) (dw : 4 ∣ w)
    (h1 : 4 * dR + 32 = 3 * w + e) (h2 : 4 * dL + 32 = w + 3 * e) :
    (w = 12 ∧ e = 8 ∧ dL = 1 ∧ dR = 3) ∨ (w = 8 ∧ e = 12 ∧ dL = 3 ∧ dR = 1) := by
  omega

/-- At W = 20 each neighbour has at least four marked single visits: 2H = (a - 2T) + (r - 2T) ≥ 6, and H is even. -/
private theorem side_singles {a d r s H T : Nat} (h : SideArith a d r s H T)
    (hb : (a = 12 ∧ d = 3) ∨ (a = 8 ∧ d = 1)) : 4 ≤ H ∧ 2 ∣ H := by
  obtain ⟨c, -, p, t, k, rfl⟩ := h
  omega

/-- The heavier side (weight 12, unprimed) and the lighter side (weight 8, primed) at W = 20. -/
private theorem w20_sides {r s H T r' s' H' T' : Nat} (hX : SideArith 12 3 r s H T) (hY : SideArith 8 1 r' s' H' T')
    (hH : H + H' ≤ 9) (hs : s + s' ≤ 14) :
    (r = 4 ∧ s = 8 ∧ H = 4 ∧ T = 2) ∧ (r' = 0 ∧ s' = 4 ∧ H' = 4 ∧ T' = 0) := by
  obtain ⟨m, mk⟩ := side_singles hX (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n, nk⟩ := side_singles hY (Or.inr ⟨rfl, rfl⟩)
  have e : H = 4 := by omega
  have e' : H' = 4 := by omega
  subst e e'
  obtain ⟨a1, a2, a3, -, k, rfl⟩ := hX
  obtain ⟨b1, b2, b3, -, l, rfl⟩ := hY
  omega

/-! ## Separation sixteen -/

/-- **The origin sum.** A large column has Q ≥ 7, so 14 ≤ W ≤ 23, and W is divisible by four. -/
theorem sixteen_lap_origin_sum (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16 ∨
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20 := by
  obtain ⟨i, -, -, hQ⟩ := large_column_exists u v hu hv huv h
  have b := north_plus_origin_bound u v hu hv huv h i
  have n := north_weight_le_half_origin u v hu hv huv h i
  obtain ⟨dE, dW⟩ := off_mask_four_dvd u v hu hv huv h 0 (origin_off u v hu hv h)
  omega

/-- **The case W = 16.** Both origin weights are 8, there are no double visits in the counted blocks, and each neighbour
has outward weight 0, south weight 4 and four marked single visits. -/
theorem sixteen_lap_w16_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 16) :
    OriginCounts u v 8 8 0 0 ∧ WestCounts u v 0 4 4 0 ∧ EastCounts u v 0 4 4 0 := by
  have hO := origin_doubles u v hu hv huv h16 h
  have hX := west_side u v hu hv huv h
  have hY := east_side u v hu hv huv h
  have hH := singles_le_nine u v hu hv huv h16 h
  obtain ⟨w8, e8, L0, R0⟩ := w16_origin _ _ _ _ hW hO.1 hO.2
  rw [w8, R0] at hX
  rw [e8, L0] at hY
  exact ⟨⟨w8, e8, L0, R0⟩, w16_sides hX hY hH⟩

/-- **The case W = 20.** One origin weight is 12 and the other 8. The first alternative has the heavier side west, the
second east. The neighbour on the heavier side has outward weight 4 and two marked double visits. -/
theorem sixteen_lap_w20_counts (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v)
    (hW : edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ = 20) :
    (OriginCounts u v 12 8 1 3 ∧ WestCounts u v 4 8 4 2 ∧ EastCounts u v 0 4 4 0) ∨
    (OriginCounts u v 8 12 3 1 ∧ WestCounts u v 0 4 4 0 ∧ EastCounts u v 4 8 4 2) := by
  have hO := origin_doubles u v hu hv huv h16 h
  have dO := (off_mask_four_dvd u v hu hv huv h 0 (origin_off u v hu hv h)).2
  have hX := west_side u v hu hv huv h
  have hY := east_side u v hu hv huv h
  have hH := singles_le_nine u v hu hv huv h16 h
  have hs : edgeWeight u v ⟨(-1,0),Side.south⟩ + edgeWeight u v ⟨(1,0),Side.south⟩ ≤ 14 := by
    have := neighbour_south_bound u v hu hv huv h
    omega
  rcases w20_origin _ _ _ _ hW dO hO.1 hO.2 with ⟨w12, e8, L1, R3⟩ | ⟨w8, e12, L3, R1⟩
  · rw [w12, R3] at hX
    rw [e8, L1] at hY
    exact Or.inl ⟨⟨w12, e8, L1, R3⟩, w20_sides hX hY hH hs⟩
  · rw [w8, R1] at hX
    rw [e12, L3] at hY
    have k := w20_sides hY hX (by rw [Nat.add_comm]; exact hH) (by rw [Nat.add_comm]; exact hs)
    exact Or.inr ⟨⟨w8, e12, L3, R1⟩, k.2, k.1⟩

/-- **The three alternatives** for a hypothetical pair at separation 16. -/
theorem sixteen_lap_cases (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    (OriginCounts u v 8 8 0 0 ∧ WestCounts u v 0 4 4 0 ∧ EastCounts u v 0 4 4 0) ∨
    (OriginCounts u v 12 8 1 3 ∧ WestCounts u v 4 8 4 2 ∧ EastCounts u v 0 4 4 0) ∨
    (OriginCounts u v 8 12 3 1 ∧ WestCounts u v 0 4 4 0 ∧ EastCounts u v 4 8 4 2) := by
  rcases sixteen_lap_origin_sum u v hu hv huv h16 h with hW | hW
  · exact Or.inl (sixteen_lap_w16_counts u v hu hv huv h16 h hW)
  · exact Or.inr (sixteen_lap_w20_counts u v hu hv huv h16 h hW)

/-- **North weights.** Each alternative has four marked single visits at both neighbours, so every column of row zero has
north weight at most eight. -/
theorem sixteen_lap_north_le_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) (i : Int) :
    edgeWeight u v ⟨(i,0),Side.north⟩ ≤ 8 := by
  have hH : lapTally u (blockSingle (-1,0) .left) (v-u) = 4 ∧ lapTally u (blockSingle (1,0) .right) (v-u) = 4 := by
    rcases sixteen_lap_cases u v hu hv huv h16 h with ⟨-, hX, hY⟩ | ⟨-, hX, hY⟩ | ⟨-, hX, hY⟩ <;>
      exact ⟨hX.2.2.1, hY.2.2.1⟩
  have m := north_plus_singles_le u v hu hv huv h i
  omega

end TurmiteLean.Highways.PlateauSixteenLap
