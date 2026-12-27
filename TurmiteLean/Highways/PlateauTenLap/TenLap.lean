import TurmiteLean.Highways.PlateauTenLap.OneSidedEight

/-!
# Separation ten is impossible

Let A be west or east, B the opposite side, O = (0, 0) the origin, X the neighbour of O toward A and Y the neighbour
toward B. A weight `edgeWeight u v p` counts the laps of [u, v) whose curve contains the half-edge p.

For every window u ≤ v of the blank history:

* `west_loop_window_bound`, `east_loop_window_bound`: if the symbols of O and of Y at v are those at u, and the outward
  side A of X has weight 0, then for every column i

      (v - u) + 4 · weight (X, south) + 2 · weight ((i, 0), north) ≤ 6 · weight (O, A) + weight (O, B).

  No parity of u or v, no equality of return data and no mask is assumed. The two hypotheses on symbols concern only
  O and Y.

For odd returns u < v of the blank history:

* `ten_lap_west_four_impossible`, `ten_lap_east_four_impossible`: the case left open by `ten_lap_one_sided_weights`
  does not occur; there the bound would read 34 ≤ 32.
* `ten_lap_exclusion`: returns with v = u + 10 do not have equal return data.
* `gap_twelve`: odd returns u < v with equal return data satisfy u + 12 ≤ v.

**Scope.** `gap_twelve` is a necessary condition. Whether two odd returns with equal data exist is not addressed, nor
whether separation twelve occurs, so the bound is not claimed to be sharp. No stage is evaluated.

**Route.** Each symbol gets a potential in {0, 1, 2}. A cell with m visits on a lap gains m if its symbol lies in the
block {0, 1} (A west) or {2, 3} (A east), and loses m otherwise; for m = 2 this uses that double visits start at even
symbols. In terms of the potentials of O and Y the bound holds on every single lap. In the block for A, O pairs south
with A. If moreover the south side of X is used, X pairs it with its inward side, and the reflected loop through X leaves
all north sides of row zero unused. In the other block O pairs south with B, and if Y pairs its inward side with south,
the reflected loop through Y does the same. Summing over the window, the potentials cancel by the hypotheses at the two
ends. The orientations are proved separately from the rotor table; no left-right symmetry of the history is used.
-/

namespace TurmiteLean.Highways.PlateauTenLap
open TurmiteLean.Parity PlateauSeparation PlateauSixLap PlateauRowZero PlateauEightLap

/-! ## The potentials -/

/-- The potential for A west: 0, 1, 2, 1 at the symbols 0, 1, 2, 3. -/
private def westPot (a : Symbol) : Nat := if a = 0 then 0 else if a = 2 then 2 else 1

/-- The potential for A east: 2, 1, 0, 1 at the symbols 0, 1, 2, 3. -/
private def eastPot (a : Symbol) : Nat := if a = 0 then 2 else if a = 2 then 0 else 1

private theorem westPot_table : ∀ (a : Symbol) (m : Fin 3), (m.val = 2 → parity a = 0) →
    (a.val < 2 ∧ westPot (a + increment m.val) = westPot a + m.val) ∨
    (2 ≤ a.val ∧ westPot (a + increment m.val) + m.val = westPot a) := by decide

private theorem eastPot_table : ∀ (a : Symbol) (m : Fin 3), (m.val = 2 → parity a = 0) →
    (2 ≤ a.val ∧ eastPot (a + increment m.val) = eastPot a + m.val) ∨
    (a.val < 2 ∧ eastPot (a + increment m.val) + m.val = eastPot a) := by decide

/-- A double visit starts at an even symbol. -/
private theorem vis_two_even (u k : Nat) (x : Cell) (h : vis u k x = 2) :
    parity (lapIter (u+k) Parity.blank x) = 0 :=
  stageH1 Parity.blank blank_blockAligned (u+k) x h

/-- One lap changes the west potential of a cell by its visit count, up in the block {0, 1} and down in {2, 3}. -/
private theorem westPot_step (u k : Nat) (x : Cell) :
    ((lapIter (u+k) Parity.blank x).val < 2 ∧
      westPot (lapIter (u+(k+1)) Parity.blank x) = westPot (lapIter (u+k) Parity.blank x) + vis u k x) ∨
    (2 ≤ (lapIter (u+k) Parity.blank x).val ∧
      westPot (lapIter (u+(k+1)) Parity.blank x) + vis u k x = westPot (lapIter (u+k) Parity.blank x)) := by
  rw [symbol_step]
  exact westPot_table _ ⟨vis u k x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩ (vis_two_even u k x)

/-- One lap changes the east potential of a cell by its visit count, up in the block {2, 3} and down in {0, 1}. -/
private theorem eastPot_step (u k : Nat) (x : Cell) :
    (2 ≤ (lapIter (u+k) Parity.blank x).val ∧
      eastPot (lapIter (u+(k+1)) Parity.blank x) = eastPot (lapIter (u+k) Parity.blank x) + vis u k x) ∨
    ((lapIter (u+k) Parity.blank x).val < 2 ∧
      eastPot (lapIter (u+(k+1)) Parity.blank x) + vis u k x = eastPot (lapIter (u+k) Parity.blank x)) := by
  rw [symbol_step]
  exact eastPot_table _ ⟨vis u k x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩ (vis_two_even u k x)

/-! ## Tiles and reflected loops on one lap -/

/-- The tile at a symbol of the block {0, 1}. -/
private theorem tiling_low (σ : SymbolField) (x : Cell) (h : (σ x).val < 2) :
    tiling σ x = Tile.ofRotor (oddColour x) .left := by
  have hr : rotorOf (σ x) = .left := by simp [rotorOf, h]
  rw [tiling_apply, hr]

/-- The tile at a symbol of the block {2, 3}. -/
private theorem tiling_high (σ : SymbolField) (x : Cell) (h : 2 ≤ (σ x).val) :
    tiling σ x = Tile.ofRotor (oddColour x) .right := by
  have hr : rotorOf (σ x) = .right := by simp [rotorOf, Nat.not_lt.mpr h]
  rw [tiling_apply, hr]

/-- Paired sides are used on the same laps. -/
private theorem ind_paired (u k : Nat) (x : Cell) {s s' : Side}
    (h : (tiling (lapIter (u+k) Parity.blank) x).mate s = s') : ind u k ⟨x,s'⟩ = ind u k ⟨x,s⟩ := by
  subst h
  exact gammaIndicator_mate _ x s

/-- If the south side of a cell is used and the side s' is not, then the side opposite to s' is paired with south. -/
private theorem inward_mate_south (u k : Nat) (x : Cell) (s' : Side) (hs' : s' = Side.west ∨ s' = Side.east)
    (hout : ind u k ⟨x,s'⟩ = 0) (hs : ind u k ⟨x,Side.south⟩ = 1) :
    (tiling (lapIter (u+k) Parity.blank) x).mate s'.opposite = Side.south := by
  have key : ∀ T : Tile, T.mate Side.south = s' ∨ T.mate s'.opposite = Side.south := by
    intro T
    rcases hs' with rfl | rfl <;> cases T <;> decide
  refine (key _).resolve_left fun h => ?_
  have := ind_paired u k x h
  omega

/-- A lap with the reflected loop through (-1, 0) or through (1, 0) uses no north side of row zero. -/
private theorem loop_north_zero (u k : Nat) (h : WestLoopAt (u+k) ∨ EastLoopAt (u+k)) (i : Int) :
    ind u k ⟨(i,0),Side.north⟩ = 0 :=
  (ind_zero_iff u k _).mpr
    (reflected_loop_no_north _ (lapIter_reflect (u+k) _ blank_reflInvariant) h i)

private theorem origin_south (u k : Nat) : ind u k ⟨(0,0),Side.south⟩ = 1 :=
  (ind_one_iff u k _).mpr (onGamma_axis _)

/-! ## The inequality on one lap -/

/-- **One lap, west.** If the west side of (-1, 0) is unused, the bound holds with the potentials of (0, 0) and (1, 0). -/
private theorem west_lap (u k : Nat) (hout : ind u k ⟨(-1,0),Side.west⟩ = 0) (i : Int) :
    1 + 4 * ind u k ⟨(-1,0),Side.south⟩ + 2 * ind u k ⟨(i,0),Side.north⟩ +
        westPot (lapIter (u+(k+1)) Parity.blank (0,0)) + westPot (lapIter (u+k) Parity.blank (1,0)) ≤
      6 * ind u k ⟨(0,0),Side.west⟩ + ind u k ⟨(0,0),Side.east⟩ +
        westPot (lapIter (u+k) Parity.blank (0,0)) + westPot (lapIter (u+(k+1)) Parity.blank (1,0)) := by
  have cX : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have cY : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have oS := origin_south u k
  have nsO := ind_ns u k (0,0)
  have ewO := ind_ew u k (0,0)
  have nsX := ind_ns u k (-1,0)
  have ewX := ind_ew u k (-1,0)
  have nsY := ind_ns u k (1,0)
  have ewY := ind_ew u k (1,0)
  have a1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have b1 := ind_le_one u k ⟨(0,0),Side.east⟩
  have q1 := ind_le_one u k ⟨(i,0),Side.north⟩
  have y1 := ind_le_one u k ⟨(1,0),Side.east⟩
  -- In the block {2, 3} the tile of (1, 0) pairs west with south.
  have mY : 2 ≤ (lapIter (u+k) Parity.blank (1,0)).val →
      (tiling (lapIter (u+k) Parity.blank) (1,0)).mate Side.west = Side.south := fun h => by
    rw [tiling_high _ _ h]; decide
  rcases westPot_step u k (0,0) with ⟨pO, dO⟩ | ⟨pO, dO⟩
  · -- The origin pairs south with west.
    have mO : (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.west := by
      rw [tiling_low _ _ pO]; decide
    have hO := ind_paired u k (0,0) mO
    by_cases hs : ind u k ⟨(-1,0),Side.south⟩ = 1
    · -- The reflected loop through (-1, 0).
      have hn := loop_north_zero u k (Or.inl ⟨mO, inward_mate_south u k (-1,0) Side.west (Or.inl rfl) hout hs⟩)
      have n0 := hn 0
      have n1 := hn 1
      have ni := hn i
      rcases westPot_step u k (1,0) with ⟨_, dY⟩ | ⟨pY, dY⟩
      · omega
      · have hY := ind_paired u k (1,0) (mY pY)
        omega
    · have s1 := ind_le_one u k ⟨(-1,0),Side.south⟩
      rcases westPot_step u k (1,0) with ⟨_, dY⟩ | ⟨_, dY⟩ <;> omega
  · -- The origin pairs south with east.
    have mO : (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.east := by
      rw [tiling_high _ _ pO]; decide
    have hO := ind_paired u k (0,0) mO
    rcases westPot_step u k (1,0) with ⟨_, dY⟩ | ⟨pY, dY⟩
    · omega
    · -- The reflected loop through (1, 0).
      have hY := ind_paired u k (1,0) (mY pY)
      have hn := loop_north_zero u k (Or.inr ⟨mO, mY pY⟩)
      have n1 := hn 1
      have ni := hn i
      omega

/-- **One lap, east.** If the east side of (1, 0) is unused, the bound holds with the potentials of (0, 0) and (-1, 0). -/
private theorem east_lap (u k : Nat) (hout : ind u k ⟨(1,0),Side.east⟩ = 0) (i : Int) :
    1 + 4 * ind u k ⟨(1,0),Side.south⟩ + 2 * ind u k ⟨(i,0),Side.north⟩ +
        eastPot (lapIter (u+(k+1)) Parity.blank (0,0)) + eastPot (lapIter (u+k) Parity.blank (-1,0)) ≤
      6 * ind u k ⟨(0,0),Side.east⟩ + ind u k ⟨(0,0),Side.west⟩ +
        eastPot (lapIter (u+k) Parity.blank (0,0)) + eastPot (lapIter (u+(k+1)) Parity.blank (-1,0)) := by
  have cX : ind u k ⟨(1,0),Side.west⟩ = ind u k ⟨(0,0),Side.east⟩ := ind_cross u k ⟨(0,0),Side.east⟩
  have cY : ind u k ⟨(-1,0),Side.east⟩ = ind u k ⟨(0,0),Side.west⟩ := ind_cross u k ⟨(0,0),Side.west⟩
  have oS := origin_south u k
  have nsO := ind_ns u k (0,0)
  have ewO := ind_ew u k (0,0)
  have nsX := ind_ns u k (1,0)
  have ewX := ind_ew u k (1,0)
  have nsY := ind_ns u k (-1,0)
  have ewY := ind_ew u k (-1,0)
  have a1 := ind_le_one u k ⟨(0,0),Side.east⟩
  have b1 := ind_le_one u k ⟨(0,0),Side.west⟩
  have q1 := ind_le_one u k ⟨(i,0),Side.north⟩
  have y1 := ind_le_one u k ⟨(-1,0),Side.west⟩
  -- In the block {0, 1} the tile of (-1, 0) pairs east with south.
  have mY : (lapIter (u+k) Parity.blank (-1,0)).val < 2 →
      (tiling (lapIter (u+k) Parity.blank) (-1,0)).mate Side.east = Side.south := fun h => by
    rw [tiling_low _ _ h]; decide
  rcases eastPot_step u k (0,0) with ⟨pO, dO⟩ | ⟨pO, dO⟩
  · -- The origin pairs south with east.
    have mO : (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.east := by
      rw [tiling_high _ _ pO]; decide
    have hO := ind_paired u k (0,0) mO
    by_cases hs : ind u k ⟨(1,0),Side.south⟩ = 1
    · -- The reflected loop through (1, 0).
      have hn := loop_north_zero u k (Or.inr ⟨mO, inward_mate_south u k (1,0) Side.east (Or.inr rfl) hout hs⟩)
      have n0 := hn 0
      have n1 := hn (-1)
      have ni := hn i
      rcases eastPot_step u k (-1,0) with ⟨_, dY⟩ | ⟨pY, dY⟩
      · omega
      · have hY := ind_paired u k (-1,0) (mY pY)
        omega
    · have s1 := ind_le_one u k ⟨(1,0),Side.south⟩
      rcases eastPot_step u k (-1,0) with ⟨_, dY⟩ | ⟨_, dY⟩ <;> omega
  · -- The origin pairs south with west.
    have mO : (tiling (lapIter (u+k) Parity.blank) (0,0)).mate Side.south = Side.west := by
      rw [tiling_low _ _ pO]; decide
    have hO := ind_paired u k (0,0) mO
    rcases eastPot_step u k (-1,0) with ⟨_, dY⟩ | ⟨pY, dY⟩
    · omega
    · -- The reflected loop through (-1, 0).
      have hY := ind_paired u k (-1,0) (mY pY)
      have hn := loop_north_zero u k (Or.inl ⟨mO, mY pY⟩)
      have n1 := hn (-1)
      have ni := hn i
      omega

/-! ## Summation over a window -/

/-- The lap inequality summed over the first n laps; the intermediate values of the potentials F and G cancel. -/
private theorem indSum_potential_le (u : Nat) (S Q A B : LatticeHalfEdge) (F G : Nat → Nat) (n : Nat)
    (hk : ∀ k, k < n → 1 + 4 * ind u k S + 2 * ind u k Q + F (k+1) + G k ≤
      6 * ind u k A + ind u k B + F k + G (k+1)) :
    n + 4 * indSum u S n + 2 * indSum u Q n + F n + G 0 ≤
      6 * indSum u A n + indSum u B n + F 0 + G n := by
  induction n with
  | zero => simp only [indSum]; omega
  | succ n ih =>
    have h₁ := ih fun k h => hk k (by omega)
    have h₂ := hk n (by omega)
    simp only [indSum]
    omega

/-- **West window bound.** Let the symbols of (0, 0) and (1, 0) at v equal those at u, and let no lap of [u, v) use the
west side of (-1, 0). Then the number of laps, plus four times the south weight of (-1, 0), plus twice the north weight of
any one column of row zero, is at most six times the west weight plus the east weight of the origin. -/
theorem west_loop_window_bound (u v : Nat) (huv : u ≤ v)
    (hO : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0))
    (hY : lapIter v Parity.blank (1,0) = lapIter u Parity.blank (1,0))
    (hout : edgeWeight u v ⟨(-1,0),Side.west⟩ = 0) (i : Int) :
    v - u + 4 * edgeWeight u v ⟨(-1,0),Side.south⟩ + 2 * edgeWeight u v ⟨(i,0),Side.north⟩ ≤
      6 * edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ := by
  simp only [edgeWeight_eq u v huv] at hout ⊢
  have h := indSum_potential_le u ⟨(-1,0),Side.south⟩ ⟨(i,0),Side.north⟩ ⟨(0,0),Side.west⟩ ⟨(0,0),Side.east⟩
    (fun k => westPot (lapIter (u+k) Parity.blank (0,0))) (fun k => westPot (lapIter (u+k) Parity.blank (1,0)))
    (v - u) fun k hk => west_lap u k (indSum_zero_terms u _ _ hout k hk) i
  simp only [Nat.add_sub_cancel' huv, Nat.add_zero, hO, hY] at h
  omega

/-- **East window bound.** Let the symbols of (0, 0) and (-1, 0) at v equal those at u, and let no lap of [u, v) use the
east side of (1, 0). Then the number of laps, plus four times the south weight of (1, 0), plus twice the north weight of
any one column of row zero, is at most six times the east weight plus the west weight of the origin. -/
theorem east_loop_window_bound (u v : Nat) (huv : u ≤ v)
    (hO : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0))
    (hY : lapIter v Parity.blank (-1,0) = lapIter u Parity.blank (-1,0))
    (hout : edgeWeight u v ⟨(1,0),Side.east⟩ = 0) (i : Int) :
    v - u + 4 * edgeWeight u v ⟨(1,0),Side.south⟩ + 2 * edgeWeight u v ⟨(i,0),Side.north⟩ ≤
      6 * edgeWeight u v ⟨(0,0),Side.east⟩ + edgeWeight u v ⟨(0,0),Side.west⟩ := by
  simp only [edgeWeight_eq u v huv] at hout ⊢
  have h := indSum_potential_le u ⟨(1,0),Side.south⟩ ⟨(i,0),Side.north⟩ ⟨(0,0),Side.east⟩ ⟨(0,0),Side.west⟩
    (fun k => eastPot (lapIter (u+k) Parity.blank (0,0))) (fun k => eastPot (lapIter (u+k) Parity.blank (-1,0)))
    (v - u) fun k hk => east_lap u k (indSum_zero_terms u _ _ hout k hk) i
  simp only [Nat.add_sub_cancel' huv, Nat.add_zero, hO, hY] at h
  omega

/-! ## Weight four toward the unmarked side -/

/-- Off the mask, the symbols at two odd returns with equal data agree. -/
private theorem symbol_eq_off_mask (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)
    (x : Cell) (hx : ¬ returnMask u v x) : lapIter v Parity.blank x = lapIter u Parity.blank x :=
  (congrFun (field_eq_toggle u v hu hv h) x).trans (toggleOn_of_not _ hx)

/-- At separation ten a nonzero marked column has north weight eight. -/
private theorem marked_north_eight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v) (i : Int) (hm : EightMarked u v i) (hne : i ≠ 0) :
    edgeWeight u v ⟨(i,0),Side.north⟩ = 8 := by
  obtain ⟨hi, h8⟩ := hm.resolve_left hne
  exact (ten_lap_even_weights u v hu hv huv h10 h i hi hne).2.1.trans h8

/-- **West side.** At separation ten the origin does not have west weight 4 and east weight 8 with (-1, 0) as the western
end and column 2 marked. -/
theorem ten_lap_west_four_impossible (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (he : TenEnd u v (-1) Side.west)
    (hw : edgeWeight u v ⟨(0,0),Side.west⟩ = 4)
    (ho : edgeWeight u v ⟨(0,0),Side.east⟩ = 8)
    (hm : EightMarked u v 2) :
    False := by
  obtain ⟨m0, mX, mY, _⟩ := ten_lap_origin_weights u v hu hv huv h10 h
  obtain ⟨_, ⟨_, hout, _, hS⟩ | ⟨hx, _⟩⟩ := he
  · have hin : edgeWeight u v ⟨(-1,0),Side.west.opposite⟩ = 4 := (edgeWeight_east_west u v (-1)).trans hw
    have hN := marked_north_eight u v hu hv huv h10 h 2 hm (by decide)
    have hb := west_loop_window_bound u v (Nat.le_of_lt huv) (symbol_eq_off_mask u v hu hv h _ m0)
      (symbol_eq_off_mask u v hu hv h _ mY) hout 2
    omega
  · exact mX hx

/-- **East side.** At separation ten the origin does not have east weight 4 and west weight 8 with (1, 0) as the eastern
end and column -2 marked. -/
theorem ten_lap_east_four_impossible (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) (h : BlankReturnDataEq u v)
    (he : TenEnd u v 1 Side.east)
    (hw : edgeWeight u v ⟨(0,0),Side.east⟩ = 4)
    (ho : edgeWeight u v ⟨(0,0),Side.west⟩ = 8)
    (hm : EightMarked u v (-2)) :
    False := by
  obtain ⟨m0, mY, mX, _⟩ := ten_lap_origin_weights u v hu hv huv h10 h
  obtain ⟨_, ⟨_, hout, _, hS⟩ | ⟨hx, _⟩⟩ := he
  · have hin : edgeWeight u v ⟨(1,0),Side.east.opposite⟩ = 4 := (edgeWeight_east_west u v 0).symm.trans hw
    have hN := marked_north_eight u v hu hv huv h10 h (-2) hm (by decide)
    have hb := east_loop_window_bound u v (Nat.le_of_lt huv) (symbol_eq_off_mask u v hu hv h _ m0)
      (symbol_eq_off_mask u v hu hv h _ mY) hout (-2)
    omega
  · exact mX hx

/-! ## Separation ten -/

/-- **No separation ten.** Two odd returns of the blank history that are ten laps apart have different return data. -/
theorem ten_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h10 : v = u + 10) :
    ¬ BlankReturnDataEq u v := by
  intro h
  obtain ⟨a, b, ma, mb, hall, _, _, _, _, endL, endR, _⟩ := ten_lap_extremes u v hu hv huv h10 h
  rcases ten_lap_one_sided_weights u v hu hv huv h10 h a b ma mb hall with
    ⟨_, rfl, hw, ho, hm⟩ | ⟨rfl, _, hw, ho, hm⟩
  · exact ten_lap_east_four_impossible u v hu hv huv h10 h endR hw ho hm
  · exact ten_lap_west_four_impossible u v hu hv huv h10 h endL hw ho hm

/-- **Gap twelve.** Two odd returns u < v of the blank history with equal return data are at least twelve laps apart. -/
theorem gap_twelve (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    u + 12 ≤ v := by
  have g := gap_ten u v hu hv huv h
  have e : v ≠ u + 10 := fun e => ten_lap_exclusion u v hu hv huv e h
  omega

end TurmiteLean.Highways.PlateauTenLap
