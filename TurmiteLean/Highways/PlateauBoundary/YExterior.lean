import TurmiteLean.Highways.PlateauBoundary.YQuietInterval
import TurmiteLean.Highways.PlateauEighteenLap.F1UpperCorners

/-!
# Exterior visits on the laps from e to q, and the south side of L

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. Every theorem uses these given
laps and this given interface. Laps are absolute and lie in [u, v).

**Notation.** d = I - z is 1 or -1, and `linkSide I z` is the horizontal side in the direction d. In order of increasing displacement in
the direction d the cells are

    row 2   C_H   H₂   U₂   C_U
    row 1    L    H    U     R
    row 0    J    Z    P     W

in the columns z - d = 2z - I, z, I and I + d = 2I - z. So L is on the left of the diagram also for d = -1. X is the origin's neighbour
in the direction -d.

**Results.**
* `y_even_column_laps`: on the laps from e to q, the visits to a nonzero even column of row zero lie in {e, q} or lie in {e+2, e+5}.
* `y_interface_far`: I is at most -4 or at least 4.
* `y_exterior_interior_arcs`: strictly between e and q a visit to L, H₂, R or U₂ occurs only at e+2 or e+5, is single, and uses north
  and one horizontal side, which is the side -d for L and H₂ and the side d for R and U₂.
* `y_four_one_left_south`: if the sides of Z towards and away from P have weights 4 and 1, then L.south is used on exactly one lap w of
  [u, v). This lap is even and after q, and it is also the only lap using the side of Z away from P.
* `y_three_zero_left_south`: if these weights are 3 and 0, L.south is used at most at e.

**Route.** By the schedule the crossing is at Y on e and q and at X on a = e+2 and c = e+5, and the other four laps between e and q are
reflected loops, which miss every cell in a positive row. The signed corner test allows a nonzero even column only its side -d at e, q and only its
side d at a, c. Counter parities exclude the pairs e, a and c, q. For the pairs e, c and a, q the symbol at the first visit is even, so
the tile is unchanged at the second, although north would have to change its partner. At a and c the quiet cells P, Z and the corner test
keep J and W unvisited, and the corners above P-Z and H-U show that H₂-U₂ is not used.

**Scope.** The results are necessary conditions. It is not shown that such a pair u < v exists. The first three results need no additional
assumption on the two horizontal weights at Z and do not assert that any of the visits occurs. In the profile (3, 0) it is not claimed
that L.south is used at e. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Copied helpers

The declarations of this section are copies of private declarations of these names in YQuietInterval.lean, which records the origins of
most of them in YThreeVisit.lean. Only the form of the hypotheses of `crossing_loop_or_double` is changed. -/

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west) := by
  intro T
  cases T <;> decide

/-- A lap crossing at 1 without the outward side of (1, 0) is a reflected loop or visits the origin twice in the block `left`. -/
private theorem east_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩) : EastLoopAt t ∨ blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact Or.inl ⟨r, e1⟩

/-- A lap crossing at -1 without the outward side of (-1, 0) is a reflected loop or visits the origin twice in the block
`right`. -/
private theorem west_loop_or_double (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩) : WestLoopAt t ∨ blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact Or.inl ⟨r, e1⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine Or.inr ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

private theorem ray_sign {k i : Int} (h : rayBlock k = rayBlock i) (hk : k ≠ 0) (hi : i ≠ 0) : k < 0 ↔ i < 0 := by
  by_cases a : k < 0 <;> by_cases b : i < 0
  · exact ⟨fun _ => b, fun _ => a⟩
  · rw [rayBlock_neg a, rayBlock_pos (by omega)] at h
    cases h
  · rw [rayBlock_pos (by omega), rayBlock_neg b] at h
    cases h
  · exact ⟨fun g => absurd g a, fun g => absurd g b⟩

/-- The corner tests at a selected interface. A crossing other than i - z passes the test at 2z - i, and at i unless it is z. Near
and outer ends are both covered, with large columns on one ray or on both. -/
private theorem selected_corner_tests (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (a : Int) (ha : a % 2 = 1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    (z = i-1 → a ≠ 1 → EastOK a (z-1) ∧ (EastOK a i ∨ a = z)) ∧
    (z = i+1 → a ≠ -1 → WestOK a (z+1) ∧ (WestOK a i ∨ a = z)) := by
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  unfold EastOK WestOK
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, hone⟩
  · have hi := hl.2.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∨ a ≤ z := by
        by_cases f : a ≤ -3
        · rcases adj (Or.inl f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∨ z ≤ a := by
        by_cases f : 3 ≤ a
        · rcases adj (Or.inr f) with l | l
          · have := hm _ l (by omega); omega
          · have := hm _ l (by omega); omega
        · omega
      omega
  · have hi := hl.2.1
    have sign := fun k (l : LargeColumn u v k) => ray_sign (hone k l) l.1 hl.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · refine ⟨fun _ hne => ?_, fun e' => by omega⟩
      have key : a < 0 ∧ z ≤ a := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega
    · refine ⟨fun e' => by omega, fun _ hne => ?_⟩
      have key : 0 < a ∧ a ≤ z := by
        by_cases f : a ≤ -3 ∨ 3 ≤ a
        · rcases adj f with l | l
          · have := hm _ l; have := sign _ l; omega
          · have := hm _ l; have := sign _ l; omega
        · omega
      omega

/-- At a selected interface i is large and z is adjacent to it. -/
private theorem selected_geometry {u v : Nat} {i z : Int} (hsel : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · exact ⟨hl, by omega⟩
  · exact ⟨hl, by omega⟩

/-- If the outward weight at i - z is zero, a crossing there is a reflected loop or a double of the origin in the block
`rayBlock (z-i)`. -/
private theorem crossing_loop_or_double (u v : Nat) (i z : Int) (hz : z = i-1 ∨ z = i+1)
    (hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z))) :
    (WestLoopAt t ∨ EastLoopAt t) ∨ blockDouble (0,0) (rayBlock (z-i)) t := by
  have out := unused_of_zero u v _ hout t ht htv
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [r, show i - z = 1 by omega] at out
    rw [show i - z = 1 by omega] at hc
    rw [show z - i = -1 by omega]
    exact (east_loop_or_double t hc out).imp_left Or.inr
  · rw [r, show i - z = -1 by omega] at out
    rw [show i - z = -1 by omega] at hc
    rw [show z - i = 1 by omega]
    exact (west_loop_or_double t hc out).imp_left Or.inl

/-- The two cases of the direction, with the physical side at Y. -/
private theorem direction_cases (b : Rotor) (I z : Int) (e : ((I-z, 0) : Cell) = pairCell (otherBlock b)) :
    (b = .left ∧ I - z = 1 ∧ linkSide I z = pairSide (otherBlock b)) ∨
    (b = .right ∧ I - z = -1 ∧ linkSide I z = pairSide (otherBlock b)) := by
  cases b
  · have e1 : I - z = 1 := congrArg Prod.fst e
    refine Or.inl ⟨rfl, e1, ?_⟩
    unfold linkSide
    rw [ite_eq_right (by omega)]
    rfl
  · have e1 : I - z = -1 := congrArg Prod.fst e
    refine Or.inr ⟨rfl, e1, ?_⟩
    unfold linkSide
    rw [ite_eq_left (by omega)]
    rfl

private theorem opposite_opposite (s : Side) : s.opposite.opposite = s := by cases s <;> rfl

private theorem north_table : ∀ (T : Tile) (l : Side), (l = Side.east ∨ l = Side.west) →
    T.mate Side.north = l ∨ T.mate Side.north = l.opposite := by
  intro T l hl
  rcases hl with rfl | rfl <;> cases T <;> decide

/-- If north is used and the horizontal side opposite to l is not, north pairs with l. -/
private theorem north_partner (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west)
    (hn : OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩) (ho : ¬ OnGamma (lapIter t Parity.blank) ⟨x,l.opposite⟩) :
    (tiling (lapIter t Parity.blank) x).mate Side.north = l := by
  rcases north_table (tiling (lapIter t Parity.blank) x) l hl with g | g
  · exact g
  · have k := onGamma_mate (lapIter t Parity.blank) x Side.north
    rw [g] at k
    exact absurd (k.mpr hn) ho

/-! ## Sides of neighbouring cells -/

/-- The side of (x, y) in the direction d is the opposite side of the next cell. -/
private theorem side_step {I z : Int} (hz : z = I-1 ∨ z = I+1) (t : Nat) (x x' y : Int) (hx : x' = x + (I-z)) :
    OnGamma (lapIter t Parity.blank) ⟨(x,y),linkSide I z⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨(x',y),(linkSide I z).opposite⟩ := by
  subst hx
  have c := onGamma_cross (lapIter t Parity.blank) ⟨(x,y),linkSide I z⟩
  have e : cross ⟨(x,y),linkSide I z⟩ = ⟨(x+(I-z),y),(linkSide I z).opposite⟩ := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩
    · rw [r, show I - z = 1 by omega]; rfl
    · rw [r, show I - z = -1 by omega]; rfl
  rw [e] at c
  exact c.symm

/-- The south side of a cell is the north side of the cell below. -/
private theorem south_above (t : Nat) (x y : Int) :
    OnGamma (lapIter t Parity.blank) ⟨(x,y+1),Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(x,y),Side.north⟩ :=
  onGamma_cross (lapIter t Parity.blank) ⟨(x,y),Side.north⟩

/-- No side of an unvisited cell is used. -/
private theorem quiet_side {t : Nat} {x : Cell} (h : visitCount (lapIter t Parity.blank) x = 0) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨x,s⟩ := (visitCount_zero_iff _ _).mp h s

/-- A cell that uses neither l nor the opposite side is not visited. -/
private theorem quiet_of_sides (t : Nat) (x : Cell) (l : Side) (h1 : ¬ OnGamma (lapIter t Parity.blank) ⟨x,l⟩)
    (h2 : ¬ OnGamma (lapIter t Parity.blank) ⟨x,l.opposite⟩) : visitCount (lapIter t Parity.blank) x = 0 := by
  have o : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x l
  have a := (ind_zero_iff t 0 ⟨x,l⟩).mpr h1
  have b := (ind_zero_iff t 0 ⟨x,l.opposite⟩).mpr h2
  omega

/-- A visited cell that uses neither south nor the horizontal side opposite to l has one visit, by north and l. -/
private theorem single_arc (t : Nat) (x : Cell) (l : Side) (hl : l = Side.east ∨ l = Side.west)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) (hO : ¬ OnGamma (lapIter t Parity.blank) ⟨x,l.opposite⟩)
    (hvis : 0 < visitCount (lapIter t Parity.blank) x) :
    visitCount (lapIter t Parity.blank) x = 1 ∧
    ∀ r : Side, OnGamma (lapIter t Parity.blank) ⟨x,r⟩ ↔ r = Side.north ∨ r = l := by
  have o : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x l
  have n : _ = visitCount (lapIter t Parity.blank) x := ind_ns t 0 x
  have a := (ind_zero_iff t 0 ⟨x,Side.south⟩).mpr hS
  have b := (ind_zero_iff t 0 ⟨x,l.opposite⟩).mpr hO
  have c := ind_le_one t 0 ⟨x,Side.north⟩
  have uN : OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩ := (ind_one_iff t 0 _).mp (by omega)
  have uL : OnGamma (lapIter t Parity.blank) ⟨x,l⟩ := (ind_one_iff t 0 _).mp (by omega)
  refine ⟨by omega, fun r => ⟨fun g => ?_, fun g => ?_⟩⟩
  · rcases hl with rfl | rfl <;> cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd g hS
    · exact absurd g hO
    · exact Or.inl rfl
    · exact absurd g hO
    · exact absurd g hS
    · exact Or.inr rfl
  · rcases g with rfl | rfl
    · exact uN
    · exact uL

/-! ## Nonzero even columns of row zero -/

/-- The visits to a nonzero even column are its north uses. -/
private theorem even_visits (t : Nat) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) :
    visitCount (lapIter t Parity.blank) (j,0) = ind t 0 ⟨(j,0),Side.north⟩ := by
  have a : _ = visitCount (lapIter t Parity.blank) (j,0) := ind_ns t 0 (j,0)
  have b := even_south_zero t 0 j hj hj0
  omega

/-- A nonzero even column does not use its side d on a lap crossing at d, nor its side -d on a lap crossing at -d. -/
private theorem barred_side {I z : Int} (hz : z = I-1 ∨ z = I+1) (t : Nat) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) :
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge (I-z)) → ¬ OnGamma (lapIter t Parity.blank) ⟨(j,0),linkSide I z⟩) ∧
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge (z-I)) →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(j,0),(linkSide I z).opposite⟩) := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have test := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha hc j hj hj0
  unfold WestOK EastOK at test
  rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r] <;> refine ⟨fun c k => ?_, fun c k => ?_⟩
  · have := (hc _).mp c
    have := test.2 k
    omega
  · have := (hc _).mp c
    have := test.1 k
    omega
  · have := (hc _).mp c
    have := test.1 k
    omega
  · have := (hc _).mp c
    have := test.2 k
    omega

/-- One north use from an even counter leaves the tile of a nonzero even column unchanged. -/
private theorem same_tile (t t' : Nat) (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0)
    (h0 : countAt t ⟨(j,0),Side.north⟩ % 2 = 0) (h1 : countAt t' ⟨(j,0),Side.north⟩ = countAt t ⟨(j,0),Side.north⟩ + 1) :
    tiling (lapIter t' Parity.blank) (j,0) = tiling (lapIter t Parity.blank) (j,0) := by
  have a := even_column_total_eq_north t j hj hj0
  have b := even_column_total_eq_north t' j hj hj0
  have k := blank_symbol_val_eq_visitTotal_mod_four t (j,0)
  have k' := blank_symbol_val_eq_visitTotal_mod_four t' (j,0)
  have r : rotorOf (lapIter t' Parity.blank (j,0)) = rotorOf (lapIter t Parity.blank (j,0)) := by
    unfold rotorOf
    by_cases g : (lapIter t Parity.blank (j,0)).val < 2
    · rw [ite_eq_left g, ite_eq_left (by omega)]
    · rw [ite_eq_right g, ite_eq_right (by omega)]
  rw [tiling_apply, tiling_apply, r]

/-- A half-edge of weight at most one is used on at most one lap of [u, v). -/
private theorem unique_use (u v : Nat) (p : LatticeHalfEdge) (hw : edgeWeight u v p ≤ 1) (t w : Nat)
    (ht : u ≤ t) (htv : t < v) (hw1 : u ≤ w) (hw2 : w < v)
    (gt : OnGamma (lapIter t Parity.blank) p) (gw : OnGamma (lapIter w Parity.blank) p) : t = w := by
  have key : ∀ a c : Nat, u ≤ a → c < v → OnGamma (lapIter a Parity.blank) p → OnGamma (lapIter c Parity.blank) p →
      ¬ a < c := by
    intro a c h1 h2 ga gc lt
    have s1 := countAt_step a p
    have s2 := countAt_step c p
    have i1 := (ind_one_iff a 0 p).mpr ga
    have i2 := (ind_one_iff c 0 p).mpr gc
    have m1 := countAt_mono h1 p
    have m2 := countAt_mono (show a+1 ≤ c from lt) p
    have m3 := countAt_mono (show c+1 ≤ v from h2) p
    have e := countAt_add_edgeWeight (show u ≤ v by omega) p
    omega
  have := key t w ht hw2 gt gw
  have := key w t hw1 htv gw gt
  omega

/-! ## The laps from e to q -/

section Interval
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
  (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
  (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) (I z : Int) (hy : SelectedOnY u v b I z)
include hu hv huv h heq hs ha hy

/-- The crossings, outward uses and reflected loops at the offsets 0, ..., 7 from e, in the direction of the interface. -/
private theorem interval_schedule :
    q = e + 7 ∧ e + 7 < v ∧ ∀ k, k < 8 →
      (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 → OnGamma (lapIter (e+k) Parity.blank) (axisHalfEdge (I-z))) ∧
      (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → OnGamma (lapIter (e+k) Parity.blank) (axisHalfEdge (z-I))) ∧
      (k = 2 ∨ k = 5 → OnGamma (lapIter (e+k) Parity.blank) ⟨(z-I,0),(linkSide I z).opposite⟩) ∧
      (k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6 → WestLoopAt (e+k) ∨ EastLoopAt (e+k)) := by
  obtain ⟨hq, hv7, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨i, j, ho⟩ := eight_equality_outward_order u v hu hv huv h heq hs b m e q ha
  have sch := (eight_equality_forced_schedule u v hu hv huv h heq hs b m e q i j ha ho).1.2
  have dY : pairCell (otherBlock b) = (I-z,0) := hy.2.symm
  have dX : pairCell b = (z-I,0) ∧ pairSide b = (linkSide I z).opposite := by
    rcases direction_cases b I z hy.2 with ⟨r, k, s⟩ | ⟨r, k, s⟩
    · rw [s, r, show z - I = -1 by omega]
      exact ⟨rfl, rfl⟩
    · rw [s, r, show z - I = 1 by omega]
      exact ⟨rfl, rfl⟩
  have loops : ∀ (c : Rotor) (t : Nat), OneLevelLoop c t → WestLoopAt t ∨ EastLoopAt t := by
    intro c t g
    unfold OneLevelLoop at g
    cases c
    · exact Or.inl g
    · exact Or.inr g
  refine ⟨hq, hv7, fun k hk => ?_⟩
  have row := sch k hk
  have lap : oneLevelLap u v e k = e + k := ite_eq_left (by omega)
  rw [lap] at row
  obtain ⟨-, -, -, -, -, -, -, -, -, sX, sY, out, -, lX, lY⟩ := row
  unfold OutwardUse at out
  rw [dX.1] at sX out
  rw [dX.2] at out
  rw [dY] at sY
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sX sY
  refine ⟨sY.mpr, sX.mpr, out.mpr, fun g => ?_⟩
  by_cases c : k = 3 ∨ k = 4
  · exact loops _ _ (lX.mpr c)
  · exact loops _ _ (lY.mpr (by omega))

end Interval

/-- If a lap crosses at -d and uses neither of the links P-Z and H-U, it does not use H₂-U₂. The corners at the lower ends of these
three links are ineligible, eligible and ineligible in turn. -/
private theorem upper_link_unused {I z : Int} (hz : z = I-1 ∨ z = I+1) (hI : I % 2 = 0) (hI0 : I ≠ 0) (t : Nat)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (z-I)))
    (h0 : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide I z⟩)
    (h1 : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),linkSide I z⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,2),linkSide I z⟩ := by
  obtain ⟨a, ha, cr⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  have elig := corner_eligibility_iff _ axisEdge a ha cr k hk I hI hI0
  have ea := (cr _).mp hc
  unfold WestOK EastOK at elig
  have step := corner_eligibility_step _ axisEdge k hk
  have low : ¬ CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(z,0),linkSide I z⟩) := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
    · subst g
      exact fun c => by
        have := elig.1.mp c
        omega
    · have e : z - 1 = I := by omega
      intro c
      have c' : CornerEligible18 axisEdge k (z-1,-1) := c
      rw [e] at c'
      have := elig.2.mp c'
      omega
  have mid : CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(z,1),linkSide I z⟩) := by
    have g := ((step ⟨(z,0),linkSide I z⟩).2 h0).mpr low
    rcases linkSide_horizontal I z with r | r <;> rw [r] at g ⊢ <;> exact g
  have high : ¬ CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(z,2),linkSide I z⟩) := by
    have g := fun c => ((step ⟨(z,1),linkSide I z⟩).2 h1).mp c mid
    rcases linkSide_horizontal I z with r | r <;> rw [r] at g ⊢ <;> exact g
  exact fun g => high ((step ⟨(z,2),linkSide I z⟩).1 g).1

/-! ## Targets -/

/-- **Laps of an even column.** On the laps from e to q the visits to a nonzero even column of row zero all lie in {e, q} or all lie in
{e+2, e+5}. Either set may contain laps without a visit. No further hypothesis on the horizontal weights at Z is required. -/
theorem y_even_column_laps (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (j : Int) (hj : j % 2 = 0) (hj0 : j ≠ 0) :
    (∀ t, e ≤ t → t ≤ q → 0 < visitCount (lapIter t Parity.blank) (j,0) → t = e ∨ t = q) ∨
    (∀ t, e ≤ t → t ≤ q → 0 < visitCount (lapIter t Parity.blank) (j,0) → t = e+2 ∨ t = e+5) := by
  obtain ⟨hq, -, sch⟩ := interval_schedule u v hu hv huv h heq hs b m e q ha I z hy
  have hz := (eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy).2.1
  have he : e % 2 = 0 := ha.2.1.2.2.1
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- C is the north counter and D the use at the offset k
  obtain ⟨C, hC⟩ : ∃ C : Nat → Nat, ∀ k, countAt (e+k) ⟨(j,0),Side.north⟩ = C k := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Nat → Nat, ∀ k, ind (e+k) 0 ⟨(j,0),Side.north⟩ = D k := ⟨_, fun _ => rfl⟩
  have step : ∀ k, C (k+1) = C k + D k := fun k => by
    rw [← hC, ← hC, ← hD]
    exact countAt_step (e+k) _
  have use : ∀ k, D k = 1 → OnGamma (lapIter (e+k) Parity.blank) ⟨(j,0),Side.north⟩ := fun k g =>
    (ind_one_iff (e+k) 0 _).mp ((hD k).trans g)
  have par : ∀ k, D k = 1 → C k % 2 = k % 2 := fun k g => by
    have := countAt_mod_two_on_gamma (e+k) _ (use k g)
    have := hC k
    omega
  have le : ∀ k, D k ≤ 1 := fun k => hD k ▸ ind_le_one (e+k) 0 _
  have idle : ∀ k, k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6 → D k = 0 := fun k g => by
    rw [← hD]
    refine (ind_zero_iff (e+k) 0 _).mpr fun n => ?_
    exact quiet_side (reflected_loop_above_zero (e+k) ((sch k (by omega)).2.2.2 g) (j,1) (Int.le_refl 1)) _
      ((south_above (e+k) j 0).mpr n)
  have mY : ∀ k, k = 0 ∨ k = 7 → D k = 1 →
      (tiling (lapIter (e+k) Parity.blank) (j,0)).mate Side.north = (linkSide I z).opposite := fun k g d => by
    refine north_partner (e+k) (j,0) _ hm' (use k d) ?_
    rw [opposite_opposite]
    exact (barred_side hz (e+k) j hj hj0).1 ((sch k (by omega)).1 (by omega))
  have mX : ∀ k, k = 2 ∨ k = 5 → D k = 1 →
      (tiling (lapIter (e+k) Parity.blank) (j,0)).mate Side.north = linkSide I z := fun k g d =>
    north_partner (e+k) (j,0) _ hm (use k d) ((barred_side hz (e+k) j hj hj0).2 ((sch k (by omega)).2.1 (by omega)))
  have tile : ∀ k l, C k % 2 = 0 → C l = C k + 1 →
      tiling (lapIter (e+l) Parity.blank) (j,0) = tiling (lapIter (e+k) Parity.blank) (j,0) := fun k l p c =>
    same_tile (e+k) (e+l) j hj hj0 (by rw [hC]; exact p) (by rw [hC, hC]; exact c)
  have side_ne : (linkSide I z).opposite ≠ linkSide I z := by cases linkSide I z <;> decide
  have s0 : C 1 = C 0 + D 0 := step 0
  have s1 : C 2 = C 1 + D 1 := step 1
  have s2 : C 3 = C 2 + D 2 := step 2
  have s3 : C 4 = C 3 + D 3 := step 3
  have s4 : C 5 = C 4 + D 4 := step 4
  have s5 : C 6 = C 5 + D 5 := step 5
  have s6 : C 7 = C 6 + D 6 := step 6
  have i1 := idle 1 (by omega)
  have i3 := idle 3 (by omega)
  have i4 := idle 4 (by omega)
  have i6 := idle 6 (by omega)
  have l0 := le 0
  have l2 := le 2
  have l5 := le 5
  have l7 := le 7
  have p0 := par 0
  have p2 := par 2
  have p5 := par 5
  have p7 := par 7
  have n02 : ¬ (D 0 = 1 ∧ D 2 = 1) := by omega
  have n57 : ¬ (D 5 = 1 ∧ D 7 = 1) := by omega
  have n05 : ¬ (D 0 = 1 ∧ D 5 = 1) := fun ⟨g, g'⟩ => by
    have k := tile 0 5 (p0 g) (by omega)
    have a := mY 0 (Or.inl rfl) g
    have c := mX 5 (Or.inr rfl) g'
    rw [k] at c
    exact side_ne (a.symm.trans c)
  have n27 : ¬ (D 2 = 1 ∧ D 7 = 1) := fun ⟨g, g'⟩ => by
    have k := tile 2 7 (p2 g) (by omega)
    have a := mX 2 (Or.inl rfl) g
    have c := mY 7 (Or.inr rfl) g'
    rw [k] at c
    exact side_ne (c.symm.trans a)
  have at_offset : ∀ t, e ≤ t → t ≤ q → 0 < visitCount (lapIter t Parity.blank) (j,0) →
      (t = e ∧ D 0 = 1) ∨ (t = e+2 ∧ D 2 = 1) ∨ (t = e+5 ∧ D 5 = 1) ∨ (t = q ∧ D 7 = 1) := by
    intro t h1 h2 hvis
    obtain ⟨k, rfl⟩ : ∃ k, t = e + k := ⟨t - e, by omega⟩
    rw [even_visits (e+k) j hj hj0, hD] at hvis
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  by_cases c : D 2 = 1 ∨ D 5 = 1
  · refine Or.inr fun t h1 h2 hvis => ?_
    have := at_offset t h1 h2 hvis
    omega
  · refine Or.inl fun t h1 h2 hvis => ?_
    have := at_offset t h1 h2 hvis
    omega

/-- **The interface is far from the origin.** The column I of the given interface is at most -4 or at least 4. For I = 2(z - I) the
outward use of X at e+2 would visit P on a quiet lap. -/
theorem y_interface_far (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z) :
    I ≤ -4 ∨ 4 ≤ I := by
  obtain ⟨hq, -, sch⟩ := interval_schedule u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, quiet, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨large, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hI := large.2.1
  have hI0 := large.1
  have out := (sch 2 (by omega)).2.2.1 (Or.inl rfl)
  have ne : I ≠ 2*(z-I) := fun g =>
    quiet_side (quiet (e+2) (by omega) (by omega)).1 _ ((side_step hz (e+2) I (z-I) 0 (by omega)).mpr out)
  omega

/-- **The exterior arcs inside the interval.** On a lap strictly between e and q a visit to L or H₂ (with l the side -d), or to R or U₂
(with l the side d), occurs only at e+2 or e+5. The visit is single and uses exactly north and l. The visits are premises, and none is
asserted to occur. No further hypothesis on the horizontal weights at Z is required. -/
theorem y_exterior_interior_arcs (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (t : Nat) (het : e < t) (htq : t < q) (x : Cell) (l : Side)
    (hx : ((x = (2*z-I,1) ∨ x = (z,2)) ∧ l = (linkSide I z).opposite) ∨
          ((x = (2*I-z,1) ∨ x = (I,2)) ∧ l = linkSide I z))
    (hvis : 0 < visitCount (lapIter t Parity.blank) x) :
    (t = e+2 ∨ t = e+5) ∧ visitCount (lapIter t Parity.blank) x = 1 ∧
    (∀ r : Side, OnGamma (lapIter t Parity.blank) ⟨x,r⟩ ↔ r = Side.north ∨ r = l) := by
  obtain ⟨hq, -, sch⟩ := interval_schedule u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, quiet, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨large, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hI := large.2.1
  have hI0 := large.1
  have far := y_interface_far u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨qP, qZ, qU, qH⟩ := quiet t het htq
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have row : 1 ≤ x.2 := by
    rcases hx with ⟨g | g, -⟩ | ⟨g | g, -⟩ <;> rw [g]
    · exact Int.le_refl 1
    · show (1:Int) ≤ 2
      omega
    · exact Int.le_refl 1
    · show (1:Int) ≤ 2
      omega
  have lap : (t = e+2 ∨ t = e+5) ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge (z-I)) := by
    obtain ⟨k, rfl⟩ : ∃ k, t = e + k := ⟨t - e, by omega⟩
    obtain ⟨-, sX, -, loops⟩ := sch k (by omega)
    by_cases g : k = 2 ∨ k = 5
    · exact ⟨by omega, sX (by omega)⟩
    · have := reflected_loop_above_zero (e+k) (loops (by omega)) x row
      omega
  refine ⟨lap.1, ?_⟩
  have barred := fun j hj hj0 => (barred_side hz t j hj hj0).2 lap.2
  have upper : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,2),linkSide I z⟩ :=
    upper_link_unused hz hI hI0 t lap.2 (quiet_side qZ _) (quiet_side qH _)
  rcases hx with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · -- L: J has no side towards -d, and its other side leads to Z
    have qJ := quiet_of_sides t (2*z-I,0) (linkSide I z)
      (fun g => quiet_side qZ _ ((side_step hz t (2*z-I) z 0 (by omega)).mp g)) (barred _ (by omega) (by omega))
    refine single_arc t _ _ hm' (fun g => quiet_side qJ _ ((south_above t (2*z-I) 0).mp g)) ?_ hvis
    rw [opposite_opposite]
    exact fun g => quiet_side qH _ ((side_step hz t (2*z-I) z 1 (by omega)).mp g)
  · refine single_arc t _ _ hm' (fun g => quiet_side qH _ ((south_above t z 1).mp g)) ?_ hvis
    rw [opposite_opposite]
    exact upper
  · -- R: W lies between P and the nonzero even column I + 2d
    have qW := quiet_of_sides t (2*I-z,0) (linkSide I z)
      (fun g => barred (3*I-2*z) (by omega) (by omega) ((side_step hz t (2*I-z) (3*I-2*z) 0 (by omega)).mp g))
      (fun g => quiet_side qP _ ((side_step hz t I (2*I-z) 0 (by omega)).mpr g))
    exact single_arc t _ _ hm (fun g => quiet_side qW _ ((south_above t (2*I-z) 0).mp g))
      (fun g => quiet_side qU _ ((side_step hz t I (2*I-z) 1 (by omega)).mpr g)) hvis
  · exact single_arc t _ _ hm (fun g => quiet_side qU _ ((south_above t I 1).mp g))
      (fun g => upper ((side_step hz t z I 2 (by omega)).mpr g)) hvis

/-- **The south side of L in the profile (4, 1).** If the sides of Z towards and away from P have weights 4 and 1, there is one even lap w
after q such that on [u, v) the south side of L is used exactly at w, and the side of Z away from P exactly at w. -/
theorem y_four_one_left_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) :
    ∃ w : Nat, q < w ∧ w < v ∧ w % 2 = 0 ∧
      ∀ t, u ≤ t → t < v →
        (OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),Side.south⟩ ↔ t = w) ∧
        (OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide I z).opposite⟩ ↔ t = w) := by
  obtain ⟨r, w, ur, -, re, eq, qw, wv, we, order⟩ :=
    y_four_one_visit_order u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨large, hz, hfar, small, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hI := large.2.1
  have hJ : (2*z-I) % 2 = 0 := by omega
  have hJ0 : 2*z-I ≠ 0 := by omega
  have weight : edgeWeight u v ⟨(2*z-I,0),Side.north⟩ ≤ 1 := by
    rcases even_column_dichotomy u v hu hv huv h (2*z-I) hJ hJ0 with g | g
    · exact g.1
    · exact absurd ⟨hJ0, hJ, g.1⟩ small
  have away := fun t h1 h2 => (order t h1 h2).2.2.2.1
  have uw : u ≤ w := by omega
  -- the use at w visits J, which then uses north
  have nJ : OnGamma (lapIter w Parity.blank) ⟨(2*z-I,0),Side.north⟩ := by
    refine Classical.byContradiction fun g => ?_
    have k := (even_visits w (2*z-I) hJ hJ0).trans ((ind_zero_iff w 0 _).mpr g)
    exact quiet_side k _ ((side_step hz w (2*z-I) z 0 (by omega)).mpr ((away w uw wv).mpr rfl))
  refine ⟨w, qw, wv, we, fun t h1 h2 => ⟨(south_above t (2*z-I) 0).trans ⟨fun g => ?_, fun g => ?_⟩, away t h1 h2⟩⟩
  · exact unique_use u v _ weight t w h1 h2 uw wv g nJ
  · exact g ▸ nJ

/-- **The south side of L in the profile (3, 0).** If the sides of Z towards and away from P have weights 3 and 0, the south side of L is
used on no lap of [u, v) other than e. A use at e is not asserted. -/
theorem y_three_zero_left_south (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) :
    ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),Side.south⟩ → t = e := by
  -- hA names the profile. The proof needs only the weight zero in hB
  have _ := hA
  intro t h1 h2 hL
  obtain ⟨large, hz, hfar, small, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  rw [← dir, ← side] at hout
  have hI := large.2.1
  have hJ : (2*z-I) % 2 = 0 := by omega
  have hJ0 : 2*z-I ≠ 0 := by omega
  have hm := linkSide_horizontal I z
  -- J uses north, and its side towards Z has weight zero, so it uses the other side
  have nJ := (south_above t (2*z-I) 0).mp hL
  have inner : ¬ OnGamma (lapIter t Parity.blank) ⟨(2*z-I,0),linkSide I z⟩ := fun g =>
    unused_of_zero u v _ hB t h1 h2 ((side_step hz t (2*z-I) z 0 (by omega)).mp g)
  have outer : OnGamma (lapIter t Parity.blank) ⟨(2*z-I,0),(linkSide I z).opposite⟩ :=
    Classical.byContradiction fun g => quiet_side (quiet_of_sides t _ _ inner g) _ nJ
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  have ea : a = I - z := by
    refine Classical.byContradiction fun ne => ?_
    have tests := selected_corner_tests u v hu hv huv h I z hsel hfar t h1 h2 a hodd hca
    have signed := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a hodd hc (2*z-I) hJ hJ0
    unfold WestOK EastOK at tests signed
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r] at outer
    · have k1 := (tests.1 g (by omega)).1
      have k2 := signed.1 outer
      omega
    · have k1 := (tests.2 g (by omega)).1
      have k2 := signed.2 outer
      omega
  rw [ea] at hca
  rcases crossing_loop_or_double u v I z hz hout t h1 h2 hca with g | g
  · exact absurd hL (quiet_side (reflected_loop_above_zero t g (2*z-I,1) (Int.le_refl 1)) _)
  · have hY : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hca
    rw [dir] at hY
    rcases (ha.2.2.2.2 t h1 h2).2.2.2.2.mp ⟨g.2, hY⟩ with k | k
    · exact k
    · -- a use at the odd lap q would be the only use of a side with an even number of odd uses
      have odd : t % 2 = 1 := k ▸ ha.2.2.1.2.2.1
      have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
        rcases hm with r | r <;> rw [r]
        · exact Or.inr rfl
        · exact Or.inl rfl
      have weight : edgeWeight u v ⟨(2*z-I,0),(linkSide I z).opposite⟩ ≤ 1 := by
        rcases even_column_dichotomy u v hu hv huv h (2*z-I) hJ hJ0 with w | w
        · rcases hm' with r | r <;> rw [r]
          · exact w.2.1
          · exact w.2.2
        · exact absurd ⟨hJ0, hJ, w.1⟩ small
      have even := horizontal_odd_uses_even u v hu hv huv h (2*z-I) _ hm'
      have tally := odd_uses_tally u v (Nat.le_of_lt huv) ⟨(2*z-I,0),(linkSide I z).opposite⟩
      have total := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(2*z-I,0),(linkSide I z).opposite⟩
      have par := countAt_mod_two_on_gamma t _ outer
      have next := countAt_step t ⟨(2*z-I,0),(linkSide I z).opposite⟩
      have one := (ind_one_iff t 0 _).mpr outer
      have before := countAt_mono h1 ⟨(2*z-I,0),(linkSide I z).opposite⟩
      have after := countAt_mono (show t+1 ≤ v from h2) ⟨(2*z-I,0),(linkSide I z).opposite⟩
      omega

end TurmiteLean.Highways.PlateauBoundary
