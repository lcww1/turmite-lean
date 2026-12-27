import TurmiteLean.Highways.PlateauBoundary.LocalBounds

/-!
# The crossings that use the link without south at an end of the large columns

**Conventions.** u < v are odd returns of the blank LLRR history with equal return data, and t is a lap of [u, v). Columns are
physical integers on either ray. The *mirror crossing* of a lap is its unique south use at an odd column a of row zero.

* `NearLargeColumn u v i z`: i is the large column nearest to the origin on its own ray, and z is the next column inwards.
* `OuterLargeColumn u v i z` (inherited): i is extreme among all large columns, and z is the next column outwards.
* `RayEnd u v i`: i is an end of one of these two kinds. One column may be of both kinds. A near column at distance 2 is an
  end, although the statements on near links below need distance at least 4.
* `rayBlock i`: the block of the origin that pairs its south side with the side towards i, `left` for i < 0, else `right`.

**Results.**
* `outer_link_iff`: at an outer end `linkAlone` holds exactly on the laps that visit i and cross on the opposite ray.
* `near_link_iff`: at a near end of distance at least 4 it holds exactly on the laps that visit i and cross at the neighbour
  of the origin on the same ray.
* `outer_link_charge`: if all large columns are on one ray, the outer count is at most the number of double visits to the
  origin in the block pointing towards i.
* `near_link_charge`: the near count is at most the number of double visits in the block pointing away from i. Large columns
  on the other ray are allowed.

**Scope.** The separation v - u is arbitrary. The large columns need not be contiguous. The one-ray hypothesis occurs only in
`outer_link_charge`. The signed corner test gives necessary conditions for the use of a side. A side is shown to be used only
by means of a visit to i together with the exclusion of its other side. It is not shown that any end exists.

**Route.** An active crossing has a large neighbour, which removes all other columns between the origin and a near end and
beyond an outer end. For the charges the crossing is at a neighbour of the origin whose outward weight is zero. If the origin
paired south with the side towards this neighbour, the lap would be a reflected loop and would miss i.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The large column i is nearest to the origin on its own ray and z is the adjacent column towards the origin. -/
def NearLargeColumn (u v : Nat) (i z : Int) : Prop :=
  LargeColumn u v i ∧
    ((i ≤ -2 ∧ z = i + 1 ∧ ∀ k : Int, LargeColumn u v k → k < 0 → k ≤ i) ∨
     (2 ≤ i ∧ z = i - 1 ∧ ∀ k : Int, LargeColumn u v k → 0 < k → i ≤ k))

/-- The column i is a near end or an outer end of the large columns. -/
def RayEnd (u v : Nat) (i : Int) : Prop :=
  ∃ z : Int, NearLargeColumn u v i z ∨ OuterLargeColumn u v i z

/-- The origin block that pairs south with the side towards i, for i ≠ 0. -/
def rayBlock (i : Int) : Rotor := if i < 0 then .left else .right

theorem rayBlock_neg {i : Int} (h : i < 0) : rayBlock i = .left := ite_eq_left h

theorem rayBlock_pos {i : Int} (h : 0 < i) : rayBlock i = .right := ite_eq_right (by omega)

/-! ## One lap -/

/-- A nonzero column with a south use is the odd crossing column of the lap. -/
private theorem south_iff (t : Nat) (a : Int) (ha : a % 2 = 1) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    ∀ x : Int, OnGamma (lapIter t Parity.blank) ⟨(x,0),Side.south⟩ ↔ x = 0 ∨ x = a := by
  obtain ⟨b, hb, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have e : a = b := by
    rcases (hiff a).mp hc with e | e
    · omega
    · exact e
  subst e
  exact hiff

/-- At a nonzero even column a lap uses north exactly when it uses a horizontal side. A used horizontal side satisfies the
signed corner test. -/
private theorem even_lap (t : Nat) (a : Int) (ha : a % 2 = 1) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a))
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩ → WestOK a i) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ → EastOK a i) := by
  have c := signed_corner_test (tiling (lapIter t Parity.blank)) axisEdge a ha (south_iff t a ha hc) i hi hne
  refine ⟨?_, c.1, c.2⟩
  have s := even_south_zero t 0 i hi hne
  have ns := ind_ns t 0 (i,0)
  have ew := ind_ew t 0 (i,0)
  have n1 := ind_le_one t 0 ⟨(i,0),Side.north⟩
  have hN : _ ↔ OnGamma (lapIter t Parity.blank) _ := ind_one_iff t 0 ⟨(i,0),Side.north⟩
  have hE : _ ↔ OnGamma (lapIter t Parity.blank) _ := ind_one_iff t 0 ⟨(i,0),Side.east⟩
  have hW : _ ↔ OnGamma (lapIter t Parity.blank) _ := ind_one_iff t 0 ⟨(i,0),Side.west⟩
  rw [← hN, ← hE, ← hW]
  have l1 := ind_le_one t 0 ⟨(i,0),Side.east⟩
  have l2 := ind_le_one t 0 ⟨(i,0),Side.west⟩
  omega

/-- `linkAlone` in terms of the side of (i, 0) and of the crossing column. -/
private theorem link_alone_iff (t : Nat) (a : Int) (ha : a % 2 = 1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) (i z : Int) (hne : z ≠ 0) :
    (z = i - 1 → (linkAlone i z t ↔ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩ ∧ z ≠ a)) ∧
    (z = i + 1 → (linkAlone i z t ↔ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ ∧ z ≠ a)) := by
  have s := south_iff t a ha hc z
  have s' : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ ↔ z ≠ a := by
    rw [s]
    omega
  have x := onGamma_cross (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases link_cases i z (Or.inl e) with ⟨-, -, r⟩ | ⟨e', -⟩
    · rw [r] at x
      exact and_congr x.symm s'
    · omega
  · rcases link_cases i z (Or.inr e) with ⟨e', -⟩ | ⟨-, -, r⟩
    · omega
    · rw [r] at x
      exact and_congr x.symm s'

/-- **Outer ends.** At an outer end i, a lap uses the link and not the south side of z exactly when it visits i and its mirror
crossing a lies on the ray opposite to i. -/
theorem outer_link_iff (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : OuterLargeColumn u v i z)
    (t : Nat) (ht : u ≤ t) (htv : t < v)
    (a : Int) (ha : a % 2 = 1) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    linkAlone i z t ↔
      OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧
      ((i < 0 ∧ 0 < a) ∨ (0 < i ∧ a < 0)) := by
  obtain ⟨hl, hside⟩ := ho
  have hi := hl.2.1
  obtain ⟨hn, hw, he⟩ := even_lap t a ha hc i hi hl.1
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  unfold WestOK at hw
  unfold EastOK at he
  rcases hside with ⟨hi2, hz, hmin⟩ | ⟨hi2, hz, hmax⟩
  · rw [(link_alone_iff t a ha hc i z (by omega)).1 hz, hn]
    refine ⟨fun ⟨g, hne⟩ => ⟨Or.inl g, Or.inl ⟨by omega, ?_⟩⟩, fun ⟨g, hs⟩ => ⟨?_, by omega⟩⟩
    · have k := hw g
      apply Classical.byContradiction
      intro hneg
      rcases adj (by omega) with l | l
      · have := hmin _ l; omega
      · have := hmin _ l; omega
    · rcases g with g | g
      · exact g
      · have := he g; omega
  · rw [(link_alone_iff t a ha hc i z (by omega)).2 hz, hn]
    refine ⟨fun ⟨g, hne⟩ => ⟨Or.inr g, Or.inr ⟨by omega, ?_⟩⟩, fun ⟨g, hs⟩ => ⟨?_, by omega⟩⟩
    · have k := he g
      apply Classical.byContradiction
      intro hneg
      rcases adj (by omega) with l | l
      · have := hmax _ l; omega
      · have := hmax _ l; omega
    · rcases g with g | g
      · have := hw g; omega
      · exact g

/-- **Near ends.** At a near end i of distance at least 4, a lap uses the link and not the south side of z exactly when it
visits i and its mirror crossing is the neighbour of the origin on the ray of i. -/
theorem near_link_iff (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hn : NearLargeColumn u v i z) (hd : i ≤ -4 ∨ 4 ≤ i)
    (t : Nat) (ht : u ≤ t) (htv : t < v)
    (a : Int) (ha : a % 2 = 1) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    linkAlone i z t ↔
      OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧
      ((i < 0 ∧ a = -1) ∨ (0 < i ∧ a = 1)) := by
  obtain ⟨hl, hside⟩ := hn
  have hi := hl.2.1
  obtain ⟨hn, hw, he⟩ := even_lap t a ha hc i hi hl.1
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  unfold WestOK at hw
  unfold EastOK at he
  rcases hside with ⟨hi2, hz, hmax⟩ | ⟨hi2, hz, hmin⟩
  · rw [(link_alone_iff t a ha hc i z (by omega)).2 hz, hn]
    refine ⟨fun ⟨g, hne⟩ => ⟨Or.inr g, Or.inl ⟨by omega, ?_⟩⟩, fun ⟨g, hs⟩ => ⟨?_, by omega⟩⟩
    · have k := he g
      apply Classical.byContradiction
      intro hneg
      rcases adj (by omega) with l | l
      · have := hmax _ l (by omega); omega
      · have := hmax _ l (by omega); omega
    · rcases g with g | g
      · have := hw g; omega
      · exact g
  · rw [(link_alone_iff t a ha hc i z (by omega)).1 hz, hn]
    refine ⟨fun ⟨g, hne⟩ => ⟨Or.inl g, Or.inr ⟨by omega, ?_⟩⟩, fun ⟨g, hs⟩ => ⟨?_, by omega⟩⟩
    · have k := hw g
      apply Classical.byContradiction
      intro hneg
      rcases adj (by omega) with l | l
      · have := hmin _ l (by omega); omega
      · have := hmin _ l (by omega); omega
    · rcases g with g | g
      · exact g
      · have := he g; omega

/-! ## Charging a lap to a double visit of the origin -/

private theorem origin_table : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem horizontal_table : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east ∧ T.mate Side.west = Side.north) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west ∧ T.mate Side.east = Side.north) := by
  intro T
  cases T <;> decide

/-- A lap crossing at -1 without the outward side of (-1, 0) and with a north use in row zero visits the origin twice in the
block `right`. -/
private theorem west_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases horizontal_table (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2, -⟩ | ⟨-, e2, -⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨r, e1⟩) i)
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

/-- A lap crossing at 1 without the outward side of (1, 0) and with a north use in row zero visits the origin twice in the
block `left`. -/
private theorem east_charge (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases horizontal_table (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2, -⟩ | ⟨e1, e2, -⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_table (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      refine ⟨r, ?_⟩
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨r, e1⟩) i)

/-! ## The outward sides of the neighbours of the origin -/

/-- The horizontal weights of a nonzero even column that is not large are at most one. -/
theorem not_large_side_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) (hl : ¬ LargeColumn u v i) :
    edgeWeight u v ⟨(i,0),Side.east⟩ ≤ 1 ∧ edgeWeight u v ⟨(i,0),Side.west⟩ ≤ 1 := by
  rcases even_column_dichotomy u v hu hv huv h i hi hne with ⟨-, g⟩ | ⟨g, -⟩
  · exact g
  · exact absurd ⟨hne, hi, g⟩ hl

/-- The outward weights of the two neighbours of the origin are multiples of four. -/
theorem neighbour_outward_four_dvd (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    4 ∣ edgeWeight u v ⟨(-1,0),Side.west⟩ ∧ 4 ∣ edgeWeight u v ⟨(1,0),Side.east⟩ :=
  ⟨(off_mask_four_dvd u v hu hv huv h (-1) fun hx => (mask_ne u v hu hv h (-1) hx).2.2 rfl).2,
   (off_mask_four_dvd u v hu hv huv h 1 fun hx => (mask_ne u v hu hv h 1 hx).2.1 rfl).1⟩

/-- If (-2, 0) is not large, the outward side of (-1, 0) has weight zero, and similarly for (2, 0) and (1, 0). -/
theorem neighbour_outward_zero (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    (¬ LargeColumn u v (-2) → edgeWeight u v ⟨(-1,0),Side.west⟩ = 0) ∧
    (¬ LargeColumn u v 2 → edgeWeight u v ⟨(1,0),Side.east⟩ = 0) := by
  have d := neighbour_outward_four_dvd u v hu hv huv h
  have eW : edgeWeight u v ⟨(-2,0),Side.east⟩ = edgeWeight u v ⟨(-1,0),Side.west⟩ := edgeWeight_east_west u v (-2)
  have eE : edgeWeight u v ⟨(1,0),Side.east⟩ = edgeWeight u v ⟨(2,0),Side.west⟩ := edgeWeight_east_west u v 1
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have := (not_large_side_weights u v hu hv huv h (-2) (by decide) (by decide) g).1
    omega
  · have := (not_large_side_weights u v hu hv huv h 2 (by decide) (by decide) g).2
    omega

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

private theorem crossing_exists (t : Nat) :
    ∃ a : Int, a % 2 = 1 ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge a) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  exact ⟨a, ha, (hiff a).mpr (Or.inr rfl)⟩

/-- **The outer charge.** If all large columns lie on the ray of the outer end i, then its count is at most the number of
double visits to the origin in the block that points towards i. -/
theorem outer_link_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (ho : OuterLargeColumn u v i z)
    (hone : ∀ k : Int, LargeColumn u v k → rayBlock k = rayBlock i) :
    linkCount u v i z ≤ lapTally u (blockDouble (0,0) (rayBlock i)) (v-u) := by
  refine window_tally_mono u v _ _ fun t ht htv hla => ?_
  obtain ⟨a, ha, hc⟩ := crossing_exists t
  obtain ⟨hN, hs⟩ := (outer_link_iff u v hu hv huv h i z ho t ht htv a ha hc).mp hla
  have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
  have zero := neighbour_outward_zero u v hu hv huv h
  rcases hs with ⟨hi, hs⟩ | ⟨hi, hs⟩
  · rw [rayBlock_neg hi] at hone ⊢
    have neg : ∀ k : Int, 0 < k → ¬ LargeColumn u v k := fun k hk l => by
      have e := hone k l
      rw [rayBlock_pos hk] at e
      cases e
    have e : a = 1 := by
      apply Classical.byContradiction
      intro hne
      rcases adj (by omega) with l | l
      · exact neg _ (by omega) l
      · exact neg _ (by omega) l
    subst e
    exact east_charge t hc (unused_of_zero u v _ (zero.2 (neg 2 (by decide))) t ht htv) i hN
  · rw [rayBlock_pos hi] at hone ⊢
    have pos : ∀ k : Int, k < 0 → ¬ LargeColumn u v k := fun k hk l => by
      have e := hone k l
      rw [rayBlock_neg hk] at e
      cases e
    have e : a = -1 := by
      apply Classical.byContradiction
      intro hne
      rcases adj (by omega) with l | l
      · exact pos _ (by omega) l
      · exact pos _ (by omega) l
    subst e
    exact west_charge t hc (unused_of_zero u v _ (zero.1 (pos (-2) (by decide))) t ht htv) i hN

/-- **The near charge.** The count of a near end i of distance at least 4 is at most the number of double visits to the origin
in the block that points away from i. -/
theorem near_link_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hn : NearLargeColumn u v i z) (hd : i ≤ -4 ∨ 4 ≤ i) :
    linkCount u v i z ≤ lapTally u (blockDouble (0,0) (rayBlock (-i))) (v-u) := by
  refine window_tally_mono u v _ _ fun t ht htv hla => ?_
  obtain ⟨a, ha, hc⟩ := crossing_exists t
  obtain ⟨hN, hs⟩ := (near_link_iff u v hu hv huv h i z hn hd t ht htv a ha hc).mp hla
  have zero := neighbour_outward_zero u v hu hv huv h
  obtain ⟨-, hside⟩ := hn
  rcases hs with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · rw [rayBlock_pos (by omega)]
    have far : ¬ LargeColumn u v (-2) := fun l => by
      rcases hside with ⟨-, -, hm⟩ | ⟨h2, -⟩
      · have := hm _ l (by decide); omega
      · omega
    exact west_charge t hc (unused_of_zero u v _ (zero.1 far) t ht htv) i hN
  · rw [rayBlock_neg (by omega)]
    have far : ¬ LargeColumn u v 2 := fun l => by
      rcases hside with ⟨h2, -⟩ | ⟨-, -, hm⟩
      · omega
      · have := hm _ l (by decide); omega
    exact east_charge t hc (unused_of_zero u v _ (zero.2 far) t ht htv) i hN

end TurmiteLean.Highways.PlateauBoundary
