import TurmiteLean.Highways.PlateauBoundary.OneLevelSchedule

/-!
# Selected interfaces in the direction of the unmarked neighbour

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. Laps are absolute and lie in [u, v).
V = `rayRises u v true + rayRises u v false` and s = `columnLevel u v (-2) + columnLevel u v 2`. The integers I and z are signed
physical columns on row zero, negative to the west. The capital I is not the lap i of `OneLevelOutwardOrder`.

**Notation.** For a rotor b, X = `pairCell b` is the marked neighbour of the origin and Y = `pairCell (otherBlock b)` the other one.
The laps m, e (even) and q (odd) are those of `OneLevelDoubles`. Of the four double visits to the origin, those at e and q cross
at Y. At an interface (I, z) let J be the level of I, A the weight of the side of (z, 0) towards I, B the weight of the opposite
side, and L the number of laps of [u, v) that use the side towards I without using the south side of (z, 0). Such a lap may use
other sides as well.

**Results.**
* `selected_link_alone_double`: let (I, z) be a selected interface with |z| ≥ 3, and let the side of (I - z, 0) pointing away from the
  origin have weight zero. A lap counted by L crosses row zero at I - z, is not a reflected loop, and visits the origin twice from
  the block `rayBlock (z - I)`. Neither the length v - u nor the levels are restricted.
* `one_level_y_link_bound`: if moreover the laps are as in `OneLevelDoubles` and (I - z, 0) = Y, the laps counted by L are among e
  and q, and L ≤ 2.
* `eight_equality_y_interface_bounds`: if v - u = 8V + 8 and s = 1, every selected interface with (I - z, 0) = Y satisfies
  `OneLevelYBounds`. In particular 2J - 1 ≤ L ≤ 2, J = 1 and A is 3 or 4. If A = 3 only q is counted by L, and if A = 4 exactly
  e and q are.
* `eight_equality_one_y_interface`: if v - u = 8V + 8 and s = 1, there are a block and laps with the allocation, the outward order
  and the eight-lap schedule, together with such an interface.

**Route.** A lap counted by L uses north at I. The end condition puts its crossing at I - z, and a reflected loop does not visit
row one. As the outward side is unused, the lap doubles the origin. Of the origin doubles only e and q cross at Y.
At equality the outward weight of Y is zero, so the level at distance two on the side of Y is zero. This gives |z| ≥ 3 and a
column 2z - I that is not large. The rise bounds are equalities on both rays, so the south weight of (z, 0) is 2J. The exact charges
give J odd laps, A - 3J even laps and A - 2J laps in all. With L ≤ 2 this leaves J = 1. If A = 3 and B = 1, the balance of the
two blocks at (z, 0) contradicts the parity of their units.

**Scope.** (I - z, 0) = Y fixes only the direction of the interface. The column I may be the near end on the ray of Y, or the outer
end on the other ray when all large columns lie there. The natural order of e and q and the parity of m are not restricted.
The conclusions are necessary conditions. It is not shown that such a pair u < v exists, nor that none does, and neither value
of A is excluded. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- (I, z) is a selected interface whose direction I - z is that of Y = `pairCell (otherBlock b)`. The column I need not lie on the
ray of Y. -/
def SelectedOnY (u v : Nat) (b : Rotor) (I z : Int) : Prop :=
  SelectedInterface u v I z ∧ (I-z, 0) = pairCell (otherBlock b)

/-- The geometry, weights and link laps at the interface (I, z). Here J is the level of I, A and B are the weights of the sides of
(z, 0) towards and away from I, and L is the number of laps that use the side towards I without the south side of (z, 0). The last
clause says that in [u, v) these laps are q alone if A = 3, and exactly e and q if A = 4. -/
def OneLevelYBounds (u v e q : Nat) (I z : Int) : Prop :=
  let J := columnLevel u v I
  let A := edgeWeight u v ⟨(z,0),linkSide I z⟩
  let B := edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩
  let L := linkCount u v I z
  LargeColumn u v I ∧ (z = I-1 ∨ z = I+1) ∧ (z ≤ -3 ∨ 3 ≤ z) ∧
  ¬ LargeColumn u v (2*z-I) ∧ columnLevel u v (2*z-I) = 0 ∧
  edgeWeight u v (axisHalfEdge z) = 2 * J ∧
  2 * J ≤ L + 1 ∧ L ≤ 2 ∧ L + 2 * J = A ∧
  J = 1 ∧ (A = 3 ∨ A = 4) ∧ B ≤ 1 ∧ (A = 3 → B = 0) ∧
  oddLinks u v I z = 1 ∧ evenLinks u v I z + 3 = A ∧
  ∀ t : Nat, u ≤ t → t < v →
    (linkAlone I z t ↔ t = q ∨ (t = e ∧ A = 4))

/-! ## Tallies -/

open Classical in
/-- Copied from the private `tally_step` in OneLevelDoubles.lean. -/
private theorem tally_step (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + (if P (u+n) then 1 else 0) := rfl

/-- A lap with P makes the tally positive. Copied from the private `tally_pos` in OneLevelDoubles.lean. -/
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

/-- A positive tally has a lap. Adapted from the private `exists_of_tally_pos` in OddCharges.lean. -/
private theorem tally_witness (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · rw [tally_step, ite_eq_right hP] at h
      obtain ⟨t, a, b, c⟩ := tally_witness u P n h
      exact ⟨t, a, by omega, c⟩

/-- If p is the only lap of the window that can satisfy P, the tally is at most one. -/
private theorem tally_le_one (u : Nat) (P : Nat → Prop) (p : Nat) :
    ∀ n, (∀ t, u ≤ t → t < u + n → P t → t = p) → lapTally u P n ≤ 1
  | 0, _ => Nat.zero_le _
  | n+1, h => by
    rw [tally_step]
    by_cases hP : P (u+n)
    · have none : ¬ 0 < lapTally u P n := fun g => by
        obtain ⟨t, a, b, c⟩ := tally_witness u P n g
        have := h t a (by omega) c
        have := h (u+n) (by omega) (by omega) hP
        omega
      rw [ite_eq_left hP]
      omega
    · have := tally_le_one u P p n fun t a b => h t a (by omega)
      rw [ite_eq_right hP]
      omega

/-! ## A link lap next to the origin

The declarations of this section are copies of the private declarations of these names in TwoParity.lean. -/

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

private theorem upper_south (t : Nat) (x : Int) :
    OnGamma (lapIter t Parity.blank) ⟨(x,1),Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(x,0),Side.north⟩ :=
  (onGamma_cross (lapIter t Parity.blank) ⟨(x,1),Side.south⟩).symm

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

/-- At a selected interface i is large and z is adjacent to it. -/
private theorem selected_geometry {u v : Nat} {i z : Int} (hsel : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · exact ⟨hl, by omega⟩
  · exact ⟨hl, by omega⟩

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
include hu hv huv h hsel hfar

/-- A lap that uses the link without south at z crosses at i - z, visits i, and is not a reflected loop. -/
private theorem link_alone_crossing (t : Nat) (ht : u ≤ t) (htv : t < v) (hla : linkAlone i z t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧ ¬ (WestLoopAt t ∨ EastLoopAt t) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hc := (hiff a).mpr (Or.inr rfl)
  have key : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧ a = i - z := by
    rcases hsel with hn | ⟨ho, hone⟩
    · have hside := hn.2
      have hi := hn.1.2.1
      obtain ⟨hN, hs⟩ := (near_link_iff u v hu hv huv h i z hn (by omega) t ht htv a ha hc).mp hla
      exact ⟨hN, by omega⟩
    · obtain ⟨hN, hs⟩ := (outer_link_iff u v hu hv huv h i z ho t ht htv a ha hc).mp hla
      refine ⟨hN, ?_⟩
      have sign := fun k (l : LargeColumn u v k) => ray_sign (hone k l) l.1 ho.1.1
      have hside := ho.2
      have near : ¬ (a ≤ -3 ∨ 3 ≤ a) := fun g => by
        rcases active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩ with l | l
        · have := sign _ l; omega
        · have := sign _ l; omega
      omega
  refine ⟨key.2 ▸ hc, fun g => ?_⟩
  exact (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _ ((upper_south t i).mpr key.1)

omit hu hv huv h hfar in
/-- If the outward weight at i - z is zero, a crossing there is a reflected loop or a double of the origin in the block
`rayBlock (z-i)`. -/
private theorem crossing_loop_or_double (hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z))) :
    (WestLoopAt t ∨ EastLoopAt t) ∨ blockDouble (0,0) (rayBlock (z-i)) t := by
  have out := unused_of_zero u v _ hout t ht htv
  rcases link_cases i z (selected_geometry hsel).2 with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [r, show i - z = 1 by omega] at out
    rw [show i - z = 1 by omega] at hc
    rw [show z - i = -1 by omega]
    exact (east_loop_or_double t hc out).imp_left Or.inr
  · rw [r, show i - z = -1 by omega] at out
    rw [show i - z = -1 by omega] at hc
    rw [show z - i = 1 by omega]
    exact (west_loop_or_double t hc out).imp_left Or.inl

end Interface

/-- **A link lap is an origin double.** Let (I, z) be a selected interface with |z| ≥ 3 whose outward weight at (I - z, 0) is zero.
A lap of [u, v) that uses the side of (z, 0) towards I without its south side crosses row zero at I - z, is not a reflected loop,
and visits the origin twice from the block `rayBlock (z-I)`. -/
theorem selected_link_alone_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (I z : Int) (hsel : SelectedInterface u v I z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (hout : edgeWeight u v ⟨(I-z,0),linkSide I z⟩ = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hl : linkAlone I z t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge (I-z)) ∧
    ¬ (WestLoopAt t ∨ EastLoopAt t) ∧
    blockDouble (0,0) (rayBlock (z-I)) t := by
  obtain ⟨hc, noloop⟩ := link_alone_crossing u v hu hv huv h I z hsel hfar t ht htv hl
  exact ⟨hc, noloop, (crossing_loop_or_double u v I z hsel hout t ht htv hc).resolve_left noloop⟩

/-! ## The link laps in the direction of Y -/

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

/-- **At most two link laps.** Let the laps be as in `OneLevelDoubles`, let (I, z) be a selected interface with (I - z, 0) = Y and
|z| ≥ 3, and let the outward weight of Y be zero. Then the laps of [u, v) that use the side of (z, 0) towards I without its south
side are among e and q, and there are at most two. -/
theorem one_level_y_link_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hfar : z ≤ -3 ∨ 3 ≤ z)
    (hout : edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0) :
    (∀ t : Nat, u ≤ t → t < v → linkAlone I z t → t = e ∨ t = q) ∧
    linkCount u v I z ≤ 2 := by
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, ⟨-, -, he, -⟩, ⟨-, -, hq, -⟩, -, doubles⟩ := ha
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  have hout' : edgeWeight u v ⟨(I-z,0),linkSide I z⟩ = 0 := by
    rw [dir, side]
    exact hout
  have laps : ∀ t : Nat, u ≤ t → t < v → linkAlone I z t → t = e ∨ t = q := fun t ht htv hl => by
    obtain ⟨hc, -, hd⟩ := selected_link_alone_double u v hu hv huv h I z hsel hfar hout' t ht htv hl
    have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
    rw [dir] at hc'
    exact (doubles t ht htv).2.2.2.2.mp ⟨hd.2, hc'⟩
  refine ⟨laps, ?_⟩
  have odd : oddLinks u v I z ≤ 1 := tally_le_one u _ q (v-u) fun t a b g => by
    have := g.1
    rcases laps t a (by omega) g.2 with k | k <;> omega
  have even : evenLinks u v I z ≤ 1 := tally_le_one u _ e (v-u) fun t a b g => by
    have := g.1
    rcases laps t a (by omega) g.2 with k | k <;> omega
  have parts := links_partition u v I z
  omega

/-! ## The geometry from the level on the side of Y -/

/-- A large column has positive level, and a nonzero even column that is not large has level zero. Copied from the private
declaration of this name in OneLevel.lean. -/
private theorem level_large (u v : Nat) (i : Int) :
    (LargeColumn u v i → 1 ≤ columnLevel u v i) ∧
    (i % 2 = 0 → i ≠ 0 → ¬ LargeColumn u v i → columnLevel u v i = 0) := by
  unfold columnLevel
  refine ⟨fun l => ?_, fun hi hne hl => ?_⟩
  · have := l.2.2
    omega
  · have : ¬ 7 ≤ edgeWeight u v ⟨(i,0),Side.north⟩ := fun g => hl ⟨hne, hi, g⟩
    omega

/-- If the outward weight of Y is zero, the level at distance two on the side of Y is zero. -/
private theorem direction_level (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (b : Rotor) (hout : edgeWeight u v ⟨pairCell (otherBlock b),pairSide (otherBlock b)⟩ = 0) :
    (b = .left → columnLevel u v 2 = 0) ∧ (b = .right → columnLevel u v (-2) = 0) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    have d : edgeWeight u v ⟨pairCell (rayBlock 2),pairSide (rayBlock 2)⟩ =
        4 * columnLevel u v (if (2 : Int) < 0 then -2 else 2) :=
      directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at d
    have hout' : edgeWeight u v ⟨pairCell .right,pairSide .right⟩ = 0 := hout
    omega
  · subst e
    have d : edgeWeight u v ⟨pairCell (rayBlock (-2)),pairSide (rayBlock (-2))⟩ =
        4 * columnLevel u v (if (-2 : Int) < 0 then -2 else 2) :=
      directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at d
    have hout' : edgeWeight u v ⟨pairCell .left,pairSide .left⟩ = 0 := hout
    omega

/-- The geometry of a selected interface when the level at 2 (I - z) is zero. Adapted from `zero_selected_geometry` in
OddCharges.lean, which assumes level zero at both -2 and 2. At an outer end I may be -2 or 2. -/
private theorem directional_geometry (u v : Nat) (I z : Int) (hsel : SelectedInterface u v I z)
    (hz : columnLevel u v (2*(I-z)) = 0) :
    LargeColumn u v I ∧ (z = I-1 ∨ z = I+1) ∧ (z ≤ -3 ∨ 3 ≤ z) ∧ ¬ LargeColumn u v (2*z-I) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · have he := hl.2.1
    have ne : I ≠ 2*(I-z) := fun e => by
      have pos := (level_large u v I).1 hl
      rw [← e] at hz
      omega
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l (by omega); omega⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l (by omega); omega⟩
  · have he := hl.2.1
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l; omega⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l; omega⟩

/-! ## The weights -/

/-- The side of (z, 0) away from i has weight at most one if the other even neighbour is not large. Copied from the private
declaration of this name in OddUses.lean. -/
private theorem away_weight_le_one (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hi : i % 2 = 0) (hz : z = i-1 ∨ z = i+1) (hfar : z ≤ -3 ∨ 3 ≤ z) (hsmall : ¬ LargeColumn u v (2*z-i)) :
    edgeWeight u v ⟨(z,0),(linkSide i z).opposite⟩ ≤ 1 := by
  have w := not_large_side_weights u v hu hv huv h (2*z-i) (by omega) (by omega) hsmall
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · rw [show 2*z-i = z-1 by omega] at w
    have x := edgeWeight_east_west u v (z-1)
    rw [Int.sub_add_cancel] at x
    rw [r]
    show edgeWeight u v ⟨(z,0),Side.west⟩ ≤ 1
    omega
  · rw [show 2*z-i = z+1 by omega] at w
    have x := edgeWeight_east_west u v z
    rw [r]
    show edgeWeight u v ⟨(z,0),Side.east⟩ ≤ 1
    omega

/-- The units of the two blocks at m differ by at most one if the rotors at the two ends agree. Copied from the private
declaration of this name in TwoParity.lean. -/
private theorem side_balance (u v : Nat) (huv : u ≤ v) (x : Cell) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hr : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x)) :
    blockUnits u v x (rS (oddColour x) m) ≤ blockUnits u v x (rS (oddColour x) m.opposite) + 1 ∧
    blockUnits u v x (rS (oddColour x) m.opposite) ≤ blockUnits u v x (rS (oddColour x) m) + 1 := by
  have b := block_balance u v huv x hr
  have t : ∀ (col : Bool) (m : Side), (m = Side.east ∨ m = Side.west) →
      (rS col m = .left ∧ rS col m.opposite = .right) ∨ (rS col m = .right ∧ rS col m.opposite = .left) := by
    intro col m hm
    rcases hm with rfl | rfl <;> cases col <;> decide
  rcases t (oddColour x) m hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact b
  · rw [e1, e2]; exact b.symm

/-- If `ray_rises_bound` is an equality on each ray, the south weight of an odd column z of distance at least three is twice the
difference of the levels of its two even neighbours. Copied from the private declaration of this name in OneLevel.lean. -/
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

/-- If the side towards I has weight 3, the south side weight 2 and the third side weight at most 1, that weight is 0. The two blocks
would otherwise have two units each, while the units of the block pairing south with the link are odd. Adapted from the private
`no_even_links_weights` in TwoParity.lean. -/
private theorem away_weight_zero (u v : Nat) (huv : u < v) (h : BlankReturnDataEq u v) (I z : Int)
    (hS : edgeWeight u v (axisHalfEdge z) = 2) (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ ≤ 1) :
    edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0 := by
  have hle := Nat.le_of_lt huv
  have hm := linkSide_horizontal I z
  have S : edgeWeight u v ⟨(z,0),Side.south⟩ = 2 := hS
  obtain ⟨C, k1, k2, -⟩ := cell_block_counts u v hle (z,0) (linkSide I z) hm
  have b := side_balance u v hle (z,0) (linkSide I z) hm (h.2.1 (z,0))
  omega

/-! ## The bounds at equality -/

/-- **The bounds in the direction of Y.** Let v - u = 8V + 8 and s = 1, and let the laps be as in `OneLevelDoubles`. Every selected
interface (I, z) with (I - z, 0) = Y satisfies `OneLevelYBounds`. The geometry, the weights and the bounds are conclusions, and
the order of e and q is not restricted. -/
theorem eight_equality_y_interface_bounds (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z) :
    OneLevelYBounds u v e q I z := by
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  have hz : columnLevel u v (2*(I-z)) = 0 := by
    have level := direction_level u v hu hv huv h b hout
    rcases direction_cases b I z hy.2 with ⟨r, k, -⟩ | ⟨r, k, -⟩
    · rw [k]
      exact level.1 r
    · rw [k]
      exact level.2 r
  obtain ⟨hl, hadj, hfar, hsmall⟩ := directional_geometry u v I z hy.1 hz
  have he := hl.2.1
  have zero := (level_large u v (2*z-I)).2 (by omega) (by omega) hsmall
  have pos := (level_large u v I).1 hl
  have total : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2) :=
    (eight_equality_levels u v hu hv huv h heq).2.2.1.mp (by omega)
  have charge := tight_interface_charge u v hu hv huv h total I z hl hadj hfar hsmall
  obtain ⟨laps, two⟩ := one_level_y_link_bound u v hu hv huv h b m e q ha I z hy hfar hout
  have south : edgeWeight u v (axisHalfEdge z) = 2 * columnLevel u v I := by
    have k := tight_south u v hu hv huv h (eight_equality_positive_ray u v hu hv huv h heq (by omega)) z (by omega) hfar
    rcases hadj with g | g
    · rw [show 2*z-I = z-1 by omega] at zero
      rw [zero, show z+1 = I by omega] at k
      omega
    · rw [show 2*z-I = z+1 by omega] at zero
      rw [zero, show z-1 = I by omega] at k
      omega
  obtain ⟨c1, c2, c3⟩ := interface_exact_charges u v hu hv huv h I z hl hadj hfar hsmall south
  have away := away_weight_le_one u v hu hv huv h I z he hadj hfar hsmall
  have one : columnLevel u v I = 1 := by omega
  have odd : oddLinks u v I z = 1 := c1.trans one
  have even : evenLinks u v I z + 3 = edgeWeight u v ⟨(z,0),linkSide I z⟩ := by omega
  obtain ⟨-, ⟨-, -, pe, -⟩, ⟨-, -, pq, -⟩, -⟩ := ha
  refine ⟨hl, hadj, hfar, hsmall, zero, south, charge, two, c3, one, by omega, away,
    fun k => away_weight_zero u v huv h I z (by omega) k away, odd, even, fun t ht htv => ⟨fun g => ?_, fun g => ?_⟩⟩
  · -- an even link lap makes the even tally positive
    rcases laps t ht htv g with k | k
    · have p : 0 < evenLinks u v I z :=
        tally_pos u (fun t => t % 2 = 0 ∧ linkAlone I z t) t ht ⟨by omega, g⟩ (v-u) (by omega)
      exact Or.inr ⟨k, by omega⟩
    · exact Or.inl k
  · rcases g with k | ⟨k, four⟩
    · obtain ⟨t', a, b', c, d⟩ := tally_witness u (fun t => t % 2 = 1 ∧ linkAlone I z t) (v-u)
        (show 0 < oddLinks u v I z by omega)
      have k' : t' = t := by
        rcases laps t' a (by omega) d with r | r <;> omega
      exact k' ▸ d
    · obtain ⟨t', a, b', c, d⟩ := tally_witness u (fun t => t % 2 = 0 ∧ linkAlone I z t) (v-u)
        (show 0 < evenLinks u v I z by omega)
      have k' : t' = t := by
        rcases laps t' a (by omega) d with r | r <;> omega
      exact k' ▸ d

/-- **Existence of the interface at equality.** If v - u = 8V + 8 and s = 1, there are a block b, laps m, e, q, i and j with the
allocation, the outward order and the eight-lap schedule, and a selected interface (I, z) with (I - z, 0) = Y that satisfies
`OneLevelYBounds`. These are necessary conditions, and it is not shown that such a pair u < v exists. -/
theorem eight_equality_one_y_interface (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q i j : Nat, ∃ I z : Int,
      OneLevelDoubles u v b m e q ∧ OneLevelOutwardOrder u v b m e q i j ∧
      OneLevelSchedule u v b e q ∧ i = oneLevelLap u v e 2 ∧ j = oneLevelLap u v e 5 ∧
      SelectedOnY u v b I z ∧ OneLevelYBounds u v e q I z := by
  obtain ⟨b, m, e, q, i, j, ha, ho, hsch, hi, hj⟩ := eight_equality_one_schedule u v hu hv huv h heq hs
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  have level := direction_level u v hu hv huv h b hout
  have sel : ∃ I z : Int, SelectedOnY u v b I z := by
    cases b
    · obtain ⟨I, z, hsel, k, -⟩ := zero_side_selected_interface u v hu hv huv h 1 (Or.inr rfl) (level.1 rfl)
      exact ⟨I, z, hsel, by rw [k]; rfl⟩
    · obtain ⟨I, z, hsel, k, -⟩ := zero_side_selected_interface u v hu hv huv h (-1) (Or.inl rfl) (level.2 rfl)
      exact ⟨I, z, hsel, by rw [k]; rfl⟩
  obtain ⟨I, z, hy⟩ := sel
  exact ⟨b, m, e, q, i, j, I, z, ha, ho, hsch, hi, hj, hy,
    eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy⟩

end TurmiteLean.Highways.PlateauBoundary
