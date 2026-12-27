import TurmiteLean.Highways.PlateauBoundary.TwoParity

/-!
# The bound D ≥ 8V + 8 + d at s = 0

**Setting.** u < v are odd returns of the blank LLRR history with equal return data and D = v - u. Laps are absolute and taken
in their actual order in the window [u, v). Columns are signed physical `Int` coordinates on row zero. J is `columnLevel u v`,
and every result assumes s = J(-2) + J(2) = 0.

**Notation.**
* V = `rayRises u v true + rayRises u v false`, the sum of the level rises on the west and east rays.
* F is the sum of the tallies of `CrossesRay (-2)` and `CrossesRay 2`.
* d is the number of double visits to the origin, the sum over both blocks. Each double contributes one.
* R(t) is `neighbourResidue .left t`, that is X + Y - O modulo 4 for the symbols X, Y, O of (-1, 0), (1, 0), (0, 0) before
  the lap t.

**Results.**
* `zero_even_crossing_residue`: on an even lap with a north use in row zero, R is 2 if the lap crosses at -1 and 0 if at 1.
* `zero_selected_surplus`: the south weight at every selected interface (i, z) is at least 2 J(i) + 2.
* `zero_rise_gap_four`: 4V + 4 ≤ F.
* `zero_double_rise_bound`: 8V + 8 + d ≤ D.

**Route.** On an even lap with a north use the crossing neighbour begins at the first symbol of its block, as the mirror lap t
+ 1 crosses there in the same block. If t + 1 = v, the outward side is unused at v since the tilings at u and v agree. So the
triples (X, Y, O) are (0, 0, 2) at -1 and (2, 2, 0) at 1. The values of R at -1 and 1 are those of `zero_odd_crossing_residue`
interchanged. A selected interface without surplus would have crossings at the same neighbour on laps of both parities, by
`tight_interface_two_parities`, and this contradicts the constancy of R. There are two selected interfaces at different odd
columns, on one ray or on both. Each surplus of two is kept in the bound for the rises, so 4V + 4 ≤ F. At s = 0 the marks at
the neighbours vanish and the balance is D = 2F + d.

**Scope.** Only s = 0 is treated. Nothing is assumed about V, D, d, contiguity of large columns or symmetry of the two rays, and
the history is not assumed periodic. The bound is a necessary condition. It is not shown that such a pair u < v exists or that
equality is attained, and D = 8V + 8 is not excluded in general.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The outward sides at s = 0 -/

/-- At s = 0 the outward weights of the two neighbours of the origin are zero. The specialisation is that used in
StrongerSeparation.lean. -/
private theorem zero_outward_weights (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    edgeWeight u v ⟨(-1,0),Side.west⟩ = 0 ∧ edgeWeight u v ⟨(1,0),Side.east⟩ = 0 := by
  have outW : edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) := by
    have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
    exact w
  have outE : edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
    have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
    exact e
  omega

/-- Copied from the private declaration of this name in OddCharges.lean. -/
private theorem unused_of_weight_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- At s = 0 no lap of [u, v], the end v included, uses an outward side of a neighbour of the origin. At v this is transferred
from u by the equality of the two tilings. -/
private theorem zero_outward_unused_closed (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) (t : Nat) (ht : u ≤ t) (htv : t ≤ v) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩ := by
  obtain ⟨zW, zE⟩ := zero_outward_weights u v hu hv huv h hs
  by_cases e : t = v
  · rw [e, onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]
    exact ⟨unused_of_weight_zero u v _ zW u (Nat.le_refl u) huv, unused_of_weight_zero u v _ zE u (Nat.le_refl u) huv⟩
  · exact ⟨unused_of_weight_zero u v _ zW t ht (by omega), unused_of_weight_zero u v _ zE t ht (by omega)⟩

/-! ## One lap crossing at a neighbour of the origin

The private declarations in this section are copies of those of the same names in OddCharges.lean. -/

private theorem val_step (t : Nat) (x : Cell) :
    (lapIter (t+1) Parity.blank x).val = ((lapIter t Parity.blank x).val + vis t 0 x) % 4 := by
  have e : lapIter (t+1) Parity.blank x = lapIter t Parity.blank x + increment (vis t 0 x) := symbol_step t 0 x
  rw [e]
  show ((lapIter t Parity.blank x).val + vis t 0 x % 4) % 4 = _
  omega

private theorem residue_eq (t : Nat) : neighbourResidue .left t =
    ((lapIter t Parity.blank (-1,0)).val + (lapIter t Parity.blank (1,0)).val +
      4 - (lapIter t Parity.blank (0,0)).val + 0) % 4 := rfl

private theorem symbol_blocks : ∀ a : Symbol,
    (rotorOf a = .left → a.val < 2) ∧ (rotorOf a = .right → 2 ≤ a.val) := by decide

private theorem even_symbols : ∀ a : Symbol, parity a = 0 →
    (rotorOf a = .left → a.val = 0) ∧ (rotorOf a = .right → a.val = 2) := by decide

/-- A double visit starts at the first symbol of a block. -/
private theorem double_symbol (t : Nat) (x : Cell) (h : visitCount (lapIter t Parity.blank) x = 2) :
    (rotorOf (lapIter t Parity.blank x) = .left → (lapIter t Parity.blank x).val = 0) ∧
    (rotorOf (lapIter t Parity.blank x) = .right → (lapIter t Parity.blank x).val = 2) :=
  even_symbols _ (stageH1 Parity.blank blank_blockAligned t x h)

private theorem not_both_neighbours (t : Nat) (h1 : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (h2 : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩) : False := by
  obtain ⟨a, -, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have a1 := (hiff (-1)).mp h1
  have a2 := (hiff 1).mp h2
  omega

/-- A used horizontal side of a row-zero cell with unused south side is paired with north, and the symbol of the cell has the
parity of the lap. -/
private theorem visit_through_north (t : Nat) (i : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hin : OnGamma (lapIter t Parity.blank) ⟨(i,0),m⟩)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩) :
    rotorOf (lapIter t Parity.blank (i,0)) = rN (oddColour (i,0)) m ∧
    (lapIter t Parity.blank (i,0)).val % 2 = t % 2 := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 0 := (ind_zero_iff t 0 _).mpr hS
  obtain ⟨hv, hr⟩ := side_rotor t 0 (i,0) iS m hm ((ind_one_iff t 0 _).mpr hin)
  have ns := ind_ns t 0 (i,0)
  have hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ := (ind_one_iff t 0 _).mp (by omega)
  have cN := countAt_mod_two_on_gamma t _ hN
  have cS : countAt t ⟨(i,0),Side.south⟩ % 2 = 0 := axis_bit_off t i hS
  have tot := blankVisitTotal_eq_north_add_south t (i,0)
  rw [← countAt_eq, ← countAt_eq] at tot
  have val := blank_symbol_val_eq_visitTotal_mod_four t (i,0)
  exact ⟨hr, by omega⟩

/-- A row-zero cell with used south side and one unused horizontal side is visited once, through south and the other
horizontal side m. -/
private theorem visit_through_south (t : Nat) (i : Int) (m : Side) (hm : m = Side.east ∨ m = Side.west)
    (hS : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.south⟩)
    (hO : ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),m.opposite⟩) :
    vis t 0 (i,0) = 1 ∧ rotorOf (lapIter t Parity.blank (i,0)) = rS (oddColour (i,0)) m := by
  have iS : ind t 0 ⟨(i,0),Side.south⟩ = 1 := (ind_one_iff t 0 _).mpr hS
  have iO : ind t 0 ⟨(i,0),m.opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr hO
  have ns := ind_ns t 0 (i,0)
  have ew : ind t 0 ⟨(i,0),m⟩ + ind t 0 ⟨(i,0),m.opposite⟩ = vis t 0 (i,0) := by
    have e := ind_ew t 0 (i,0)
    rcases hm with rfl | rfl
    · exact e
    · exact (Nat.add_comm _ _).trans e
  have l := ind_le_one t 0 ⟨(i,0),m⟩
  exact ⟨by omega, side_rotor_south t 0 (i,0) (by omega) m hm (by omega)⟩

private theorem origin_tiles : ∀ r : Rotor,
    (r = .left ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.west) ∨
    (r = .right ∧ (Tile.ofRotor (oddColour (0,0)) r).mate Side.south = Side.east) := by
  intro r
  cases r <;> decide

private theorem south_tiles : ∀ T : Tile,
    (T.mate Side.east = Side.south ∧ T.mate Side.south = Side.east) ∨
    (T.mate Side.west = Side.south ∧ T.mate Side.south = Side.west) := by
  intro T
  cases T <;> decide

/-- A lap crossing at -1 without the outward side there and with a north use in row zero visits the origin twice in the block
`right`. The other block would make it a reflected loop. -/
private theorem origin_double_west (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .right t := by
  have m := onGamma_mate (lapIter t Parity.blank) (-1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.west⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
    (onGamma_cross (lapIter t Parity.blank) ⟨(0,0),Side.west⟩).symm
  rcases south_tiles (tiling (lapIter t Parity.blank) (-1,0)) with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e2] at m
    have hW := x.mpr (m.mpr hs)
    rcases origin_tiles (rotorOf (lapIter t Parity.blank (0,0))) with ⟨-, r⟩ | ⟨r, r'⟩
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inl ⟨r, e1⟩) i)
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.east := r'
      rw [r2] at o
      have hE := o.mpr (onGamma_axis _)
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      refine ⟨r, ?_⟩
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
  · rw [e2] at m
    exact absurd (m.mpr hs) hw

/-- The mirror statement at 1: the origin is visited twice in the block `left`. -/
private theorem origin_double_east (t : Nat) (hs : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.south⟩)
    (hw : ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩)
    (i : Int) (hN : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) : blockDouble (0,0) .left t := by
  have m := onGamma_mate (lapIter t Parity.blank) (1,0) Side.south
  have o := onGamma_mate (lapIter t Parity.blank) (0,0) Side.south
  have x : OnGamma (lapIter t Parity.blank) ⟨(0,0),Side.east⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
    onGamma_cross (lapIter t Parity.blank) ⟨(1,0),Side.west⟩
  rcases south_tiles (tiling (lapIter t Parity.blank) (1,0)) with ⟨-, e2⟩ | ⟨e1, e2⟩
  · rw [e2] at m
    exact absurd (m.mpr hs) hw
  · rw [e2] at m
    have hE := x.mpr (m.mpr hs)
    rcases origin_tiles (rotorOf (lapIter t Parity.blank (0,0))) with ⟨r, r'⟩ | ⟨-, r⟩
    · have r2 : (tiling (lapIter t Parity.blank) (0,0)).mate Side.south = Side.west := r'
      rw [r2] at o
      have hW := o.mpr (onGamma_axis _)
      have k : _ = visitCount (lapIter t Parity.blank) (0,0) := ind_ew t 0 (0,0)
      refine ⟨r, ?_⟩
      rw [← k, (ind_one_iff t 0 ⟨(0,0),Side.east⟩).mpr hE, (ind_one_iff t 0 ⟨(0,0),Side.west⟩).mpr hW]
    · exact absurd hN (reflected_loop_no_north _ (lapIter_reflect t _ blank_reflInvariant) (Or.inr ⟨r, e1⟩) i)

/-- **The residue on an even crossing.** At s = 0 let t be an even lap of [u, v) with a north use in row zero. If it crosses at
-1 then (X, Y, O) = (0, 0, 2) and the residue is 2. If it crosses at 1 then (X, Y, O) = (2, 2, 0) and the residue is 0. -/
theorem zero_even_crossing_residue (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (he : t % 2 = 0)
    (i : Int) (hn : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) :
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1)) → neighbourResidue .left t = 2) ∧
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge 1) → neighbourResidue .left t = 0) := by
  have out := zero_outward_unused_closed u v hu hv huv h hs t ht (Nat.le_of_lt htv)
  have out' := zero_outward_unused_closed u v hu hv huv h hs (t+1) (by omega) htv
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨rO, dO⟩ := origin_double_west t hc out.1 i hn
    have vO := (double_symbol t _ dO).2 rO
    have inE : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.east⟩).mpr ((visitCount_two_iff _ _).mp dO Side.east)
    obtain ⟨rY, pY⟩ := visit_through_north t 1 Side.west (Or.inr rfl) inE (fun g => not_both_neighbours t hc g)
    have vY := (symbol_blocks _).1 (rY.trans (by decide))
    obtain ⟨one, rT⟩ := visit_through_south t (-1) Side.east (Or.inl rfl) hc out.1
    have sT := (symbol_blocks _).1 (rT.trans (by decide))
    have hc' := (mirror_pairing t he (-1)).mp hc
    have sN := (symbol_blocks _).1
      ((visit_through_south (t+1) (-1) Side.east (Or.inl rfl) hc' out'.1).2.trans (by decide))
    have step := val_step t (-1,0)
    rw [residue_eq]
    omega
  · obtain ⟨rO, dO⟩ := origin_double_east t hc out.2 i hn
    have vO := (double_symbol t _ dO).1 rO
    have inW : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.west⟩).mpr ((visitCount_two_iff _ _).mp dO Side.west)
    obtain ⟨rY, pY⟩ := visit_through_north t (-1) Side.east (Or.inl rfl) inW (fun g => not_both_neighbours t g hc)
    have vY := (symbol_blocks _).2 (rY.trans (by decide))
    have lY := (lapIter t Parity.blank (-1,0)).isLt
    obtain ⟨one, rT⟩ := visit_through_south t 1 Side.west (Or.inr rfl) hc out.2
    have sT := (symbol_blocks _).2 (rT.trans (by decide))
    have lT := (lapIter t Parity.blank (1,0)).isLt
    have hc' := (mirror_pairing t he 1).mp hc
    have sN := (symbol_blocks _).2
      ((visit_through_south (t+1) 1 Side.west (Or.inr rfl) hc' out'.2).2.trans (by decide))
    have step := val_step t (1,0)
    rw [residue_eq]
    omega

/-! ## The surplus at a selected interface -/

/-- At s = 0 the south weight at a selected interface is not twice the level of i. Otherwise crossings at i - z on laps of
both parities would give two values of the residue at u. -/
private theorem zero_selected_not_tight (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z) :
    edgeWeight u v (axisHalfEdge z) ≠ 2 * columnLevel u v i := by
  intro tight
  obtain ⟨-, hz, hfar, hsmall⟩ := zero_selected_geometry u v hs i z hi
  obtain ⟨zW, zE⟩ := zero_outward_weights u v hu hv huv h hs
  have hout : edgeWeight u v ⟨(i-z,0),linkSide i z⟩ = 0 := by
    rcases link_cases i z hz with ⟨e, m, -⟩ | ⟨e, m, -⟩
    · rw [m, show i - z = 1 by omega]
      exact zE
    · rw [m, show i - z = -1 by omega]
      exact zW
  have both := tight_interface_two_parities u v hu hv huv h i z hi hfar hsmall tight hout
  obtain ⟨t, a, b, c, hc, -, hd⟩ := both 0 (by decide)
  obtain ⟨t', a', b', c', hc', -, hd'⟩ := both 1 (by decide)
  have even := zero_even_crossing_residue u v hu hv huv h hs t a b c 0 ((visitCount_two_iff _ _).mp hd.2 Side.north)
  have odd := zero_odd_crossing_residue u v hu hv huv h hs t' a' b' c' 0 ((visitCount_two_iff _ _).mp hd'.2 Side.north)
  have k := zero_neighbour_residue u v hu hv huv h hs t a (Nat.le_of_lt b)
  have k' := zero_neighbour_residue u v hu hv huv h hs t' a' (Nat.le_of_lt b')
  rcases hz with e | e
  · rw [show i - z = 1 by omega] at hc hc'
    have r := even.2 hc
    have r' := odd.2 hc'
    omega
  · rw [show i - z = -1 by omega] at hc hc'
    have r := even.1 hc
    have r' := odd.1 hc'
    omega

/-- At s = 0 the other even neighbour of a selected interface has level zero. Adapted from the private theorem `tight_or_loose`
in TightInterface.lean. -/
private theorem zero_other_level (u v : Nat)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z) : columnLevel u v (2*z-i) = 0 := by
  obtain ⟨hl, hz, hfar, hsmall⟩ := zero_selected_geometry u v hs i z hi
  have he := hl.2.1
  have : ¬ 7 ≤ edgeWeight u v ⟨(2*z-i,0),Side.north⟩ := fun g => hsmall ⟨by omega, by omega, g⟩
  unfold columnLevel
  omega

/-- **The surplus.** At s = 0 the south weight at every selected interface (i, z) exceeds twice the level of i by at least
two. -/
theorem zero_selected_surplus (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z) :
    2 * columnLevel u v i + 2 ≤ edgeWeight u v (axisHalfEdge z) := by
  have strict := zero_selected_not_tight u v hu hv huv h hs i z hi
  have zero := zero_other_level u v hs i z hi
  obtain ⟨hl, hz, -, -⟩ := zero_selected_geometry u v hs i z hi
  have ei := hl.2.1
  have even : edgeWeight u v (axisHalfEdge z) % 2 = 0 := edgeWeight_even u v huv _ (delta_south u v hu hv h z)
  have a := adjacent_level_bound u v hu hv huv h (z-1) (by omega)
  rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at a
  rcases hz with e | e
  · rw [show 2*z-i = z-1 by omega] at zero
    rw [show i = z+1 by omega] at strict ⊢
    omega
  · rw [show 2*z-i = z+1 by omega] at zero
    rw [show i = z-1 by omega] at strict ⊢
    omega

/-! ## The surplus of two steps

The private declarations in this section are copies of those of the same names in TightInterface.lean, except for
`both_loose_surplus`, which is adapted from `not_both_loose` there. -/

/-- The odd column between the columns of index n and n + 1 on a ray. -/
private def stepColumn (west : Bool) (n : Nat) : Int :=
  if west then -(2 * (n : Int) + 3) else 2 * (n : Int) + 3

private theorem step_west (n : Nat) : stepColumn true n = -(2 * (n : Int) + 3) := rfl

private theorem step_east (n : Nat) : stepColumn false n = 2 * (n : Int) + 3 := rfl

/-- The south weight of z exceeds twice the difference of the two levels beside z by at least two. -/
private def Loose (u v : Nat) (z : Int) : Prop :=
  2 * columnLevel u v (z-1) + 2 ≤ 2 * columnLevel u v (z+1) + edgeWeight u v (axisHalfEdge z) ∧
  2 * columnLevel u v (z+1) + 2 ≤ 2 * columnLevel u v (z-1) + edgeWeight u v (axisHalfEdge z)

/-- The crossings counted in a prefix are active crossings on the ray. Copied from the private declaration of this name in
CumulativeRises.lean. -/
private theorem crossings_le_ray (u v : Nat) (west : Bool) (n : Nat) :
    riseCrossings u v west n ≤ lapTally u (CrossesRay (riseColumn west 0)) (v-u) := by
  cases west with
  | true =>
    have e0 : riseColumn true 0 = -2 := rfl
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, _, h2, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩
  | false =>
    have e0 : riseColumn false 0 = 2 := rfl
    exact window_tally_mono u v _ _ fun t _ _ ⟨c, _, h1, _, g⟩ => ⟨c, ⟨by omega, g⟩, by omega⟩

/-- From index n to n + 1 the crossing count grows by the south weight of the column between them. -/
private theorem step_data (u v : Nat) (hle : u ≤ v) (west : Bool) (n : Nat) :
    riseCrossings u v west (n+1) = riseCrossings u v west n + edgeWeight u v (axisHalfEdge (stepColumn west n)) ∧
    ((riseLevel u v west n = columnLevel u v (stepColumn west n + 1) ∧
        riseLevel u v west (n+1) = columnLevel u v (stepColumn west n - 1)) ∨
     (riseLevel u v west n = columnLevel u v (stepColumn west n - 1) ∧
        riseLevel u v west (n+1) = columnLevel u v (stepColumn west n + 1))) := by
  have z0 := step_west n
  have z1 := step_east n
  cases west with
  | true =>
    have c0 : riseColumn true n = -(2 * ((n : Int) + 1)) := rfl
    have c1 : riseColumn true (n+1) = -(2 * (((n+1 : Nat) : Int) + 1)) := rfl
    have e0 : riseColumn true n = stepColumn true n + 1 := by omega
    have e1 : riseColumn true (n+1) = stepColumn true n - 1 := by omega
    refine ⟨?_, Or.inl ⟨congrArg (columnLevel u v) e0, congrArg (columnLevel u v) e1⟩⟩
    show crossingsBetween u v (riseColumn true (n+1)) (-2) = crossingsBetween u v (riseColumn true n) (-2) + _
    rw [e0, e1]
    generalize stepColumn true n = z at *
    have s := crossings_between_add u v (z-1) (z+1) (-2) (by omega) (by omega) (by omega)
    have w := crossings_between_adjacent u v hle (z-1) (by omega)
    rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at w
    omega
  | false =>
    have c0 : riseColumn false n = 2 * ((n : Int) + 1) := rfl
    have c1 : riseColumn false (n+1) = 2 * (((n+1 : Nat) : Int) + 1) := rfl
    have e0 : riseColumn false n = stepColumn false n - 1 := by omega
    have e1 : riseColumn false (n+1) = stepColumn false n + 1 := by omega
    refine ⟨?_, Or.inr ⟨congrArg (columnLevel u v) e0, congrArg (columnLevel u v) e1⟩⟩
    show crossingsBetween u v 2 (riseColumn false (n+1)) = crossingsBetween u v 2 (riseColumn false n) + _
    rw [e0, e1]
    generalize stepColumn false n = z at *
    have s := crossings_between_add u v 2 (z-1) (z+1) (by omega) (by omega) (by omega)
    have w := crossings_between_adjacent u v hle (z-1) (by omega)
    rw [show z - 1 + 2 = z + 1 by omega, Int.sub_add_cancel] at w
    omega

section Window
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
include hu hv huv h

/-- The slack C n + 2 J n - 4 P n does not decrease in one step, and it grows by at least two in a loose step. -/
private theorem step_slack (west : Bool) (n : Nat) :
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+1) ≤
      riseCrossings u v west (n+1) + 2 * riseLevel u v west (n+1) + 4 * risePrefix u v west n ∧
    (Loose u v (stepColumn west n) →
      riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+1) + 2 ≤
        riseCrossings u v west (n+1) + 2 * riseLevel u v west (n+1) + 4 * risePrefix u v west n) := by
  obtain ⟨c, l⟩ := step_data u v (Nat.le_of_lt huv) west n
  have p : risePrefix u v west (n+1) =
    risePrefix u v west n + (riseLevel u v west (n+1) - riseLevel u v west n) := rfl
  have odd : stepColumn west n % 2 = 1 := by
    have z0 := step_west n
    have z1 := step_east n
    cases west <;> omega
  have a := adjacent_level_bound u v hu hv huv h (stepColumn west n - 1) (by omega)
  rw [show stepColumn west n - 1 + 2 = stepColumn west n + 1 by omega, Int.sub_add_cancel] at a
  unfold Loose
  constructor
  · omega
  · intro g
    omega

/-- The slack does not decrease between the indices n and n + k. Adapted from the private declaration of this name in
CumulativeRises.lean. -/
private theorem slack_mono (west : Bool) (n : Nat) : ∀ k : Nat,
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * risePrefix u v west (n+k) ≤
      riseCrossings u v west (n+k) + 2 * riseLevel u v west (n+k) + 4 * risePrefix u v west n
  | 0 => Nat.le_refl _
  | k+1 => by
    have ih := slack_mono west n k
    have s := (step_slack u v hu hv huv h west (n+k)).1
    rw [show n + (k+1) = n + k + 1 from rfl]
    omega

/-- After index n the ray bound retains the slack at n. -/
private theorem slack_tail (west : Bool) (n : Nat) :
    riseCrossings u v west n + 2 * riseLevel u v west n + 4 * rayRises u v west ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 4 * risePrefix u v west n := by
  obtain ⟨N, hN⟩ := ray_rises_stable u v hu hv huv h west
  have e := hN (n+N) (by omega)
  have c := crossings_le_ray u v west (n+N)
  have m := slack_mono u v hu hv huv h west n N
  omega

/-- One loose step leaves a surplus of two in the ray bound. -/
private theorem one_loose (west : Bool) (n : Nat) (hl : Loose u v (stepColumn west n)) :
    4 * rayRises u v west + 2 ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  have a := rise_prefix_bound u v hu hv huv h west n
  have b := (step_slack u v hu hv huv h west n).2 hl
  have c := slack_tail u v hu hv huv h west (n+1)
  omega

/-- Two different loose steps on one ray leave a surplus of four in the ray bound. -/
private theorem two_loose (west : Bool) (n m : Nat) (hnm : n < m) (hn : Loose u v (stepColumn west n))
    (hm : Loose u v (stepColumn west m)) :
    4 * rayRises u v west + 4 ≤
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  have a := rise_prefix_bound u v hu hv huv h west n
  have b := (step_slack u v hu hv huv h west n).2 hn
  have k := slack_mono u v hu hv huv h west (n+1) (m-(n+1))
  rw [show n + 1 + (m-(n+1)) = m by omega] at k
  have b' := (step_slack u v hu hv huv h west m).2 hm
  have c := slack_tail u v hu hv huv h west (m+1)
  omega

/-- Two different odd columns of distance at least three that are both loose leave a surplus of four in the sum of the two ray
bounds, whether they lie on one ray or on both. Adapted from the private theorem `not_both_loose` in TightInterface.lean. -/
private theorem both_loose_surplus
    (y z : Int) (hy : y % 2 = 1) (hz : z % 2 = 1) (fy : y ≤ -3 ∨ 3 ≤ y) (fz : z ≤ -3 ∨ 3 ≤ z) (hne : y ≠ z)
    (ly : Loose u v y) (lz : Loose u v z) :
    4 * (rayRises u v true + rayRises u v false) + 4 ≤
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
        2 * (columnLevel u v (-2) + columnLevel u v 2) := by
  have bW : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have bE : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  have oW : ∀ n, Loose u v (stepColumn true n) →
      4 * rayRises u v true + 2 ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    fun n l => one_loose u v hu hv huv h true n l
  have oE : ∀ n, Loose u v (stepColumn false n) →
      4 * rayRises u v false + 2 ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    fun n l => one_loose u v hu hv huv h false n l
  have tW : ∀ n m, n < m → Loose u v (stepColumn true n) → Loose u v (stepColumn true m) →
      4 * rayRises u v true + 4 ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    fun n m g l l' => two_loose u v hu hv huv h true n m g l l'
  have tE : ∀ n m, n < m → Loose u v (stepColumn false n) → Loose u v (stepColumn false m) →
      4 * rayRises u v false + 4 ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    fun n m g l l' => two_loose u v hu hv huv h false n m g l l'
  have index : ∀ x : Int, x % 2 = 1 → (x ≤ -3 ∨ 3 ≤ x) →
      (x < 0 ∧ ∃ n, x = stepColumn true n) ∨ (0 < x ∧ ∃ n, x = stepColumn false n) := by
    intro x hx fx
    rcases fx with g | g
    · refine Or.inl ⟨by omega, ((-x-3)/2).toNat, ?_⟩
      rw [step_west]
      omega
    · refine Or.inr ⟨by omega, ((x-3)/2).toNat, ?_⟩
      rw [step_east]
      omega
  rcases index y hy fy with ⟨-, n, rfl⟩ | ⟨-, n, rfl⟩ <;> rcases index z hz fz with ⟨-, m, rfl⟩ | ⟨-, m, rfl⟩
  · rcases Nat.lt_trichotomy n m with g | g | g
    · have := tW n m g ly lz
      omega
    · exact absurd (congrArg _ g) hne
    · have := tW m n g lz ly
      omega
  · have := oW n ly
    have := oE m lz
    omega
  · have := oE n ly
    have := oW m lz
    omega
  · rcases Nat.lt_trichotomy n m with g | g | g
    · have := tE n m g ly lz
      omega
    · exact absurd (congrArg _ g) hne
    · have := tE m n g lz ly
      omega

end Window

/-- At s = 0 the odd column of a selected interface is loose. -/
private theorem zero_selected_loose (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z) : Loose u v z := by
  have surplus := zero_selected_surplus u v hu hv huv h hs i z hi
  have zero := zero_other_level u v hs i z hi
  unfold Loose
  rcases (zero_selected_geometry u v hs i z hi).2.1 with e | e
  · rw [show 2*z-i = z-1 by omega] at zero
    rw [show i = z+1 by omega] at surplus
    omega
  · rw [show 2*z-i = z+1 by omega] at zero
    rw [show i = z-1 by omega] at surplus
    omega

/-- **The gap.** At s = 0 four times the sum of the level rises on the two rays is less than the number of active crossings by
at least four. Each of two selected interfaces at different columns contributes two. -/
theorem zero_rise_gap_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    4 * (rayRises u v true + rayRises u v false) + 4 ≤
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) := by
  obtain ⟨i, k, hi, hk, hne⟩ := zero_selected_interfaces u v hu hv huv h hs
  have gi := zero_selected_geometry u v hs i (i+1) hi
  have gk := zero_selected_geometry u v hs k (k-1) hk
  have ei := gi.1.2.1
  have ek := gk.1.2.1
  have surplus := both_loose_surplus u v hu hv huv h (i+1) (k-1) (by omega) (by omega) gi.2.2.1 gk.2.2.1 hne
    (zero_selected_loose u v hu hv huv h hs i (i+1) hi) (zero_selected_loose u v hu hv huv h hs k (k-1) hk)
  omega

/-! ## The separation -/

/-- **The bound with all origin doubles.** At s = 0 the separation v - u is at least 8V + 8 + d, where V is the sum of the level
rises on the two rays and d is the number of double visits to the origin from either block. -/
theorem zero_double_rise_bound (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    8 * (rayRises u v true + rayRises u v false) + 8 +
      (lapTally u (blockDouble (0,0) .left) (v-u) + lapTally u (blockDouble (0,0) .right) (v-u)) ≤ v - u := by
  obtain ⟨zW, zE⟩ := zero_outward_weights u v hu hv huv h hs
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  have balance : 2 * (lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)) +
      (lapTally u (blockDouble (0,0) .left) (v-u) + lapTally u (blockDouble (0,0) .right) (v-u)) +
      12 * (columnLevel u v (-2) + columnLevel u v 2) =
      (v-u) + 4 * (lapTally u (blockDouble (-1,0) .left) (v-u) + lapTally u (blockDouble (1,0) .right) (v-u)) :=
    ray_crossings_balance u v hu hv huv h (-2) 2 (by decide) (by decide)
  have gap := zero_rise_gap_four u v hu hv huv h hs
  omega

end TurmiteLean.Highways.PlateauBoundary
