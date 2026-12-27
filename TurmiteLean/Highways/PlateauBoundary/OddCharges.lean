import TurmiteLean.Highways.PlateauBoundary.OddUses

/-!
# The conserved residue at s = 0 and the incompatible charges on odd laps

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, laps are absolute, and s = J(-2) + J(2)
is zero, where J is `columnLevel u v`. Z(t) is `neighbourResidue .left t`, that is X + Y - O modulo 4 for the symbols X, Y, O
of (-1, 0), (1, 0), (0, 0) before the lap t. V is the sum of `rayRises` over the two rays, and F is the sum of the tallies of
`CrossesRay (-2)` and `CrossesRay 2` over [u, v). A link lap here means `linkAlone i z t`, using the side of (z, 0)
towards (i, 0) without using the south side of (z, 0).

**Results.**
* `zero_neighbour_residue`: Z is constant on [u, v], both ends included.
* `zero_odd_crossing_residue`: on an odd lap with a north use in row zero, Z is 0 if the lap crosses at -1 and 2 if at 1.
* `SelectedInterface`, `zero_selected_geometry`, `zero_selected_interfaces`: the near ends, and the outer ends when all large
  columns are on one ray. There is always one interface with z = i + 1 and one with z = k - 1, at different columns z.
* `zero_selected_odd_charge`: an odd link lap at a selected interface crosses at i - z and uses north at (i, 0).
  This fixes Z(u).
* `zero_odd_charges_incompatible`: two selected interfaces of opposite directions do not both have odd link laps.
* `zero_rise_gap`: 4V + 2 ≤ F.

**Route.** At s = 0 no lap in [u, v) uses an outward side of (-1, 0) or (1, 0), so Z is constant on [u, v]. On an odd lap
in [u, v) with a north use in row zero, the symbols (X, Y, O) are (1, 1, 2) for a crossing at -1 and (3, 3, 0) for a
crossing at 1. The mirror pair gives the symbol of the crossing neighbour. For t = u we use the pair v - 1, v and
transfer the crossing and this symbol from v to u by endpoint agreement. If 4V = F, both selected interfaces have
odd link laps, which contradicts the constancy of Z. Both tallies in F are even.

**Scope.** Only s = 0 is treated. Tightness is not assumed in any statement, v - u is arbitrary, and the large columns need
not be contiguous or of level one. The history is not assumed periodic. It is not shown that such a pair u < v exists.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-- The interfaces that are charged: z is next to a near end i on the side of the origin, or all large columns lie on the ray
of i and z is next to the outer end i on the far side. -/
def SelectedInterface (u v : Nat) (i z : Int) : Prop :=
  NearLargeColumn u v i z ∨
    (OuterLargeColumn u v i z ∧ ∀ k : Int, LargeColumn u v k → rayBlock k = rayBlock i)

/-! ## The outward sides at s = 0 -/

private theorem large_level_pos (u v : Nat) (i : Int) (hl : LargeColumn u v i) : 1 ≤ columnLevel u v i := by
  have := hl.2.2
  unfold columnLevel
  omega

/-- At s = 0 every large column has distance at least four from the origin. -/
private theorem zero_large_far (u v : Nat) (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i : Int) (hl : LargeColumn u v i) : i ≤ -4 ∨ 4 ≤ i := by
  have pos := large_level_pos u v i hl
  have he := hl.2.1
  have h0 := hl.1
  have hW : i ≠ -2 := fun e => by rw [e] at pos; omega
  have hE : i ≠ 2 := fun e => by rw [e] at pos; omega
  omega

private theorem unused_of_weight_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- At s = 0 no lap of [u, v) uses an outward side of a neighbour of the origin. -/
private theorem zero_outward_unused (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) (t : Nat) (ht : u ≤ t) (htv : t < v) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.west⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.east⟩ := by
  have zero := neighbour_outward_zero u v hu hv huv h
  refine ⟨unused_of_weight_zero u v _ (zero.1 fun l => ?_) t ht htv,
    unused_of_weight_zero u v _ (zero.2 fun l => ?_) t ht htv⟩
  · have := zero_large_far u v hs _ l; omega
  · have := zero_large_far u v hs _ l; omega

/-! ## The residue -/

private theorem val_step (t : Nat) (x : Cell) :
    (lapIter (t+1) Parity.blank x).val = ((lapIter t Parity.blank x).val + vis t 0 x) % 4 := by
  have e : lapIter (t+1) Parity.blank x = lapIter t Parity.blank x + increment (vis t 0 x) := symbol_step t 0 x
  rw [e]
  show ((lapIter t Parity.blank x).val + vis t 0 x % 4) % 4 = _
  omega

private theorem residue_eq (t : Nat) : neighbourResidue .left t =
    ((lapIter t Parity.blank (-1,0)).val + (lapIter t Parity.blank (1,0)).val +
      4 - (lapIter t Parity.blank (0,0)).val + 0) % 4 := rfl

/-- One lap adds the number of outward sides that it uses to the residue. -/
private theorem residue_next (t : Nat) : neighbourResidue .left (t+1) =
    (neighbourResidue .left t + (ind t 0 ⟨(-1,0),Side.west⟩ + ind t 0 ⟨(1,0),Side.east⟩)) % 4 := by
  have cW : ind t 0 ⟨(-1,0),Side.east⟩ = ind t 0 ⟨(0,0),Side.west⟩ := ind_cross t 0 ⟨(0,0),Side.west⟩
  have cE : ind t 0 ⟨(1,0),Side.west⟩ = ind t 0 ⟨(0,0),Side.east⟩ := ind_cross t 0 ⟨(0,0),Side.east⟩
  have e0 := ind_ew t 0 (0,0)
  have eW := ind_ew t 0 (-1,0)
  have eE := ind_ew t 0 (1,0)
  have l0 := (lapIter t Parity.blank (0,0)).isLt
  rw [residue_eq, residue_eq, val_step, val_step, val_step]
  omega

/-- **The conserved residue.** At s = 0 the residue X + Y - O modulo four is the same before every lap of [u, v) and at v. -/
theorem zero_neighbour_residue (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (t : Nat) (ht : u ≤ t) (htv : t ≤ v) :
    neighbourResidue .left t = neighbourResidue .left u := by
  have key : ∀ n, u + n ≤ v → neighbourResidue .left (u+n) = neighbourResidue .left u := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have k := ih (by omega)
      obtain ⟨oW, oE⟩ := zero_outward_unused u v hu hv huv h hs (u+n) (by omega) (by omega)
      have iW := (ind_zero_iff (u+n) 0 ⟨(-1,0),Side.west⟩).mpr oW
      have iE := (ind_zero_iff (u+n) 0 ⟨(1,0),Side.east⟩).mpr oE
      have l : neighbourResidue .left (u+n) < 4 := Nat.mod_lt _ (by decide)
      rw [← Nat.add_assoc, residue_next, iW, iE]
      omega
  have k := key (t-u) (by omega)
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-! ## One lap crossing at a neighbour of the origin -/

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

/-- For an odd lap t of [u, v) crossing at a neighbour a of the origin there is a lap r of [u, v), namely t - 1 or, for t = u,
the lap v - 1, that also crosses at a and after which (a, 0) has its symbol before t. -/
private theorem preceding_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (ho : t % 2 = 1) (a : Int) (ha : a = 1 ∨ a = -1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    ∃ r : Nat, u ≤ r ∧ r < v ∧ OnGamma (lapIter r Parity.blank) (axisHalfEdge a) ∧
      (lapIter t Parity.blank (a,0)).val = ((lapIter r Parity.blank (a,0)).val + vis r 0 (a,0)) % 4 := by
  by_cases e : t = u
  · subst e
    obtain ⟨r, rfl⟩ : ∃ r, v = r + 1 := ⟨v-1, by omega⟩
    have hx : ¬ returnMask t (r+1) (a,0) := fun hm => by
      have := mask_ne t (r+1) hu hv h a hm
      omega
    have same : lapIter (r+1) Parity.blank (a,0) = lapIter t Parity.blank (a,0) := by
      rw [congrFun (field_eq_toggle t (r+1) hu hv h) (a,0), toggleOn_of_not _ hx]
    refine ⟨r, by omega, by omega, (mirror_pairing r (by omega) a).mpr ?_, ?_⟩
    · rw [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]
      exact hc
    · rw [← same]
      exact val_step r (a,0)
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t-1, by omega⟩
    exact ⟨r, by omega, by omega, (mirror_pairing r (by omega) a).mpr hc, val_step r (a,0)⟩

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

/-- **The residue on an odd crossing.** At s = 0 let t be an odd lap of [u, v) with a north use in row zero. If it crosses at
-1 then (X, Y, O) = (1, 1, 2) and the residue is 0. If it crosses at 1 then (X, Y, O) = (3, 3, 0) and the residue is 2. -/
theorem zero_odd_crossing_residue (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (ho : t % 2 = 1)
    (i : Int) (hn : OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩) :
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge (-1)) → neighbourResidue .left t = 0) ∧
    (OnGamma (lapIter t Parity.blank) (axisHalfEdge 1) → neighbourResidue .left t = 2) := by
  have out := zero_outward_unused u v hu hv huv h hs
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨rO, dO⟩ := origin_double_west t hc (out t ht htv).1 i hn
    have vO := (double_symbol t _ dO).2 rO
    have inE : OnGamma (lapIter t Parity.blank) ⟨(1,0),Side.west⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.east⟩).mpr ((visitCount_two_iff _ _).mp dO Side.east)
    obtain ⟨rY, pY⟩ := visit_through_north t 1 Side.west (Or.inr rfl) inE (fun g => not_both_neighbours t hc g)
    have vY := (symbol_blocks _).1 (rY.trans (by decide))
    obtain ⟨r, hr, hrv, hcr, step⟩ := preceding_crossing u v hu hv huv h t ht htv ho (-1) (Or.inr rfl) hc
    have sT := (symbol_blocks _).1
      ((visit_through_south t (-1) Side.east (Or.inl rfl) hc (out t ht htv).1).2.trans (by decide))
    obtain ⟨one, rR⟩ := visit_through_south r (-1) Side.east (Or.inl rfl) hcr (out r hr hrv).1
    have sR := (symbol_blocks _).1 (rR.trans (by decide))
    rw [residue_eq]
    omega
  · obtain ⟨rO, dO⟩ := origin_double_east t hc (out t ht htv).2 i hn
    have vO := (double_symbol t _ dO).1 rO
    have inW : OnGamma (lapIter t Parity.blank) ⟨(-1,0),Side.east⟩ :=
      (onGamma_cross _ ⟨(0,0),Side.west⟩).mpr ((visitCount_two_iff _ _).mp dO Side.west)
    obtain ⟨rY, pY⟩ := visit_through_north t (-1) Side.east (Or.inl rfl) inW (fun g => not_both_neighbours t g hc)
    have vY := (symbol_blocks _).2 (rY.trans (by decide))
    have lY := (lapIter t Parity.blank (-1,0)).isLt
    obtain ⟨r, hr, hrv, hcr, step⟩ := preceding_crossing u v hu hv huv h t ht htv ho 1 (Or.inl rfl) hc
    have sT := (symbol_blocks _).2
      ((visit_through_south t 1 Side.west (Or.inr rfl) hc (out t ht htv).2).2.trans (by decide))
    obtain ⟨one, rR⟩ := visit_through_south r 1 Side.west (Or.inr rfl) hcr (out r hr hrv).2
    have sR := (symbol_blocks _).2 (rR.trans (by decide))
    have lR := (lapIter r Parity.blank (1,0)).isLt
    rw [residue_eq]
    omega

/-! ## The selected interfaces -/

/-- **Geometry.** At s = 0 a selected interface consists of a large column i and an adjacent column z of distance at least
three from the origin. The other even neighbour 2z - i of z is not large. No return data are assumed. -/
theorem zero_selected_geometry (u v : Nat)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) ∧ (z ≤ -3 ∨ 3 ≤ z) ∧ ¬ LargeColumn u v (2*z-i) := by
  rcases hi with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · have far := zero_large_far u v hs i hl
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l (by omega); omega⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l (by omega); omega⟩
  · have far := zero_large_far u v hs i hl
    rcases hside with ⟨g, e, hm⟩ | ⟨g, e, hm⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l; omega⟩
    · exact ⟨hl, by omega, by omega, fun l => by have := hm _ l; omega⟩

/-- **Existence.** At s = 0 there are selected interfaces of both directions, at different odd columns. The large columns i
and k may coincide. -/
theorem zero_selected_interfaces (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    ∃ i k : Int, SelectedInterface u v i (i+1) ∧ SelectedInterface u v k (k-1) ∧ i+1 ≠ k-1 := by
  obtain ⟨w, hw⟩ := large_column_exists u v hu hv huv h
  have west : ∃ i : Int, SelectedInterface u v i (i+1) := by
    by_cases hex : ∃ k : Int, LargeColumn u v k ∧ k < 0
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).1 hk0
      have e : z = i + 1 := by
        rcases hn.2 with ⟨-, e, -⟩ | ⟨g, -⟩
        · exact e
        · omega
      rw [e] at hn
      exact ⟨i, Or.inl hn⟩
    · have pos : ∀ k : Int, LargeColumn u v k → 0 < k := fun k hk => by
        have := hk.1
        have : ¬ k < 0 := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).2 (pos w hw)
      have e : z = i + 1 := by
        rcases ho.2 with ⟨g, -⟩ | ⟨-, e, -⟩
        · omega
        · exact e
      rw [e] at ho
      exact ⟨i, Or.inr ⟨ho, fun k hk => by rw [rayBlock_pos (pos k hk), rayBlock_pos hi]⟩⟩
  have east : ∃ k : Int, SelectedInterface u v k (k-1) := by
    by_cases hex : ∃ k : Int, LargeColumn u v k ∧ 0 < k
    · obtain ⟨k, hk, hk0⟩ := hex
      obtain ⟨i, z, hn, hi⟩ := (near_end_exists u v huv k hk).2 hk0
      have e : z = i - 1 := by
        rcases hn.2 with ⟨g, -⟩ | ⟨-, e, -⟩
        · omega
        · exact e
      rw [e] at hn
      exact ⟨i, Or.inl hn⟩
    · have neg : ∀ k : Int, LargeColumn u v k → k < 0 := fun k hk => by
        have := hk.1
        have : ¬ 0 < k := fun g => hex ⟨k, hk, g⟩
        omega
      obtain ⟨i, z, ho, hi⟩ := (outer_end_exists u v huv w hw).1 (neg w hw)
      have e : z = i - 1 := by
        rcases ho.2 with ⟨-, e, -⟩ | ⟨g, -⟩
        · exact e
        · omega
      rw [e] at ho
      exact ⟨i, Or.inr ⟨ho, fun k hk => by rw [rayBlock_neg (neg k hk), rayBlock_neg hi]⟩⟩
  obtain ⟨i, hi⟩ := west
  obtain ⟨k, hk⟩ := east
  refine ⟨i, k, hi, hk, fun e => ?_⟩
  have small := (zero_selected_geometry u v hs i (i+1) hi).2.2.2
  rw [show 2*(i+1)-i = k by omega] at small
  exact small (zero_selected_geometry u v hs k (k-1) hk).1

/-! ## The charges -/

/-- At s = 0 a link lap at a selected interface visits i and crosses at i - z. -/
private theorem selected_crossing (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) (i z : Int) (hi : SelectedInterface u v i z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (hl : linkAlone i z t) :
    OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧ OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) := by
  obtain ⟨a, ha, hiff⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a) := (hiff a).mpr (Or.inr rfl)
  rcases hi with hn | ⟨hout, hone⟩
  · obtain ⟨hN, hside⟩ := (near_link_iff u v hu hv huv h i z hn (zero_large_far u v hs i hn.1) t ht htv a ha hc).mp hl
    have e : i - z = a := by rcases hn.2 with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
    rw [e]
    exact ⟨hN, hc⟩
  · obtain ⟨hN, hside⟩ := (outer_link_iff u v hu hv huv h i z hout t ht htv a ha hc).mp hl
    have adj := fun g => active_crossing_adjacent_large u v hu hv huv h t ht htv a ⟨g, hc⟩
    have e : i - z = a := by
      rcases hside with ⟨hi0, ha0⟩ | ⟨hi0, ha0⟩
      · have neg : ∀ k : Int, 0 < k → ¬ LargeColumn u v k := fun k hk l => by
          have e := hone k l
          rw [rayBlock_pos hk, rayBlock_neg hi0] at e
          cases e
        have a1 : a = 1 := by
          apply Classical.byContradiction
          intro hne
          rcases adj (by omega) with l | l
          · exact neg _ (by omega) l
          · exact neg _ (by omega) l
        rcases hout.2 with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
      · have pos : ∀ k : Int, k < 0 → ¬ LargeColumn u v k := fun k hk l => by
          have e := hone k l
          rw [rayBlock_neg hk, rayBlock_pos hi0] at e
          cases e
        have a1 : a = -1 := by
          apply Classical.byContradiction
          intro hne
          rcases adj (by omega) with l | l
          · exact pos _ (by omega) l
          · exact pos _ (by omega) l
        rcases hout.2 with ⟨g, e, -⟩ | ⟨g, e, -⟩ <;> omega
    rw [e]
    exact ⟨hN, hc⟩

/-- **The odd charge.** At s = 0 an odd link lap at a selected interface crosses at i - z, which is -1 or 1, and visits i. The
residue at u is therefore 0 if z = i + 1 and 2 if z = i - 1. -/
theorem zero_selected_odd_charge (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i z : Int) (hi : SelectedInterface u v i z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (ho : t % 2 = 1) (hl : linkAlone i z t) :
    OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) ∧
    OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ ∧
    ((z = i+1 ∧ neighbourResidue .left u = 0) ∨ (z = i-1 ∧ neighbourResidue .left u = 2)) := by
  obtain ⟨hN, hc⟩ := selected_crossing u v hu hv huv h hs i z hi t ht htv hl
  have res := zero_odd_crossing_residue u v hu hv huv h hs t ht htv ho i hN
  have const := zero_neighbour_residue u v hu hv huv h hs t ht (Nat.le_of_lt htv)
  refine ⟨hc, hN, ?_⟩
  rcases (zero_selected_geometry u v hs i z hi).2.1 with e | e
  · rw [show i - z = 1 by omega] at hc
    exact Or.inr ⟨e, const.symm.trans (res.2 hc)⟩
  · rw [show i - z = -1 by omega] at hc
    exact Or.inl ⟨e, const.symm.trans (res.1 hc)⟩

/-- A positive tally has a lap. -/
private theorem exists_of_tally_pos (u : Nat) (P : Nat → Prop) : ∀ n, 0 < lapTally u P n → ∃ t, u ≤ t ∧ t < u + n ∧ P t
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n+1, h => by
    by_cases hP : P (u+n)
    · exact ⟨u+n, by omega, by omega, hP⟩
    · have e : lapTally u P (n+1) = lapTally u P n := congrArg (lapTally u P n + ·) (ite_eq_right hP)
      rw [e] at h
      obtain ⟨t, a, b, c⟩ := exists_of_tally_pos u P n h
      exact ⟨t, a, by omega, c⟩

/-- **Incompatible charges.** At s = 0 a selected interface with z = i + 1 and one with z = k - 1 do not both have odd link
laps. The two laps would require different values of the residue at u. -/
theorem zero_odd_charges_incompatible (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0)
    (i k : Int) (hw : SelectedInterface u v i (i+1)) (he : SelectedInterface u v k (k-1)) :
    oddLinks u v i (i+1) = 0 ∨ oddLinks u v k (k-1) = 0 := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨t, a, b, c, d⟩ := exists_of_tally_pos u (fun t => t % 2 = 1 ∧ linkAlone i (i+1) t) (v-u)
    (Nat.pos_of_ne_zero fun g => hno (Or.inl g))
  obtain ⟨t', a', b', c', d'⟩ := exists_of_tally_pos u (fun t => t % 2 = 1 ∧ linkAlone k (k-1) t) (v-u)
    (Nat.pos_of_ne_zero fun g => hno (Or.inr g))
  have r := (zero_selected_odd_charge u v hu hv huv h hs i (i+1) hw t a (by omega) c d).2.2
  have r' := (zero_selected_odd_charge u v hu hv huv h hs k (k-1) he t' a' (by omega) c' d').2.2
  omega

/-! ## The gap in the rise bound -/

private theorem ray_congr (i : Int) {t t' : Nat}
    (h : ∀ a : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge a) ↔ OnGamma (lapIter t' Parity.blank) (axisHalfEdge a)) :
    CrossesRay i t ↔ CrossesRay i t' :=
  ⟨fun ⟨a, ⟨hb, hg⟩, hc⟩ => ⟨a, ⟨hb, (h a).mp hg⟩, hc⟩, fun ⟨a, ⟨hb, hg⟩, hc⟩ => ⟨a, ⟨hb, (h a).mpr hg⟩, hc⟩⟩

/-- The number of active crossings on one ray is even. -/
private theorem ray_tally_even (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (i : Int) : lapTally u (CrossesRay i) (v-u) % 2 = 0 := by
  refine paired_tally_even u v hu hv (Nat.le_of_lt huv) (CrossesRay i)
    (fun t _ _ he => ray_congr i (mirror_pairing t he)) (ray_congr i fun a => ?_)
  rw [onGamma_eq_of_tiling (tiling_eq_of_rotor h.2.1)]

/-- **The gap.** At s = 0 four times the sum of the level rises on the two rays is less than the number of active crossings by
at least two. In particular equality in `two_ray_rises_bound` does not occur. -/
theorem zero_rise_gap (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 0) :
    4 * (rayRises u v true + rayRises u v false) + 2 ≤
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) := by
  have bound := two_ray_rises_bound u v hu hv huv h
  have eW := ray_tally_even u v hu hv huv h (-2)
  have eE := ray_tally_even u v hu hv huv h 2
  have strict : 4 * (rayRises u v true + rayRises u v false) ≠
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) := fun tight => by
    have odd : ∀ i z : Int, SelectedInterface u v i z → oddLinks u v i z ≠ 0 := fun i z hi => by
      obtain ⟨hl, hz, hfar, hsmall⟩ := zero_selected_geometry u v hs i z hi
      have c := (tight_interface_parity u v hu hv huv h (by omega) i z hl hz hfar hsmall).1
      have pos := large_level_pos u v i hl
      omega
    obtain ⟨i, k, hw, he, -⟩ := zero_selected_interfaces u v hu hv huv h hs
    exact (zero_odd_charges_incompatible u v hu hv huv h hs i k hw he).elim (odd _ _ hw) (odd _ _ he)
  omega

end TurmiteLean.Highways.PlateauBoundary
