import TurmiteLean.Highways.PlateauBoundary.LinkInterval
import TurmiteLean.Highways.PlateauBoundary.TwoSouthSquare

/-!
# The weights 4 and 0 at a selected interface

**Setting.** u < v are odd returns of the blank LLRR history with equal return data. Laps are absolute and lie in [u, v). For a
selected interface (I, z) put P = (I, 0), Z = (z, 0), U = (I, 1) and H = (z, 1), and let m = `linkSide I z` be the side of Z towards
P. A is the weight of the side m of Z and B the weight of the opposite side. The integers I and z are signed columns. In the
results at equality the direction I - z, and not the sign of I, is that of Y = `pairCell (otherBlock b)`. The column I may be the
near end on its ray, or the outer end when all large columns lie on one ray.

**Results.**
* `selected_four_zero_excluded`: let |z| ≥ 3, and let the laps that use m without the south side of Z be exactly one even lap e
  and one odd lap q. If every other lap crossing row zero at I - z is a reflected loop, then (A, B) is not (4, 0).
* `eight_equality_y_four_needs_away`: let v - u = 8V + 8 and s = 1, in the notation of OneLevelYInterface.lean, and let the laps be
  as in `OneLevelDoubles`. At every selected interface in the direction of Y, A = 4 forces B = 1.
* `eight_equality_y_two_profiles`: under these hypotheses (A, B) is (3, 0) or (4, 1).
* `eight_equality_one_y_two_profiles`: if v - u = 8V + 8 and s = 1, there are a block, laps and a selected interface in the
  direction of Y to which this applies, with the bounds `OneLevelYBounds`.

**Route.** Let a < c be the laps e and q in their actual order. If B = 0, Z has no double visit, so H uses south exactly at a and c.
At both laps Z and P pair north with the link and U uses south. On the other laps the corner tests, or the reflected loop,
control the free sides of H and U. By `two_south_square_interior` U has south weight 2 or 4 strictly between a and c. This is
the north weight of P there, which is 0 or 6 by `four_link_interior` if A = 4.

At equality the outward weight of Y is zero. So a crossing at Y is a reflected loop or doubles the origin, and the only origin
doubles that cross at Y are e and q.

**Scope.** The order of e and q is not prescribed, and no proof uses an eight-lap schedule. The first result does not restrict
v - u. The results are necessary conditions. Neither (3, 0) nor (4, 1) is excluded or shown to occur. It is not shown that a pair
u < v with v - u = 8V + 8 and s = 1 exists, nor that none does. s = 1 is a hypothesis, and no stronger bound for v - u is derived.
No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Weights and the free sides

The declarations of this section are copies of the private declarations of these names in TwoParity.lean. Their column i is the I of
the header. -/

/-- A half-edge of weight zero is not used on any lap of [u, v). -/
private theorem unused_of_zero (u v : Nat) (p : LatticeHalfEdge) (h0 : edgeWeight u v p = 0)
    (t : Nat) (ht : u ≤ t) (htv : t < v) : ¬ OnGamma (lapIter t Parity.blank) p := by
  rw [edgeWeight_eq u v (by omega)] at h0
  have k := (ind_zero_iff u (t-u) p).mp (indSum_zero_terms u p (v-u) h0 (t-u) (by omega))
  rw [Nat.add_sub_cancel' ht] at k
  exact k

/-- Half-edges used on the same laps have the same weight. -/
private theorem weight_congr (u v : Nat) (hle : u ≤ v) (p q : LatticeHalfEdge)
    (h : ∀ t, OnGamma (lapIter t Parity.blank) p ↔ OnGamma (lapIter t Parity.blank) q) :
    edgeWeight u v p = edgeWeight u v q := by
  rw [edgeWeight_eq u v hle, edgeWeight_eq u v hle]
  have e : ∀ n, indSum u p n = indSum u q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show indSum u p n + ind u n p = indSum u q n + ind u n q
      have a := (ind_one_iff u n p).trans ((h (u+n)).trans (ind_one_iff u n q).symm)
      have b := ind_le_one u n p
      have c := ind_le_one u n q
      omega
  exact e _

private theorem upper_south (t : Nat) (x : Int) :
    OnGamma (lapIter t Parity.blank) ⟨(x,1),Side.south⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨(x,0),Side.north⟩ :=
  (onGamma_cross (lapIter t Parity.blank) ⟨(x,1),Side.south⟩).symm

/-- A nonzero even column i without a north use has no horizontal use. A south use at z comes with a horizontal use. -/
private theorem lower_facts (t : Nat) (i z : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.north⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.east⟩ ∧ ¬ OnGamma (lapIter t Parity.blank) ⟨(i,0),Side.west⟩) ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.south⟩ →
      OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) := by
  have s := even_south_zero t 0 i hi hne
  have a := ind_ns t 0 (i,0)
  have b := ind_ew t 0 (i,0)
  have c := ind_ns t 0 (z,0)
  have d := ind_ew t 0 (z,0)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have k := (ind_zero_iff t 0 ⟨(i,0),Side.north⟩).mpr g
    exact ⟨(ind_zero_iff t 0 ⟨(i,0),Side.east⟩).mp (by omega), (ind_zero_iff t 0 ⟨(i,0),Side.west⟩).mp (by omega)⟩
  · have k := (ind_one_iff t 0 ⟨(z,0),Side.south⟩).mpr g
    have l := ind_le_one t 0 ⟨(z,0),Side.east⟩
    by_cases e : ind t 0 ⟨(z,0),Side.east⟩ = 1
    · exact Or.inl ((ind_one_iff t 0 ⟨(z,0),Side.east⟩).mp e)
    · have l' := ind_le_one t 0 ⟨(z,0),Side.west⟩
      exact Or.inr ((ind_one_iff t 0 ⟨(z,0),Side.west⟩).mp (by omega))

/-- The free sides for i = z + 1 on a lap whose crossing passes the corner test at z - 1, and at i unless it is z. -/
private theorem free_east (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z - 1 ≠ 0) (h2 : z + 1 ≠ 0) (e1 : EastOK a (z-1)) (e2 : EastOK a (z+1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.west⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.west⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.east⟩ → OnGamma (lapIter t Parity.blank) ⟨(z+1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h1).2 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.west⟩).mpr g)
  · have f := lower_facts t (z+1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z+1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h2).2 e nE g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact nW ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mpr k)
      · exact hb k

/-- The free sides for i = z - 1. -/
private theorem free_west (t : Nat) (a z : Int) (ha : a % 2 = 1)
    (hc : ∀ k : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge k) ↔ k = 0 ∨ k = a)
    (hz : z % 2 = 1) (h1 : z + 1 ≠ 0) (h2 : z - 1 ≠ 0) (e1 : WestOK a (z+1)) (e2 : WestOK a (z-1) ∨ a = z)
    (hb : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),Side.east⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.east⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.west⟩ → OnGamma (lapIter t Parity.blank) ⟨(z-1,1),Side.south⟩) := by
  refine ⟨fun g => ?_, fun g => Classical.byContradiction fun hs => ?_⟩
  · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z+1) (by omega) h1).1 e1
      (fun k => hb ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.east⟩).mpr g)
  · have f := lower_facts t (z-1) z (by omega) h2
    obtain ⟨nE, nW⟩ := f.1 fun k => hs ((upper_south t (z-1)).mpr k)
    rcases e2 with e | e
    · exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (z-1) (by omega) h2).1 e nW g
    · rcases f.2 ((hc z).mpr (Or.inr e.symm)) with k | k
      · exact hb k
      · exact nE ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mpr k)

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

/-- If a side s of x is not used on the lap at t, the visits to x are the uses of the opposite side. -/
private theorem visits_of_unused (t : Nat) (x : Cell) (s : Side)
    (hs : ¬ OnGamma (lapIter t Parity.blank) ⟨x,s.opposite⟩) :
    visitCount (lapIter t Parity.blank) x ≤ 1 ∧
    (0 < visitCount (lapIter t Parity.blank) x ↔ OnGamma (lapIter t Parity.blank) ⟨x,s⟩) := by
  have k : _ = visitCount (lapIter t Parity.blank) x := ind_opp t 0 x s
  have z : ind t 0 ⟨x,s.opposite⟩ = 0 := (ind_zero_iff t 0 _).mpr hs
  have l := ind_le_one t 0 ⟨x,s⟩
  refine ⟨by omega, fun g => (ind_one_iff t 0 ⟨x,s⟩).mp (by omega), fun g => ?_⟩
  have := (ind_one_iff t 0 ⟨x,s⟩).mpr g
  omega

/-- A horizontal side pairs with south, or it pairs with north. -/
private theorem mate_table : ∀ (T : Tile) (s : Side), (s = Side.east ∨ s = Side.west) →
    T.mate s = Side.south ∨ (T.mate s = Side.north ∧ T.mate Side.north = s) := by
  intro T s hs
  rcases hs with rfl | rfl <;> cases T <;> decide

/-- At a selected interface i is large and z is adjacent to it. -/
private theorem selected_geometry {u v : Nat} {i z : Int} (hsel : SelectedInterface u v i z) :
    LargeColumn u v i ∧ (z = i-1 ∨ z = i+1) := by
  rcases hsel with ⟨hl, hside⟩ | ⟨⟨hl, hside⟩, -⟩
  · exact ⟨hl, by omega⟩
  · exact ⟨hl, by omega⟩

/-- The link joins (z, 0) and (i, 0). -/
private theorem lower_link {i z : Int} (hz : z = i-1 ∨ z = i+1) (t : Nat) :
    OnGamma (lapIter t Parity.blank) ⟨(i,0),(linkSide i z).opposite⟩ ↔
      OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩ := by
  have x := onGamma_cross (lapIter t Parity.blank) ⟨(z,0),linkSide i z⟩
  have e : cross ⟨(z,0),linkSide i z⟩ = ⟨(i,0),(linkSide i z).opposite⟩ := by
    rcases link_cases i z hz with ⟨-, r, c⟩ | ⟨-, r, c⟩
    · rw [c, r]; rfl
    · rw [c, r]; rfl
  rw [e] at x
  exact x

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
include hu hv huv h hsel hfar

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

/-- If a lap crossing at i - z is a reflected loop and the side of (z, 0) away from i is unused, then H does not use its free
side, and U uses its free side only together with south. -/
private theorem free_sides_of_loop (t : Nat) (ht : u ≤ t) (htv : t < v)
    (away : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide i z).opposite⟩)
    (hloop : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) → WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide i z).opposite⟩ ∧
    (OnGamma (lapIter t Parity.blank) ⟨(i,1),linkSide i z⟩ → OnGamma (lapIter t Parity.blank) ⟨(i,1),Side.south⟩) := by
  obtain ⟨hl, hz⟩ := selected_geometry hsel
  have hi := hl.2.1
  have hi0 := hl.1
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  by_cases ha : a = i - z
  · have g := hloop (ha ▸ hca)
    exact ⟨(visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (z,1) (Int.le_refl 1)) _,
      fun k => absurd k ((visitCount_zero_iff _ _).mp (reflected_loop_above_zero t g (i,1) (Int.le_refl 1)) _)⟩
  have tests := selected_corner_tests u v hu hv huv h i z hsel hfar t ht htv a hodd hca
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · obtain ⟨e1, e2⟩ := tests.1 e (by omega)
    obtain rfl : i = z+1 := by omega
    rw [r] at away ⊢
    exact free_east t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away
  · obtain ⟨e1, e2⟩ := tests.2 e (by omega)
    obtain rfl : i = z-1 := by omega
    rw [r] at away ⊢
    exact free_west t a z hodd hc (by omega) (by omega) (by omega) e1 e2 away

end Interface

/-! ## The strict interval between the two link laps -/

/-- A cell that uses a horizontal side s without its south side pairs north with s and uses north. -/
private theorem pairs_north (t : Nat) (x : Cell) (s : Side) (hs : s = Side.east ∨ s = Side.west)
    (used : OnGamma (lapIter t Parity.blank) ⟨x,s⟩) (unused : ¬ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩) :
    (tiling (lapIter t Parity.blank) x).mate Side.north = s ∧ OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩ := by
  have k := onGamma_mate (lapIter t Parity.blank) x s
  rcases mate_table (tiling (lapIter t Parity.blank) x) s hs with e | ⟨e, e'⟩
  · rw [e] at k
    exact absurd (k.mpr used) unused
  · rw [e] at k
    exact ⟨e', k.mpr used⟩

/-- If B = 0 and a < c are the two laps that use the link without the south side of Z, of opposite parity, and every other crossing
at I - z is a reflected loop, then P has north weight 2 or 4 strictly between a and c. The weight of the link is not used. -/
private theorem interior_two_or_four (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (I z : Int) (hsel : SelectedInterface u v I z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (a c : Nat) (ha : u ≤ a) (hac : a < c) (hc : c < v) (hpar : a % 2 ≠ c % 2)
    (hl : ∀ t, u ≤ t → t < v → (linkAlone I z t ↔ t = a ∨ t = c))
    (hloop : ∀ t, u ≤ t → t < v → t ≠ a → t ≠ c →
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (I-z)) → WestLoopAt t ∨ EastLoopAt t) :
    edgeWeight (a+1) c ⟨(I,0),Side.north⟩ = 2 ∨ edgeWeight (a+1) c ⟨(I,0),Side.north⟩ = 4 := by
  obtain ⟨large, hz⟩ := selected_geometry hsel
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hadj : (I = z+1 ∧ linkSide I z = Side.east) ∨ (I = z-1 ∧ linkSide I z = Side.west) := by
    rcases link_cases I z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
    · exact Or.inl ⟨by omega, r⟩
    · exact Or.inr ⟨by omega, r⟩
  have away := unused_of_zero u v _ hB
  -- the two lower tiles at a link lap
  have ends : ∀ t : Nat, t = a ∨ t = c →
      (tiling (lapIter t Parity.blank) (z,0)).mate Side.north = linkSide I z ∧
      (tiling (lapIter t Parity.blank) (I,0)).mate Side.north = (linkSide I z).opposite ∧
      OnGamma (lapIter t Parity.blank) ⟨(I,1),Side.south⟩ := fun t ht => by
    have alone := (hl t (by omega) (by omega)).mpr ht
    have kP := pairs_north t (I,0) _ hm' ((lower_link hz t).mpr alone.1)
      ((ind_zero_iff t 0 _).mp (even_south_zero t 0 I large.2.1 large.1))
    exact ⟨(pairs_north t (z,0) _ hm alone.1 alone.2).1, kP.1, (upper_south t I).mpr kP.2⟩
  -- H uses south exactly on the link laps, as Z has no double visit
  have south : ∀ t, u ≤ t → t < v → (OnGamma (lapIter t Parity.blank) ⟨(z,1),Side.south⟩ ↔ t = a ∨ t = c) := by
    intro t h1 h2
    refine ⟨fun g => (hl t h1 h2).mp ?_, fun g => ?_⟩
    · have n := (ind_one_iff t 0 ⟨(z,0),Side.north⟩).mpr ((upper_south t z).mp g)
      have ns := ind_ns t 0 (z,0)
      have w := (ind_zero_iff t 0 ⟨(z,0),(linkSide I z).opposite⟩).mpr (away t h1 h2)
      have op := ind_opp t 0 (z,0) (linkSide I z)
      have one : vis t 0 (z,0) ≤ 1 := (visits_of_unused t (z,0) (linkSide I z) (away t h1 h2)).1
      exact ⟨(ind_one_iff t 0 ⟨(z,0),linkSide I z⟩).mp (by omega), (ind_zero_iff t 0 ⟨(z,0),Side.south⟩).mp (by omega)⟩
    · have alone := (hl t h1 h2).mpr g
      exact (upper_south t z).mpr (pairs_north t (z,0) _ hm alone.1 alone.2).2
  have free := fun t (h1 : u ≤ t) (h2 : t < v) (h3 : ¬ (t = a ∨ t = c)) =>
    free_sides_of_loop u v hu hv huv h I z hsel hfar t h1 h2 (away t h1 h2)
      (hloop t h1 h2 (fun e => h3 (Or.inl e)) fun e => h3 (Or.inr e))
  have hw : 7 ≤ edgeWeight u v ⟨(I,1),Side.south⟩ := by
    rw [weight_congr u v (Nat.le_of_lt huv) _ _ fun t => upper_south t I]
    exact large.2.2
  have k := two_south_square_interior u v a c I z (linkSide I z) ha hac hc hadj (h.2.1 (z,1)) (h.2.1 (I,1)) south
    (fun t h1 h2 g => Classical.byContradiction fun n => (free t h1 h2 n).1 g)
    (fun t h1 h2 g => by
      by_cases n : t = a ∨ t = c
      · exact (ends t n).2.2
      · exact (free t h1 h2 n).2 g)
    ends hw hpar
  rw [weight_congr (a+1) c hac _ _ fun t => upper_south t I] at k
  exact k

/-- **The weights 4 and 0 are excluded.** Let (I, z) be a selected interface with |z| ≥ 3, for odd returns u < v with equal return
data. Let the laps of [u, v) that use the side of (z, 0) towards I without its south side be exactly an even lap e and an odd lap
q, in either order, and let every other lap of [u, v) crossing row zero at I - z be a reflected loop. Then it is not the case that the
side towards I has weight 4 and the opposite side weight 0. -/
theorem selected_four_zero_excluded (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (I z : Int) (hsel : SelectedInterface u v I z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (e q : Nat) (he : u ≤ e) (hev : e < v) (pe : e % 2 = 0)
    (hq : u ≤ q) (hqv : q < v) (pq : q % 2 = 1)
    (hl : ∀ t, u ≤ t → t < v → (linkAlone I z t ↔ t = e ∨ t = q))
    (hloop : ∀ t, u ≤ t → t < v → t ≠ e → t ≠ q →
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (I-z)) → WestLoopAt t ∨ EastLoopAt t) :
    ¬ (edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4 ∧
       edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) := by
  rintro ⟨hA, hB⟩
  obtain ⟨large, hz⟩ := selected_geometry hsel
  obtain ⟨k1, k2⟩ := four_link_interior u v e q he hev pe hq hqv pq I z large.2.1 large.1 hz hA hB
    ((hl e he hev).mpr (Or.inl rfl)) ((hl q hq hqv).mpr (Or.inr rfl))
  rcases Nat.lt_trichotomy e q with o | o | o
  · have k := interior_two_or_four u v hu hv huv h I z hsel hfar hB e q he o hqv (by omega) hl hloop
    have := k1 o
    omega
  · omega
  · have k := interior_two_or_four u v hu hv huv h I z hsel hfar hB q e hq o hev (by omega)
      (fun t h1 h2 => (hl t h1 h2).trans Or.comm) fun t h1 h2 h3 h4 => hloop t h1 h2 h4 h3
    have := k2 o
    omega

/-! ## The direction of Y at equality

`direction_cases` and `direction_level` are copies of the private declarations of these names in OneLevelYInterface.lean. -/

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

/-- **Weight 4 needs the away side.** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z) be a
selected interface with (I - z, 0) = Y. If the side of (z, 0) towards I has weight 4, the opposite side has weight 1. -/
theorem eight_equality_y_four_needs_away (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4) :
    edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1 := by
  obtain ⟨-, -, hfar, -, -, -, -, -, -, -, -, away, -, -, -, laps⟩ :=
    eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, ⟨e1, e2, pe, -⟩, ⟨q1, q2, pq, -⟩, -, doubles⟩ := ha
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  have hout' : edgeWeight u v ⟨(I-z,0),linkSide I z⟩ = 0 := by
    rw [dir, side]
    exact hout
  have hl : ∀ t, u ≤ t → t < v → (linkAlone I z t ↔ t = e ∨ t = q) := fun t h1 h2 =>
    (laps t h1 h2).trans ⟨fun g => g.elim Or.inr fun k => Or.inl k.1, fun g => g.elim (fun k => Or.inr ⟨k, hA⟩) Or.inl⟩
  -- a crossing at Y that is not a reflected loop doubles the origin
  have hloop : ∀ t, u ≤ t → t < v → t ≠ e → t ≠ q →
      OnGamma (lapIter t Parity.blank) (axisHalfEdge (I-z)) → WestLoopAt t ∨ EastLoopAt t := by
    intro t h1 h2 h3 h4 hc
    rcases crossing_loop_or_double u v I z hsel hout' t h1 h2 hc with g | g
    · exact g
    · have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
      rw [dir] at hc'
      exact ((doubles t h1 h2).2.2.2.2.mp ⟨g.2, hc'⟩).elim (fun k => absurd k h3) fun k => absurd k h4
  have no := selected_four_zero_excluded u v hu hv huv h I z hsel hfar e q e1 e2 (by omega) q1 q2 (by omega) hl hloop
  have ne : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ ≠ 0 := fun g => no ⟨hA, g⟩
  have away' : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ ≤ 1 := away
  omega

/-- **The two remaining profiles.** Let v - u = 8V + 8 and s = 1, let the laps be as in `OneLevelDoubles`, and let (I, z) be a
selected interface with (I - z, 0) = Y. The weights of the sides of (z, 0) towards and away from I are 3 and 0, or 4 and 1. Neither
case is excluded or shown to occur. -/
theorem eight_equality_y_two_profiles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z) :
    (edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3 ∧
       edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) ∨
      (edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4 ∧
       edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, weights, -, three, -⟩ :=
    eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  rcases weights with g | g
  · exact Or.inl ⟨g, three g⟩
  · exact Or.inr ⟨g, eight_equality_y_four_needs_away u v hu hv huv h heq hs b m e q ha I z hy g⟩

/-- **Existence of an interface with one of the two profiles.** If v - u = 8V + 8 and s = 1, there are a block b, laps m, e, q as in
`OneLevelDoubles` and a selected interface (I, z) with (I - z, 0) = Y that satisfies `OneLevelYBounds` and has the weights 3 and 0,
or 4 and 1. These are necessary conditions, and it is not shown that such a pair u < v exists. The choice of the interface is
adapted from `eight_equality_one_y_interface`, without its schedule. -/
theorem eight_equality_one_y_two_profiles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1) :
    ∃ b : Rotor, ∃ m e q : Nat, ∃ I z : Int,
      OneLevelDoubles u v b m e q ∧ SelectedOnY u v b I z ∧ OneLevelYBounds u v e q I z ∧
      ((edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3 ∧
       edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0) ∨
      (edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4 ∧
       edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1)) := by
  obtain ⟨b, m, e, q, ha⟩ := eight_equality_one_doubles u v hu hv huv h heq hs
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  have level := direction_level u v hu hv huv h b hout
  have sel : ∃ I z : Int, SelectedOnY u v b I z := by
    cases b
    · obtain ⟨I, z, hsel, k, -⟩ := zero_side_selected_interface u v hu hv huv h 1 (Or.inr rfl) (level.1 rfl)
      exact ⟨I, z, hsel, by rw [k]; rfl⟩
    · obtain ⟨I, z, hsel, k, -⟩ := zero_side_selected_interface u v hu hv huv h (-1) (Or.inl rfl) (level.2 rfl)
      exact ⟨I, z, hsel, by rw [k]; rfl⟩
  obtain ⟨I, z, hy⟩ := sel
  exact ⟨b, m, e, q, I, z, ha, hy, eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy,
    eight_equality_y_two_profiles u v hu hv huv h heq hs b m e q ha I z hy⟩

end TurmiteLean.Highways.PlateauBoundary
