import TurmiteLean.Highways.PlateauBoundary.EndpointClosures
import TurmiteLean.Highways.PlateauBoundary.YExterior

/-!
# The endpoint tests on the side of H

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. Laps are absolute and lie in
[u, v). Put d = `linkSide I z`, write -d for its opposite, and let

    P = (I, 0),  Z = (z, 0),  U = (I, 1),  H = (z, 1),  L = (2z-I, 1),  H₂ = (z, 2),  C = (2z-I, 2).

The endpoint tests are applied with M = L, T = H₂, i = d, j = south, r = north, s = -d, a = e+2 and c = e+5.

**Results.**
* `y_h_exterior_window`: L, H₂ and C satisfy `ExteriorWindow` between e and q.
* `y_four_one_h_quiet`: if the sides of Z towards and away from P have weights 4 and 1, neither L nor H₂ is visited strictly between e
  and q.
* `y_three_zero_h_double`: if these weights are 3 and 0 and H has a double visit at q, L.south is not used on [u, v), L is not visited on
  [u, q), and strictly between e and q a visit to H₂ can occur only at e+5.

**Route.** The window is `y_exterior_interior_arcs` together with the reflected loops at the offsets 1, 3, 4 and 6. In the profile (4, 1)
H has double visits at e and q, so L uses d there, paired with north. Two uses of a side on laps of equal parity have a use between them,
which keeps L unvisited at a and c. The short closure at e and the long closure at q then give both endpoint conditions. In the profile
(3, 0), when H doubles at q, L uses d exactly at q. A south use of L at e would leave d paired with south at q. Without south, a visit to L before q pairs north
with -d. The equal rotors at u and v exclude it, because the last such visit would leave an even symbol at q, and the tile would then keep
the pairing of north with d up to v. The short closure at q gives the condition for the right test.

**Scope.** The results are necessary conditions. It is not shown that such a pair u < v exists, that either profile occurs or does not, or
that H₂ is visited at e+5. The double visit to H at q in the profile (3, 0) is a hypothesis, and the case of a single visit is not
treated. After q the public conclusion about L concerns its south side. The proof also rules out use of d there. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Copied helpers: uses, counters and tiles

The declarations of this section are copies of the private declarations of these names in EndpointTests.lean. -/

/-- A side is paired with one of the two sides perpendicular to it. -/
private theorem mate_perp : ∀ (T : Tile) (x y : Side), x ≠ y → x ≠ y.opposite → T.mate x = y ∨ T.mate x = y.opposite := by
  intro T x y
  cases T <;> cases x <;> cases y <;> decide

/-- Copied from the private declaration of this name in YFourOrder.lean. -/
private theorem use_iff (t : Nat) (p : LatticeHalfEdge) : OnGamma (lapIter t Parity.blank) p ↔ ind t 0 p = 1 :=
  (ind_one_iff t 0 p).symm

/-- Paired sides are used together. -/
private theorem use_mate {t : Nat} {X : Cell} {x y : Side} (h : (tiling (lapIter t Parity.blank) X).mate x = y) :
    OnGamma (lapIter t Parity.blank) ⟨X,y⟩ ↔ OnGamma (lapIter t Parity.blank) ⟨X,x⟩ := by
  subst h
  exact onGamma_mate (lapIter t Parity.blank) X x

private theorem visit_pos {t : Nat} {X : Cell} {x : Side} (h : OnGamma (lapIter t Parity.blank) ⟨X,x⟩) :
    0 < visitCount (lapIter t Parity.blank) X :=
  Nat.pos_of_ne_zero (fun z => (visitCount_zero_iff _ _).mp z x h)

private theorem count_used {t : Nat} {p : LatticeHalfEdge} (h : OnGamma (lapIter t Parity.blank) p) :
    countAt (t+1) p = countAt t p + 1 := by
  rw [countAt_step, (use_iff t p).mp h]

/-- The counter of a side is constant over an interval of laps that do not use it. -/
private theorem count_const (p : LatticeHalfEdge) (m : Nat) : ∀ n, m ≤ n →
    (∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) p) → countAt n p = countAt m p := by
  intro n
  induction n with
  | zero =>
    intro hm _
    rw [show m = 0 by omega]
  | succ n ih =>
    intro hm h
    by_cases g : m = n + 1
    · rw [g]
    · have k := ih (by omega) (fun t a b => h t a (by omega))
      have z := (ind_zero_iff n 0 p).mpr (h n (by omega) (by omega))
      rw [countAt_step, z, k, Nat.add_zero]

/-- The counters of opposite sides add up to the visit total. -/
private theorem count_opposite (t : Nat) (X : Cell) (x : Side) :
    countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩ = blankVisitTotal t X := by
  have ns := blankVisitTotal_eq_north_add_south t X
  have ew := blankVisitTotal_eq_count t X
  rw [← countAt_eq, ← countAt_eq] at ns
  cases x <;> simp only [Side.opposite] <;> omega

/-- The symbol is odd exactly when the counters of two opposite sides have odd sum. -/
private theorem symbol_odd_iff (t : Nat) (X : Cell) (x : Side) :
    parity (lapIter t Parity.blank X) = 1 ↔ (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 1 := by
  have h := blank_symbol_val_eq_visitTotal_mod_four t X
  rw [count_opposite]
  constructor
  · intro g
    have k : (lapIter t Parity.blank X).val % 2 = 1 := congrArg Fin.val g
    omega
  · intro g
    apply Fin.ext
    show (lapIter t Parity.blank X).val % 2 = 1
    omega

/-- A visit from an odd symbol switches the tile. -/
private theorem tile_switch_odd {t : Nat} {X : Cell} (x : Side) (hv : 0 < visitCount (lapIter t Parity.blank) X)
    (ho : (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 1) :
    tiling (lapIter (t+1) Parity.blank) X = (tiling (lapIter t Parity.blank) X).switch := by
  rw [lapIter_succ']
  apply tiling_lap_of
  rw [exchanged_iff]
  rcases visitCount_cases (lapIter t Parity.blank) X with h | h | h
  · omega
  · exact Or.inl ⟨h, (symbol_odd_iff t X x).mpr ho⟩
  · exact Or.inr h

/-- A double visit switches the tile. -/
private theorem tile_switch_double {t : Nat} {X : Cell} (hv : visitCount (lapIter t Parity.blank) X = 2) :
    tiling (lapIter (t+1) Parity.blank) X = (tiling (lapIter t Parity.blank) X).switch := by
  rw [lapIter_succ']
  exact tiling_lap_of _ _ (exchanged_of_double _ _ hv)

/-- At most one visit, from an even symbol, leaves the tile. -/
private theorem tile_keep_even {t : Nat} {X : Cell} (x : Side) (hv : visitCount (lapIter t Parity.blank) X ≠ 2)
    (he : (countAt t ⟨X,x⟩ + countAt t ⟨X,x.opposite⟩) % 2 = 0) :
    tiling (lapIter (t+1) Parity.blank) X = tiling (lapIter t Parity.blank) X := by
  rw [lapIter_succ']
  apply tiling_lap_of_not
  rw [exchanged_iff]
  rintro (⟨-, h⟩ | h)
  · have := (symbol_odd_iff t X x).mp h
    omega
  · exact hv h

/-- The tile is constant over an interval of laps that do not visit the cell. -/
private theorem tile_const (X : Cell) (m : Nat) : ∀ n, m ≤ n →
    (∀ t, m ≤ t → t < n → visitCount (lapIter t Parity.blank) X = 0) →
    tiling (lapIter n Parity.blank) X = tiling (lapIter m Parity.blank) X := by
  intro n
  induction n with
  | zero =>
    intro hm _
    rw [show m = 0 by omega]
  | succ n ih =>
    intro hm h
    by_cases g : m = n + 1
    · rw [g]
    · rw [← ih (by omega) (fun t a b => h t a (by omega)), lapIter_succ']
      exact tiling_lap_of_not _ _ (not_exchanged_of_zero _ _ (h n (by omega) (by omega)))

/-! ## Copied helpers: crossings at a selected interface

The declarations of this section are copies of the private declarations of these names in YExterior.lean, which records their origins.
Only the conclusion of `selected_corner_tests` is shortened, to the column 2z - i. -/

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

/-- The corner tests at a selected interface. A crossing other than i - z passes the test at 2z - i. Near
and outer ends are both covered, with large columns on one ray or on both. -/
private theorem selected_corner_tests (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z)
    (t : Nat) (ht : u ≤ t) (htv : t < v) (a : Int) (ha : a % 2 = 1)
    (hc : OnGamma (lapIter t Parity.blank) (axisHalfEdge a)) :
    (z = i-1 → a ≠ 1 → EastOK a (z-1)) ∧
    (z = i+1 → a ≠ -1 → WestOK a (z+1)) := by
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

/-- Off the reflected loops, H does not use its side away from U if Z does not use its side away from P. Adapted from the first halves of
the private `free_sides_of_loop`, `free_east` and `free_west` in YQuietInterval.lean. -/
private theorem free_side_unused (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (i z : Int) (hsel : SelectedInterface u v i z) (hfar : z ≤ -3 ∨ 3 ≤ z) (t : Nat) (ht : u ≤ t) (htv : t < v)
    (away : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,0),(linkSide i z).opposite⟩)
    (hloop : OnGamma (lapIter t Parity.blank) (axisHalfEdge (i-z)) → WestLoopAt t ∨ EastLoopAt t) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide i z).opposite⟩ := by
  obtain ⟨hl, hz⟩ := selected_geometry hsel
  have hi := hl.2.1
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  by_cases ha : a = i - z
  · exact (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t (hloop (ha ▸ hca)) (z,1) (Int.le_refl 1)) _
  have tests := selected_corner_tests u v hu hv huv h i z hsel hfar t ht htv a hodd hca
  rcases link_cases i z hz with ⟨e, r, -⟩ | ⟨e, r, -⟩
  · have e1 := tests.1 e (by omega)
    rw [r] at away ⊢
    intro g
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a hodd hc (z-1) (by omega) (by omega)).2 e1
      (fun k => away ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.west⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.west⟩).mpr g)
  · have e1 := tests.2 e (by omega)
    rw [r] at away ⊢
    intro g
    exact (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a hodd hc (z+1) (by omega) (by omega)).1 e1
      (fun k => away ((onGamma_cross (lapIter t Parity.blank) ⟨(z,0),Side.east⟩).mp k))
      ((onGamma_cross (lapIter t Parity.blank) ⟨(z,1),Side.east⟩).mpr g)

/-- The laps from e to q other than e, e+2, e+5 and q are reflected loops. Adapted from the private `interval_schedule` in
YExterior.lean. -/
private theorem interior_loops (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) (hv7 : e + 7 < v)
    (k : Nat) (hk : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 6) : WestLoopAt (e+k) ∨ EastLoopAt (e+k) := by
  obtain ⟨i, j, ho⟩ := eight_equality_outward_order u v hu hv huv h heq hs b m e q ha
  have row := (eight_equality_forced_schedule u v hu hv huv h heq hs b m e q i j ha ho).1.2 k (by omega)
  have lap : oneLevelLap u v e k = e + k := ite_eq_left (by omega)
  rw [lap] at row
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, lX, lY⟩ := row
  have loops : ∀ c : Rotor, OneLevelLoop c (e+k) → WestLoopAt (e+k) ∨ EastLoopAt (e+k) := by
    intro c g
    unfold OneLevelLoop at g
    cases c
    · exact Or.inl g
    · exact Or.inr g
  by_cases c : k = 3 ∨ k = 4
  · exact loops _ (lX.mpr c)
  · exact loops _ (lY.mpr (by omega))

/-! ## Static tables -/

private theorem mate_symm : ∀ (T : Tile) (x y : Side), T.mate x = y → T.mate y = x := by
  intro T x y
  cases T <;> cases x <;> cases y <;> decide

/-- Switching a tile replaces the partner of a side by the opposite side. -/
private theorem switch_opposite : ∀ (T : Tile) (x y : Side), T.mate x = y → T.switch.mate x = y.opposite := by
  intro T x y
  cases T <;> cases x <;> cases y <;> decide

/-- North and south have opposite partners. -/
private theorem north_opposite : ∀ (T : Tile) (y : Side), T.mate Side.south = y → T.mate Side.north = y.opposite := by
  intro T y
  cases T <;> cases y <;> decide

private theorem horizontal_opposite {l : Side} (hl : l = Side.east ∨ l = Side.west) :
    l.opposite = Side.east ∨ l.opposite = Side.west := by
  rcases hl with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## Uses of one cell -/

/-- If the lap uses the horizontal side l and not south, l pairs with north. -/
private theorem north_of_used {t : Nat} {X : Cell} {l : Side} (hl : l = Side.east ∨ l = Side.west)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨X,Side.south⟩) (hu : OnGamma (lapIter t Parity.blank) ⟨X,l⟩) :
    (tiling (lapIter t Parity.blank) X).mate l = Side.north := by
  rcases mate_perp (tiling (lapIter t Parity.blank) X) l Side.north (by rcases hl with rfl | rfl <;> decide)
    (by rcases hl with rfl | rfl <;> decide) with g | g
  · exact g
  · exact absurd ((use_mate g).mpr hu) hS

/-- A visit that uses neither south nor the horizontal side d is single, uses north and pairs north with the side opposite to d. -/
private theorem north_arc {t : Nat} {X : Cell} {d : Side} (hd : d = Side.east ∨ d = Side.west)
    (hS : ¬ OnGamma (lapIter t Parity.blank) ⟨X,Side.south⟩) (hD : ¬ OnGamma (lapIter t Parity.blank) ⟨X,d⟩)
    (hv : visitCount (lapIter t Parity.blank) X ≠ 0) :
    visitCount (lapIter t Parity.blank) X = 1 ∧ OnGamma (lapIter t Parity.blank) ⟨X,d.opposite⟩ ∧
    (tiling (lapIter t Parity.blank) X).mate Side.north = d.opposite := by
  have o : _ = visitCount (lapIter t Parity.blank) X := ind_opp t 0 X d
  have a := (ind_zero_iff t 0 ⟨X,d⟩).mpr hD
  have c := ind_le_one t 0 ⟨X,d.opposite⟩
  have uO : OnGamma (lapIter t Parity.blank) ⟨X,d.opposite⟩ := (ind_one_iff t 0 _).mp (by omega)
  exact ⟨by omega, uO, mate_symm _ _ _ (north_of_used (horizontal_opposite hd) hS uO)⟩

/-- Two uses of a half-edge on laps of equal parity have a use between them. -/
private theorem no_second_use (p : LatticeHalfEdge) (m n : Nat) (hmn : m < n) (par : m % 2 = n % 2)
    (hm : OnGamma (lapIter m Parity.blank) p) (between : ∀ t, m < t → t < n → ¬ OnGamma (lapIter t Parity.blank) p) :
    ¬ OnGamma (lapIter n Parity.blank) p := by
  intro hn
  have a := countAt_mod_two_on_gamma m _ hm
  have b := countAt_mod_two_on_gamma n _ hn
  have c := count_used hm
  have k := count_const p (m+1) n hmn (fun t x y => between t x y)
  omega

/-- If the even lap e uses one of the two sides of an exterior visit, the cell is not visited at a. -/
private theorem miss_first {e a c q : Nat} {X : Cell} {i r x : Side} (h : ExteriorVisits e a c q X i r)
    (hea : e < a) (hac : a < c) (hcq : c < q) (par : e % 2 = a % 2) (hx : x = i.opposite ∨ x = r)
    (hu : OnGamma (lapIter e Parity.blank) ⟨X,x⟩) : visitCount (lapIter a Parity.blank) X = 0 := by
  refine Classical.byContradiction fun g => ?_
  refine no_second_use ⟨X,x⟩ e a hea par hu (fun t h1 h2 k => ?_) (((h a hea (by omega) (by omega)).2.2 x).mpr hx)
  have := (h t h1 (by omega) (visit_pos k)).1
  omega

/-- If the odd lap q uses one of the two sides of an exterior visit, the cell is not visited at c. -/
private theorem miss_last {e a c q : Nat} {X : Cell} {i r x : Side} (h : ExteriorVisits e a c q X i r)
    (hea : e < a) (hac : a < c) (hcq : c < q) (par : c % 2 = q % 2) (hx : x = i.opposite ∨ x = r)
    (hu : OnGamma (lapIter q Parity.blank) ⟨X,x⟩) : visitCount (lapIter c Parity.blank) X = 0 := by
  refine Classical.byContradiction fun g => ?_
  refine no_second_use ⟨X,x⟩ c q hcq par (((h c (by omega) hcq (by omega)).2.2 x).mpr hx) (fun t h1 h2 k => ?_) hu
  have := (h t (by omega) h2 (visit_pos k)).1
  omega

/-! ## A cell that uses neither south nor d -/

/-- If north pairs with d at m and neither south nor d is used on [m, n), the cell is not visited on [m, n). -/
private theorem stays_quiet {X : Cell} {d : Side} (hd : d = Side.east ∨ d = Side.west) (m n : Nat)
    (hS : ∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) ⟨X,Side.south⟩)
    (hD : ∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) ⟨X,d⟩)
    (h0 : (tiling (lapIter m Parity.blank) X).mate Side.north = d) :
    ∀ t, m ≤ t → t < n → visitCount (lapIter t Parity.blank) X = 0 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro h1 h2
    refine Classical.byContradiction fun g => ?_
    have k := (north_arc hd (hS t h1 h2) (hD t h1 h2) g).2.2
    rw [tile_const X m t h1 (fun s x y => ih s y x (by omega)), h0] at k
    exact d.opposite_ne k.symm

/-- Suppose neither south nor d is used on [m, n). If north pairs with d at n, then the cell is not visited on [m, n), or its symbol at n
is even. The last visit pairs north with the other side and has to switch the tile, which it does only from an odd symbol. -/
private theorem quiet_or_even {X : Cell} {d : Side} (hd : d = Side.east ∨ d = Side.west) (m : Nat) : ∀ n, m ≤ n →
    (∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) ⟨X,Side.south⟩) →
    (∀ t, m ≤ t → t < n → ¬ OnGamma (lapIter t Parity.blank) ⟨X,d⟩) →
    (tiling (lapIter n Parity.blank) X).mate Side.north = d →
    (∀ t, m ≤ t → t < n → visitCount (lapIter t Parity.blank) X = 0) ∨
    (countAt n ⟨X,d⟩ + countAt n ⟨X,d.opposite⟩) % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _
    exact Or.inl fun t _ y => absurd y (Nat.not_lt_zero t)
  | succ n ih =>
    intro hm hS hD mate
    by_cases g : m = n + 1
    · exact Or.inl fun t x y => by omega
    have step := countAt_step n ⟨X,d⟩
    have step' := countAt_step n ⟨X,d.opposite⟩
    have o : _ = visitCount (lapIter n Parity.blank) X := ind_opp n 0 X d
    by_cases hv : visitCount (lapIter n Parity.blank) X = 0
    · have keep := tile_const X n (n+1) (Nat.le_succ n) (fun t x y => by
        rw [show t = n by omega]
        exact hv)
      rw [keep] at mate
      rcases ih (by omega) (fun t x y => hS t x (by omega)) (fun t x y => hD t x (by omega)) mate with k | k
      · refine Or.inl fun t x y => ?_
        by_cases f : t = n
        · rw [f]
          exact hv
        · exact k t x (by omega)
      · exact Or.inr (by omega)
    · obtain ⟨one, -, arc⟩ := north_arc hd (hS n (by omega) (by omega)) (hD n (by omega) (by omega)) hv
      by_cases par : (countAt n ⟨X,d⟩ + countAt n ⟨X,d.opposite⟩) % 2 = 0
      · rw [tile_keep_even d (by omega) par, arc] at mate
        exact absurd mate d.opposite_ne
      · exact Or.inr (by omega)

/-! ## Targets -/

/-- **The window at L, H₂ and C.** With a = e+2 and c = e+5, the laps e < a < c < q have parities even, even, odd, odd. Strictly between
e and q a visit to L or H₂ occurs only at a or c, is single, and uses exactly north and -d, and C is visited at most at a and c. The order
is that of the absolute laps. No visit is asserted, and no additional hypothesis on the weights at Z is required. -/
theorem y_h_exterior_window (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z) :
    ExteriorWindow e (e+2) (e+5) q (2*z-I,1) (z,2) (2*z-I,2)
      (linkSide I z) Side.south Side.north (linkSide I z).opposite := by
  obtain ⟨hq, hv7, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  have hz := (eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy).2.1
  have arcs := y_exterior_interior_arcs u v hu hv huv h heq hs b m e q ha I z hy
  have pe : e % 2 = 0 := ha.2.1.2.2.1
  have hd := linkSide_horizontal I z
  have nT : neighbour (z,2) (linkSide I z).opposite = (2*z-I,2) := by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
    · exact Prod.ext (show z-1 = 2*z-I by omega) rfl
    · exact Prod.ext (show z+1 = 2*z-I by omega) rfl
  refine ⟨by omega, by omega, by omega, pe, by omega, by omega, by omega, rfl, nT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 6 (rcases hd with r | r <;> rw [r] <;> decide)
  · intro t h1 h2 hvis
    obtain ⟨k1, k2, k3⟩ := arcs t h1 h2 _ _ (Or.inl ⟨Or.inl rfl, rfl⟩) hvis
    exact ⟨k1, k2, fun s => (k3 s).trans or_comm⟩
  · intro t h1 h2 hvis
    exact arcs t h1 h2 _ _ (Or.inl ⟨Or.inr rfl, rfl⟩) hvis
  · intro t h1 h2 h3 h4
    obtain ⟨k, rfl⟩ : ∃ k, t = e + k := ⟨t - e, by omega⟩
    refine reflected_loop_above_zero (e+k)
      (interior_loops u v hu hv huv h heq hs b m e q ha hv7 k (by omega)) (2*z-I,2) ?_
    show (1:Int) ≤ 2
    decide

/-- **The profile (4, 1).** If the sides of Z towards and away from P have weights 4 and 1, neither L nor H₂ is visited on a lap strictly
between e and q. The laps e and q themselves are not included. -/
theorem y_four_one_h_quiet (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 4)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 1) :
    ∀ t, e < t → t < q →
      visitCount (lapIter t Parity.blank) (2*z-I,1) = 0 ∧
      visitCount (lapIter t Parity.blank) (z,2) = 0 := by
  have hw := y_h_exterior_window u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨eq, -, dHe, dHq, mHe, -, mUq, quiet⟩ :=
    y_four_one_upper_interval u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨w, qw, -, -, southL⟩ := y_four_one_left_south u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨r, _, -, -, re, -, -, -, -, order⟩ := y_four_one_visit_order u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨large, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have e1 : u ≤ e := ha.2.1.1
  have q2 : q < v := ha.2.2.1.2.1
  have hd := linkSide_horizontal I z
  -- at e and q the double visit to H leads to L, which pairs d with north
  have ends : ∀ t, t = e ∨ t = q → visitCount (lapIter t Parity.blank) (z,1) = 2 →
      OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),linkSide I z⟩ ∧
      (tiling (lapIter t Parity.blank) (2*z-I,1)).mate (linkSide I z) = Side.north ∧
      OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),Side.north⟩ := by
    intro t ht g
    have k := (side_step hz t (2*z-I) z 1 (by omega)).mpr ((visitCount_two_iff _ _).mp g _)
    have k' := north_of_used hd (fun f => by
      have := (southL t (by omega) (by omega)).1.mp f
      omega) k
    exact ⟨k, k', (use_mate k').mpr k⟩
  obtain ⟨uLe, mLe, nLe⟩ := ends e (Or.inl rfl) dHe
  obtain ⟨uLq, mLq, nLq⟩ := ends q (Or.inr rfl) dHq
  have hw' := hw
  obtain ⟨hea, hac, hcq, pe, pa, pc, pq, -, -, -, -, -, -, -, -, vL, vT, -⟩ := hw'
  have missA := miss_first vL hea hac hcq (by omega) (Or.inr rfl) nLe
  have missC := miss_last vL hea hac hcq (by omega) (Or.inr rfl) nLq
  -- H switches at e and rests up to q
  have mHq : (tiling (lapIter q Parity.blank) (z,1)).mate Side.south = (linkSide I z).opposite := by
    rw [tile_const (z,1) (e+1) q eq (fun t x y => (quiet t x y).2), tile_switch_double dHe]
    exact switch_opposite _ _ _ mHe
  -- the pairings of Z and P at q
  obtain ⟨-, oS, oD, -⟩ := order q (by omega) q2
  have uZ := oD.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have mZ := mate_symm _ _ _ (north_of_used hd (fun f => by
    have := oS.mp f
    omega) uZ)
  have mP := mate_symm _ _ _ (north_of_used (horizontal_opposite hd)
    ((ind_zero_iff q 0 _).mp (even_south_zero q 0 I large.2.1 large.1)) ((side_step hz q z I 0 (by omega)).mp uZ))
  have condE := short_endpoint_condition e I z 0 (Int.le_refl 0) hz uLe mLe (north_opposite _ _ mHe)
  have condQ := long_endpoint_condition q I z 0 (Int.le_refl 0) hz uLq mLq mHq mUq mP mZ
  have right := right_endpoint_test e (e+2) (e+5) q _ _ _ _ _ _ _ hw condQ missA
  have left := left_endpoint_test e (e+2) (e+5) q _ _ _ _ _ _ _ hw condE missC
  intro t h1 h2
  refine ⟨Classical.byContradiction fun g => ?_, Classical.byContradiction fun g => ?_⟩
  · rcases (vL t h1 h2 (Nat.pos_of_ne_zero g)).1 with k | k
    · exact g (k ▸ missA)
    · exact g (k ▸ missC)
  · rcases (vT t h1 h2 (Nat.pos_of_ne_zero g)).1 with k | k
    · exact g (k ▸ right)
    · exact g (k ▸ left)

/-- **The profile (3, 0) with a double visit to H at q.** Let the sides of Z towards and away from P have weights 3 and 0, and let H have
a double visit at q. Then L.south is not used on [u, v), L is not visited on [u, q), and strictly between e and q a visit to H₂ occurs
only at e+5. A visit at e+5 is not asserted. The double visit is a hypothesis, and nothing is claimed if H has a single visit at q. -/
theorem y_three_zero_h_double (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (hd : visitCount (lapIter q Parity.blank) (z,1) = 2) :
    (∀ t, u ≤ t → t < v → ¬ OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),Side.south⟩) ∧
    (∀ t, u ≤ t → t < q → visitCount (lapIter t Parity.blank) (2*z-I,1) = 0) ∧
    (∀ t, e < t → t < q → 0 < visitCount (lapIter t Parity.blank) (z,2) → t = e+5) := by
  have hw := y_h_exterior_window u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨eq, before, -, -, -, -, -, mHq, -⟩ := y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
  have southL := y_three_zero_left_south u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  obtain ⟨-, ⟨e1, e2, -⟩, ⟨q1, q2, -⟩, -, doubles⟩ := ha
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  rw [← dir, ← side] at hout
  have hm := linkSide_horizontal I z
  -- L uses d at no lap other than q
  have onlyD : ∀ t, u ≤ t → t < v → OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),linkSide I z⟩ → t = q := by
    intro t h1 h2 g
    refine Classical.byContradiction fun ne => ?_
    have gH := (side_step hz t (2*z-I) z 1 (by omega)).mp g
    by_cases lt : t < q
    · exact (visitCount_zero_iff _ _).mp (before t h1 lt).2.2.1 _ gH
    · refine free_side_unused u v hu hv huv h I z hsel hfar t h1 h2 (unused_of_zero u v _ hB t h1 h2) (fun hc => ?_) gH
      rcases crossing_loop_or_double u v I z hz hout t h1 h2 hc with k | k
      · exact k
      · have hc' : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hc
        rw [dir] at hc'
        have := (doubles t h1 h2).2.2.2.2.mp ⟨k.2, hc'⟩
        omega
  -- at q the double visit to H leads to L, which pairs d with north
  have uLq := (side_step hz q (2*z-I) z 1 (by omega)).mpr ((visitCount_two_iff _ _).mp hd _)
  have sLq : ¬ OnGamma (lapIter q Parity.blank) ⟨(2*z-I,1),Side.south⟩ := fun g => by
    have := southL q q1 q2 g
    omega
  have mLq := north_of_used hm sLq uLq
  have nLq := (use_mate mLq).mpr uLq
  have hw' := hw
  obtain ⟨hea, hac, hcq, pe, pa, pc, pq, -, -, -, -, -, -, -, -, vL, vT, -⟩ := hw'
  have missC := miss_last vL hea hac hcq (by omega) (Or.inr rfl) nLq
  have ne := (linkSide I z).opposite_ne
  -- a south use of L could occur only at e, and would leave d paired with south at q
  have noS : ∀ t, u ≤ t → t < v → ¬ OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),Side.south⟩ := by
    intro t h1 h2 g
    rw [southL t h1 h2 g] at g
    have offD : ∀ s, e ≤ s → s < q → ¬ OnGamma (lapIter s Parity.blank) ⟨(2*z-I,1),linkSide I z⟩ := fun s x y k => by
      have := onlyD s (by omega) (by omega) k
      omega
    have perp : Side.south ≠ linkSide I z ∧ Side.south ≠ (linkSide I z).opposite := by
      rcases hm with r | r <;> rw [r] <;> decide
    have mS : (tiling (lapIter e Parity.blank) (2*z-I,1)).mate Side.south = (linkSide I z).opposite := by
      rcases mate_perp (tiling (lapIter e Parity.blank) (2*z-I,1)) _ _ perp.1 perp.2 with k | k
      · exact absurd ((use_mate k).mpr g) (offD e (Nat.le_refl e) eq)
      · exact k
    have uO := (use_mate mS).mpr g
    have missA := miss_first vL hea hac hcq (by omega) (Or.inl rfl) uO
    have rest := tile_const (2*z-I,1) (e+1) q eq (fun t x y => Classical.byContradiction fun k => by
      rcases (vL t x y (Nat.pos_of_ne_zero k)).1 with f | f
      · exact k (f ▸ missA)
      · exact k (f ▸ missC))
    have c1 := countAt_mod_two_on_gamma e _ uO
    have c2 := countAt_mod_two_on_gamma q _ uLq
    have c3 := count_const ⟨(2*z-I,1),linkSide I z⟩ e q (Nat.le_of_lt eq) offD
    have new := switch_opposite _ _ _ mS
    rw [← tile_switch_odd (linkSide I z) (visit_pos g) (by omega), ← rest, Side.opposite_involutive] at new
    have k := (mate_symm _ _ _ new).symm.trans mLq
    exact absurd k (by decide)
  -- a visit to L before q would contradict the equal rotors at u and v
  have start : ∀ t, u ≤ t → t < q → visitCount (lapIter t Parity.blank) (2*z-I,1) = 0 := by
    have offD : ∀ t, u ≤ t → t < q → ¬ OnGamma (lapIter t Parity.blank) ⟨(2*z-I,1),linkSide I z⟩ := fun t x y k => by
      have := onlyD t x (by omega) k
      omega
    have offS := fun t (x : u ≤ t) (y : t < q) => noS t x (by omega)
    have mNq := mate_symm _ _ _ mLq
    rcases quiet_or_even hm u q q1 offS offD mNq with k | k
    · exact k
    -- the visit at q is single from an even symbol, and L is not visited after q
    have keep := tile_keep_even (linkSide I z) (fun g => sLq ((visitCount_two_iff _ _).mp g _)) k
    have mNext := mNq
    rw [← keep] at mNext
    have after := stays_quiet hm (q+1) v (fun t x y => noS t (by omega) y) (fun t x y g => by
      have := onlyD t (by omega) y g
      omega) mNext
    rw [← tile_const (2*z-I,1) (q+1) v q2 after, tiling_apply, h.2.1 (2*z-I,1), ← tiling_apply] at mNext
    exact stays_quiet hm u q offS offD mNext
  refine ⟨noS, start, fun t h1 h2 hvis => ?_⟩
  have cond := short_endpoint_condition q I z 0 (Int.le_refl 0) hz uLq mLq (north_opposite _ _ mHq)
  have right := right_endpoint_test e (e+2) (e+5) q _ _ _ _ _ _ _ hw cond (start (e+2) (by omega) (by omega))
  rcases (vT t h1 h2 hvis).1 with k | k
  · rw [k] at hvis
    have : visitCount (lapIter (e+2) Parity.blank) (z,2) = 0 := right
    omega
  · exact k

end TurmiteLean.Highways.PlateauBoundary
