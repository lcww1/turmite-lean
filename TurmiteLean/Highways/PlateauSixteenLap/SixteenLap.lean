import TurmiteLean.Highways.PlateauSixteenLap.RowOneTransitions
import TurmiteLean.Highways.PlateauSixteenLap.TwentyContradiction

/-!
# The second square, the exclusion of separation sixteen, and the eighteen-lap lower bound

**Setting.** A is the boundary crossed first, B the other one, i the large column next to A and m the side from A to i. The
column w is one step further than i in the direction m. Put U = (i, 1) and V = (w, 1). They share the link h, which is the
side m of U and the side opposite to m of V. The laps c < d are the active laps of ranks 6 and 7, the seventh and eighth
active crossings. Inactive laps may lie between them. A side is used if it lies in the origin component of the tiling before
the lap. A pairing alone does not say that a side is used.

    row one       Z ----- U --h-- V
                  |       |       |
    row zero      A ----- i ----- w        drawn along m, so possibly reversed

**Local step.** `LastSquareInputs` lists the adjacency, the symbol of V at d and three facts at i, for both laps.
* `final_square_at_v`: let (w, 0) pair north with the side opposite to m at c, with north used. The square on i and w makes V
  double at c, with south paired with m. So V pairs south with the side opposite to m at d. As h is used at d, so are the
  south side of V and the north side of (w, 0).

**Two cases.**
* `final_square_shared`: w = B. The north side of (B, 0) is used only at the double lap c, but the local step uses it at d.
* `final_square_interior`: (w, 0) does not use south at c or d. The path from U through (i, 0) then forces the pairing and the
  use of the north side of (w, 0) at both laps. The square at d pairs south of V with m, against the local step.

**Assembly.** For origin weights of sum 16, `row_one_schedule` supplies the inputs. Either w = B, or w lies strictly between
the boundaries and has no active crossing in the window (`sixteen_lap_w16_exclusion`). The sum is 16 or 20, and 20 is excluded
by `sixteen_lap_w20_exclusion`. This gives `sixteen_lap_exclusion` and, with the sixteen-lap bound and parity, `gap_eighteen`.

**Scope.** `gap_eighteen` is a lower bound for two different odd returns of the blank history with equal return data. It neither
asserts that such a pair exists at separation eighteen nor excludes that separation. No stage is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSeparation PlateauFirstContact

/-- The inputs of the second square: w is next to i on the side m, the symbol at (w, 1) changes from c to d by the visits of
the lap c, and at both laps (i, 0) pairs north with m while (i, 1) pairs its used south side with m. -/
def LastSquareInputs (c d : Nat) (i w : Int) (m : Side) : Prop :=
  ((w = i+1 ∧ m = Side.east) ∨ (w = i-1 ∧ m = Side.west)) ∧
  lapIter d Parity.blank (w,1) =
    lapIter c Parity.blank (w,1) + increment (visitCount (lapIter c Parity.blank) (w,1)) ∧
  ∀ s : Nat, s = c ∨ s = d →
    (tiling (lapIter s Parity.blank) (i,0)).mate Side.north = m ∧
    (tiling (lapIter s Parity.blank) (i,1)).mate Side.south = m ∧
    OnGamma (lapIter s Parity.blank) ⟨(i,1),Side.south⟩

/-! ## Tiles and links -/

/-- Two visits switch the tile, so south is paired with the opposite side. -/
private theorem south_after_double (o : Bool) (a : Symbol) :
    (Tile.ofRotor o (rotorOf (a + increment 2))).mate Side.south =
      ((Tile.ofRotor o (rotorOf a)).mate Side.south).opposite := by
  cases o <;> revert a <;> decide

/-- A horizontal side is paired with south or with north. -/
private theorem horizontal_pair (T : Tile) (m : Side) (hm : m = Side.east ∨ m = Side.west) :
    T.mate m = Side.south ∨ (T.mate m = Side.north ∧ T.mate Side.north = m) := by
  rcases hm with rfl | rfl <;> cases T <;> decide

/-- The side paired with a used side is used. -/
private theorem used_partner (s : Nat) (x : Cell) (a b : Side)
    (e : (tiling (lapIter s Parity.blank) x).mate a = b)
    (g : OnGamma (lapIter s Parity.blank) ⟨x,a⟩) : OnGamma (lapIter s Parity.blank) ⟨x,b⟩ := by
  have k := (onGamma_mate (lapIter s Parity.blank) x a).mpr g
  rwa [e] at k

/-- Adjacent cells of a row share the link between them. -/
private theorem link_step (s : Nat) (i w j : Int) (m : Side)
    (hadj : (w = i+1 ∧ m = Side.east) ∨ (w = i-1 ∧ m = Side.west))
    (g : OnGamma (lapIter s Parity.blank) ⟨(i,j),m⟩) :
    OnGamma (lapIter s Parity.blank) ⟨(w,j),m.opposite⟩ := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (onGamma_cross (lapIter s Parity.blank) ⟨(i,j),Side.east⟩).mpr g
  · exact (onGamma_cross (lapIter s Parity.blank) ⟨(i,j),Side.west⟩).mpr g

/-- The north side of (x, 0) and the south side of (x, 1) are the same link. -/
private theorem vertical_link (s : Nat) (x : Int) :
    OnGamma (lapIter s Parity.blank) ⟨(x,1),Side.south⟩ ↔ OnGamma (lapIter s Parity.blank) ⟨(x,0),Side.north⟩ :=
  onGamma_cross (lapIter s Parity.blank) ⟨(x,0),Side.north⟩

/-! ## The second square -/

/-- **The square at V.** V is double at c and pairs south with m. Hence it pairs south with the opposite side at d, and the
link from U carries the origin component to the south side of V and the north side of (w, 0). -/
theorem final_square_at_v (c d : Nat) (i w : Int) (m : Side)
    (hs : LastSquareInputs c d i w m)
    (hw : (tiling (lapIter c Parity.blank) (w,0)).mate Side.north = m.opposite)
    (gn : OnGamma (lapIter c Parity.blank) ⟨(w,0),Side.north⟩) :
    (tiling (lapIter c Parity.blank) (w,1)).mate Side.south = m ∧
    visitCount (lapIter c Parity.blank) (w,1) = 2 ∧
    (tiling (lapIter d Parity.blank) (w,1)).mate Side.south = m.opposite ∧
    OnGamma (lapIter d Parity.blank) ⟨(w,1),Side.south⟩ ∧
    OnGamma (lapIter d Parity.blank) ⟨(w,0),Side.north⟩ := by
  obtain ⟨hadj, hsym, hi⟩ := hs
  obtain ⟨n0, s1, g1⟩ := hi c (Or.inl rfl)
  obtain ⟨eS, two⟩ := upper_square_double c i w m hadj n0 hw s1 g1 ((vertical_link c w).mpr gn)
  have eS' : (tiling (lapIter d Parity.blank) (w,1)).mate Side.south = m.opposite := by
    rw [two] at hsym
    rw [tiling_apply, hsym, south_after_double, ← tiling_apply, eS]
  -- at d the used south side of U leads through h to V
  obtain ⟨-, s1', g1'⟩ := hi d (Or.inr rfl)
  have gh := link_step d i w 1 m hadj (used_partner d (i,1) Side.south m s1' g1')
  have back : (tiling (lapIter d Parity.blank) (w,1)).mate m.opposite = Side.south := by
    rw [← eS', Tile.mate_involutive]
  have gS := used_partner d (w,1) m.opposite Side.south back gh
  exact ⟨eS, two, eS', gS, (vertical_link d w).mp gS⟩

/-- **The shared neighbour.** If w is the second boundary, its north side is used only at its double lap c, whereas the square
at V uses it again at d. -/
theorem final_square_shared (u v c d : Nat) (i w : Int) (m : Side)
    (hs : LastSquareInputs c d i w m) (hb : BoundaryDouble u v w m.opposite c)
    (hcd : c < d) (hdv : d < v) : False := by
  obtain ⟨huc, hcv, -, -, hN, hprof⟩ := hb
  have gn := (hprof c huc hcv).2.2.1.mpr rfl
  obtain ⟨-, -, -, -, gd⟩ := final_square_at_v c d i w m hs hN gn
  have e := (hprof d (by omega) hdv).2.2.1.mp gd
  omega

/-- **The interior neighbour.** Without a south use at (w, 0), the path from U through (i, 0) leaves (w, 0) through north at
both laps. The square then pairs south of V with m at d, but the double visit at c has switched that pairing. -/
theorem final_square_interior (c d : Nat) (i w : Int) (m : Side)
    (hs : LastSquareInputs c d i w m)
    (noSouth : ∀ s : Nat, s = c ∨ s = d →
      ¬ OnGamma (lapIter s Parity.blank) ⟨(w,0),Side.south⟩) : False := by
  obtain ⟨hadj, -, hi⟩ := id hs
  have hm : m.opposite = Side.east ∨ m.opposite = Side.west := by
    rcases hadj with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have north : ∀ s : Nat, s = c ∨ s = d →
      (tiling (lapIter s Parity.blank) (w,0)).mate Side.north = m.opposite ∧
      OnGamma (lapIter s Parity.blank) ⟨(w,0),Side.north⟩ := by
    intro s hsd
    obtain ⟨n0, -, g1⟩ := hi s hsd
    have gw := link_step s i w 0 m hadj (used_partner s (i,0) Side.north m n0 ((vertical_link s i).mp g1))
    rcases horizontal_pair (tiling (lapIter s Parity.blank) (w,0)) m.opposite hm with e | ⟨e, e'⟩
    · exact absurd (used_partner s (w,0) m.opposite Side.south e gw) (noSouth s hsd)
    · exact ⟨e', used_partner s (w,0) m.opposite Side.north e gw⟩
  obtain ⟨hc, gc⟩ := north c (Or.inl rfl)
  obtain ⟨hd, -⟩ := north d (Or.inr rfl)
  obtain ⟨-, -, eS', gS, -⟩ := final_square_at_v c d i w m hs hc gc
  obtain ⟨n0, s1, g1⟩ := hi d (Or.inr rfl)
  have eS := (upper_square_double d i w m hadj n0 hd s1 g1 gS).1
  exact Side.opposite_ne m (eS'.symm.trans eS)

/-! ## Separation sixteen -/

/-- **W = 16 is impossible at separation sixteen.** The column w next to i is the second boundary or lies strictly between the
boundaries. In the second case it has no active crossing in the window, so (w, 0) does not use south at the two laps. -/
theorem sixteen_lap_w16_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) (h : BlankReturnDataEq u v) :
    edgeWeight u v ⟨(0,0),Side.west⟩ + edgeWeight u v ⟨(0,0),Side.east⟩ ≠ 16 := by
  intro hW
  obtain ⟨L, R, hb⟩ := crossing_boundaries_exist u v hu hv huv h16 h hW
  obtain ⟨t, A, B, i, m, a, b, c, d, hf, hl, -, -, hua, hab, hbc, hcd, hdv, -, -, rB, rd, -, -, pc, pd⟩ :=
    row_one_schedule u v hu hv huv h16 h hW L R hb
  obtain ⟨hB, -, rc, -⟩ := rB
  have huc : u ≤ c := by omega
  have hcv : c < v := by omega
  have hud : u ≤ d := by omega
  obtain ⟨-, -, hLR, hray, -, -, -, -, -, hsupp, -, -⟩ := id hb
  -- the next column w, its adjacency and its position
  obtain ⟨w, hadj, hfar, hpos⟩ : ∃ w : Int,
      ((w = i+1 ∧ m = Side.east) ∨ (w = i-1 ∧ m = Side.west)) ∧ (w ≤ -3 ∨ 3 ≤ w) ∧
      (w = B ∨ (w ≠ L ∧ w ≠ R)) := by
    rcases hl with ⟨-, e2, e3, e4⟩ | ⟨-, e2, e3, e4⟩
    · exact ⟨i+1, Or.inl ⟨rfl, e4⟩, by omega, by omega⟩
    · exact ⟨i-1, Or.inr ⟨rfl, e4⟩, by omega, by omega⟩
  have phase := first_column_phase u v hu hv huv h16 h hW L R hb t A B i m hf hl
  have hs : LastSquareInputs c d i w m := by
    refine ⟨hadj, (active_rank_step_above u v hu hv huv h16 h hW c d 6 huc hcv hud hdv rc rd).2 (w,1)
      (Int.le_refl 1), ?_⟩
    rintro s (rfl | rfl)
    · have k := (phase s huc hcv).2
      rw [rc.2] at k
      exact ⟨k, pc.2.2.2.1, pc.2.2.2.2.1⟩
    · have k := (phase s hud hdv).2
      rw [rd.2] at k
      exact ⟨k, pd.2.2.2.1, pd.2.2.2.2.1⟩
  rcases hpos with rfl | ⟨hwL, hwR⟩
  · exact final_square_shared u v c d i w m hs hB hcd hdv
  · refine final_square_interior c d i w m hs fun s hsd g => ?_
    have hsu : u ≤ s ∧ s < v := by omega
    rcases (hsupp w).mp ⟨s, hsu.1, hsu.2, hfar, g⟩ with e | e
    · exact hwL e
    · exact hwR e

/-- **Exclusion.** Two odd returns sixteen laps apart do not have equal data. The origin weights would have the sum 16 or 20,
and both are impossible. -/
theorem sixteen_lap_exclusion (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h16 : v = u + 16) :
    ¬ BlankReturnDataEq u v := by
  intro h
  rcases sixteen_lap_origin_sum u v hu hv huv h16 h with hW | hW
  · exact sixteen_lap_w16_exclusion u v hu hv huv h16 h hW
  · exact sixteen_lap_w20_exclusion u v hu hv huv h16 h hW

/-- **Lower bound.** Two different odd returns with equal data are at least eighteen laps apart. -/
theorem gap_eighteen (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v) :
    u + 18 ≤ v := by
  have g := gap_sixteen u v hu hv huv h
  have e : v ≠ u + 16 := fun e => sixteen_lap_exclusion u v hu hv huv e h
  omega

end TurmiteLean.Highways.PlateauSixteenLap
