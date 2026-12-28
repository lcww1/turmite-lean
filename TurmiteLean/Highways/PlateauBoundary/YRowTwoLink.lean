import TurmiteLean.Highways.PlateauBoundary.YPostQ

/-!
# The second link and the diagonal corner in the profile (3, 0)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. The side d = `linkSide I z` of
(z, 0) has weight 3 and the opposite side -d has weight 0. Laps are absolute and lie in [u, v). Both directions of d are covered.

**Notation.** f_y is the side d of (z, y), which it shares with (I, y). In row two H₂ = (z, 2), U₂ = (I, 2) and C = (2z - I, 2). Below C
lie L in row one and J in row zero. t₁ and t₄ are the laps after q with a double visit to (I, 1), as in `YPostQSchedule`.

**Results.**
* `y_row_two_link_confined`: f₂ is used at most on the laps e, q, t₁, t₄.
* `y_row_two_missing_link`: if f₂ is not used on one of these laps, no other side at its upper end is used. U₂ then has a single visit by
  south and d, and H₂ has a single visit by south and -d or none.
* `y_single_diagonal_sides`: if (z, 1) has a single visit at q, C uses neither d nor south at e and q, and on every other lap a north use
  of C comes with a use of d.
* `y_row_one_link_foot`, `y_diagonal_foot`: the corners at the lower ends of f₁ and of the side d of J off e and q.
* `y_single_h_free`: if (z, 1) has a single visit at q, it never uses its side -d.

**Route.** Both ends of a used side are eligible, and exactly one end of an unused side is. Off e and q a crossing at Y is a reflected loop,
which misses the positive rows, and any other crossing passes the corner tests at J, and at I unless it is z. This gives the lower end of
f₁, and f₁ is unused off q, t₁, t₄. When H is single at q, the sides d of J and L are unused, so the lower ends of the sides d of J and C are eligible on the
same laps.

**Scope.** The first two results hold for one or two visits to (z, 1) at q. All statements are necessary conditions. No use of f₂ and no
visit to C is asserted, and it is not shown that the profile (3, 0) occurs.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## Copied local declarations

The declarations of this section are copies of the private declarations of these names in YExterior.lean, which records earlier
sources. -/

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

/-- No side of an unvisited cell is used. -/
private theorem quiet_side {t : Nat} {x : Cell} (h : visitCount (lapIter t Parity.blank) x = 0) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨x,s⟩ := (visitCount_zero_iff _ _).mp h s

/-! ## Eligible corners at horizontal links -/

/-- The upper end of a horizontal side is the lower end of the same side one row higher. -/
private theorem high_low (x y : Int) {m : Side} (hm : m = Side.east ∨ m = Side.west) :
    PlateauFourArcReduction.cornerHigh ⟨(x,y),m⟩ = PlateauFourArcReduction.cornerLow ⟨(x,y+1),m⟩ := by
  rcases hm with rfl | rfl <;> simp [PlateauFourArcReduction.cornerLow, PlateauFourArcReduction.cornerHigh]

/-- The link of (z, y) towards (I, y) has the same ends when it is read from (I, y). -/
private theorem link_ends {I z : Int} (hz : z = I-1 ∨ z = I+1) (y : Int) :
    PlateauFourArcReduction.cornerLow ⟨(I,y),(linkSide I z).opposite⟩ =
      PlateauFourArcReduction.cornerLow ⟨(z,y),linkSide I z⟩ ∧
    PlateauFourArcReduction.cornerHigh ⟨(I,y),(linkSide I z).opposite⟩ =
      PlateauFourArcReduction.cornerHigh ⟨(z,y),linkSide I z⟩ := by
  rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r] <;> subst g <;>
    simp [PlateauFourArcReduction.cornerLow, PlateauFourArcReduction.cornerHigh, Side.opposite]

section Corners
variable {T : Configuration} {g : LatticeHalfEdge} {k : Cell → Fin 2}
  (hk : ∀ p : LatticeHalfEdge, k (PlateauFourArcReduction.cornerLow p) ≠ k (PlateauFourArcReduction.cornerHigh p) ↔
    T.CurveConnected g p)
  {m : Side} (hm : m = Side.east ∨ m = Side.west) (x y : Int)
include hk hm

/-- **One step up a stack of links.** The lower end of the side m of (x, y+1) is eligible if the side m of (x, y) is used. If that side is
unused, it is eligible exactly when the lower end of the side m of (x, y) is not. -/
theorem link_stack_step :
    (T.CurveConnected g ⟨(x,y),m⟩ → CornerEligible18 g k (PlateauFourArcReduction.cornerLow ⟨(x,y+1),m⟩)) ∧
    (¬ T.CurveConnected g ⟨(x,y),m⟩ →
      (CornerEligible18 g k (PlateauFourArcReduction.cornerLow ⟨(x,y+1),m⟩) ↔
        ¬ CornerEligible18 g k (PlateauFourArcReduction.cornerLow ⟨(x,y),m⟩))) := by
  have s := corner_eligibility_step T g k hk ⟨(x,y),m⟩
  rw [high_low x y hm] at s
  exact ⟨fun c => (s.1 c).2, s.2⟩

/-- A used south side makes the lower ends of both horizontal sides eligible, and a used north side the upper ends. -/
theorem vertical_use_ends :
    (T.CurveConnected g ⟨(x,y),Side.south⟩ → CornerEligible18 g k (PlateauFourArcReduction.cornerLow ⟨(x,y),m⟩)) ∧
    (T.CurveConnected g ⟨(x,y),Side.north⟩ → CornerEligible18 g k (PlateauFourArcReduction.cornerHigh ⟨(x,y),m⟩)) := by
  have s := (corner_eligibility_step T g k hk ⟨(x,y),Side.south⟩).1
  have n := (corner_eligibility_step T g k hk ⟨(x,y),Side.north⟩).1
  rcases hm with rfl | rfl
  · exact ⟨fun c => (s c).2, fun c => (n c).2⟩
  · exact ⟨fun c => (s c).1, fun c => (n c).1⟩

end Corners

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
  (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
  (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) (I z : Int) (hy : SelectedOnY u v b I z)
include hu hv huv h heq hs ha hy

/-- Off e and q a lap is a reflected loop, or its nonzero crossing a is not I - z and passes the corner tests. -/
private theorem loop_or_tests (t : Nat) (h1 : u ≤ t) (h2 : t < v) (he : t ≠ e) (hq : t ≠ q) :
    (WestLoopAt t ∨ EastLoopAt t) ∨ ∃ a : Int, a % 2 = 1 ∧
      (∀ x : Int, OnGamma (lapIter t Parity.blank) (axisHalfEdge x) ↔ x = 0 ∨ x = a) ∧
      (z = I-1 → EastOK a (z-1) ∧ (EastOK a I ∨ a = z)) ∧ (z = I+1 → WestOK a (z+1) ∧ (WestOK a I ∨ a = z)) := by
  obtain ⟨-, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hout := (eight_equality_outward_residues u v hu hv huv h heq hs b m e q ha).2.1
  obtain ⟨hsel, dir⟩ := hy
  have side : linkSide I z = pairSide (otherBlock b) := by
    rcases direction_cases b I z dir with ⟨-, -, s⟩ | ⟨-, -, s⟩ <;> exact s
  rw [← dir, ← side] at hout
  obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  have hca := (hc a).mpr (Or.inr rfl)
  by_cases ea : a = I - z
  · rw [ea] at hca
    rcases crossing_loop_or_double u v I z hz hout t h1 h2 hca with g | g
    · exact Or.inl g
    · have hY : OnGamma (lapIter t Parity.blank) ⟨(I-z,0),Side.south⟩ := hca
      rw [dir] at hY
      rcases (ha.2.2.2.2 t h1 h2).2.2.2.2.mp ⟨g.2, hY⟩ with k | k
      · exact absurd k he
      · exact absurd k hq
  · have tests := selected_corner_tests u v hu hv huv h I z hsel hfar t h1 h2 a hodd hca
    exact Or.inr ⟨a, hodd, hc, fun g => tests.1 g (by omega), fun g => tests.2 g (by omega)⟩

/-- **The lower end of f₁.** Off e and q a lap is a reflected loop or the lower end of the side `linkSide I z` of (z, 1) is eligible. Of
the profile only the weight zero of the side of (z, 0) away from I is used. -/
theorem y_row_one_link_foot (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (t : Nat) (h1 : u ≤ t) (h2 : t < v) (he : t ≠ e) (hq : t ≠ q) (k : Cell → Fin 2)
    (hk : ∀ p : LatticeHalfEdge, k (PlateauFourArcReduction.cornerLow p) ≠ k (PlateauFourArcReduction.cornerHigh p) ↔
      (tiling (lapIter t Parity.blank)).CurveConnected axisEdge p) :
    (WestLoopAt t ∨ EastLoopAt t) ∨
      CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(z,1),linkSide I z⟩) := by
  obtain ⟨large, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hI := large.2.1
  have hI0 := large.1
  refine (loop_or_tests u v hu hv huv h heq hs b m e q ha I z hy t h1 h2 he hq).imp_right fun ⟨a, hodd, hc, east, west⟩ => ?_
  have step := link_stack_step hk (linkSide_horizontal I z) z 0
  by_cases f : OnGamma (lapIter t Parity.blank) ⟨(z,0),linkSide I z⟩
  · exact step.1 f
  · refine (step.2 f).mpr ?_
    -- a crossing at z would use the link, as the opposite side has weight zero
    have ne : a ≠ z := fun g => by
      have o : _ = visitCount (lapIter t Parity.blank) (z,0) := ind_opp t 0 (z,0) (linkSide I z)
      rw [(ind_zero_iff t 0 _).mpr f, (ind_zero_iff t 0 _).mpr (unused_of_zero u v _ hB t h1 h2)] at o
      exact quiet_side o.symm Side.south ((hc z).mpr (Or.inr g.symm))
    have elig := corner_eligibility_iff _ axisEdge a hodd hc k hk I hI hI0
    unfold WestOK EastOK at elig
    unfold EastOK at east
    unfold WestOK at west
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r] <;> intro c
    · have c' : CornerEligible18 axisEdge k (z,-1) := c
      rw [g] at c'
      have := elig.1.mp c'
      have := (east g).2
      omega
    · have c' : CornerEligible18 axisEdge k (z-1,-1) := c
      rw [show z - 1 = I by omega] at c'
      have := elig.2.mp c'
      have := (west g).2
      omega

/-- **The lower end of the side d of J.** Here J = (2z - I, 0). At e and q this corner is not eligible. On every other lap it is eligible or
the lap is a reflected loop. No hypothesis on the weights at (z, 0) is used. -/
theorem y_diagonal_foot (t : Nat) (h1 : u ≤ t) (h2 : t < v) (k : Cell → Fin 2)
    (hk : ∀ p : LatticeHalfEdge, k (PlateauFourArcReduction.cornerLow p) ≠ k (PlateauFourArcReduction.cornerHigh p) ↔
      (tiling (lapIter t Parity.blank)).CurveConnected axisEdge p) :
    ((t = e ∨ t = q) → ¬ CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(2*z-I,0),linkSide I z⟩)) ∧
    (t ≠ e → t ≠ q → (WestLoopAt t ∨ EastLoopAt t) ∨
      CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(2*z-I,0),linkSide I z⟩)) := by
  obtain ⟨large, hz, hfar, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hI := large.2.1
  have hJ : (2*z-I) % 2 = 0 := by omega
  have hJ0 : 2*z-I ≠ 0 := by omega
  refine ⟨fun g c => ?_, fun he hq => ?_⟩
  · have hY := ((ha.2.2.2.2 t h1 h2).2.2.2.2.mpr g).2
    rw [← hy.2] at hY
    obtain ⟨a, hodd, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
    have ea := (hc _).mp hY
    have elig := corner_eligibility_iff _ axisEdge a hodd hc k hk (2*z-I) hJ hJ0
    unfold WestOK EastOK at elig
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r] at c
    · have := elig.2.mp c
      omega
    · have := elig.1.mp c
      omega
  · refine (loop_or_tests u v hu hv huv h heq hs b m e q ha I z hy t h1 h2 he hq).imp_right fun ⟨a, hodd, hc, east, west⟩ => ?_
    have elig := corner_eligibility_iff _ axisEdge a hodd hc k hk (2*z-I) hJ hJ0
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
    · refine elig.2.mpr ?_
      rw [show 2*z-I = z-1 by omega]
      exact (east g).1
    · refine elig.1.mpr ?_
      rw [show 2*z-I = z+1 by omega]
      exact (west g).1

/-- **The free side of H.** In the profile (3, 0) with a single visit to H = (z, 1) at q, H uses its side away from I on no lap of [u, v). -/
theorem y_single_h_free (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (single : visitCount (lapIter q Parity.blank) (z,1) = 1) (t : Nat) (h1 : u ≤ t) (h2 : t < v) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),(linkSide I z).opposite⟩ := by
  obtain ⟨-, before, -, -, -, -, -, mH, -⟩ := y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB
  obtain ⟨-, -, southH, -⟩ := y_three_first_link u v hu hv huv h heq hs b m e q ha I z hy hA hB
  rcases Nat.lt_trichotomy t q with g | rfl | g
  · exact quiet_side (before t h1 g).2.2.1 _
  · have link := onGamma_mate (lapIter t Parity.blank) (z,1) Side.south
    rw [mH] at link
    have one := (ind_one_iff t 0 _).mpr (link.mpr ((southH t h1 h2).mpr rfl))
    have o : _ = visitCount (lapIter t Parity.blank) (z,1) := ind_opp t 0 (z,1) (linkSide I z)
    exact (ind_zero_iff t 0 _).mp (by omega)
  · exact (y_three_post_q_free u v hu hv huv h heq hs b m e q ha I z hy hA hB t g h2).1

end Interface

/-! ## Targets -/

/-- **Confinement of f₂.** In the profile (3, 0) the row-two link between (z, 2) and (I, 2) is used at most on e, q, t₁ and t₄. -/
theorem y_row_two_link_confined (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆) :
    ∀ k, u ≤ k → k < v →
      OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩ → (k = e ∨ k = q ∨ k = t₁ ∨ k = t₄) := by
  intro t h1 h2 used
  refine Classical.byContradiction fun ne => ?_
  have before := (y_three_forced_visit u v hu hv huv h heq hs b m e q ha I z hy hA hB).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, after, -⟩ := sch
  have f1 : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,1),linkSide I z⟩ := by
    rcases Nat.lt_trichotomy t q with g | g | g
    · exact quiet_side (before t h1 g).2.2.1 _
    · exact absurd (Or.inr (Or.inl g)) ne
    · exact fun c => ne (Or.inr (Or.inr ((after t g h2).2.2.1.mp c)))
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  rcases y_row_one_link_foot u v hu hv huv h heq hs b m e q ha I z hy hB t h1 h2 (fun g => ne (Or.inl g))
    (fun g => ne (Or.inr (Or.inl g))) k hk with g | g
  · exact quiet_side (reflected_loop_above_zero t g (z,2) (by show (1:Int) ≤ 2; omega)) _ used
  · exact ((link_stack_step hk (linkSide_horizontal I z) z 1).2 f1).mp ((corner_eligibility_step _ _ k hk _).1 used).1 g

/-- **A missing f₂.** If f₂ is unused on one of the laps e, q, t₁, t₄, the other sides at its upper end are unused. The cell (I, 2) then has
the single visit by south and `linkSide I z`, and (z, 2) the single visit by south and the opposite side if it uses south, and none
otherwise. -/
theorem y_row_two_missing_link (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆) :
    ∀ k, u ≤ k → k < v → (k = e ∨ k = q ∨ k = t₁ ∨ k = t₄) →
      ¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩ →
      ¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),Side.north⟩ ∧
      ¬ OnGamma (lapIter k Parity.blank) ⟨(I,2),Side.north⟩ ∧
      ¬ OnGamma (lapIter k Parity.blank) ⟨(z,3),linkSide I z⟩ ∧
      visitCount (lapIter k Parity.blank) (I,2) = 1 ∧ OnGamma (lapIter k Parity.blank) ⟨(I,2),linkSide I z⟩ ∧
      (OnGamma (lapIter k Parity.blank) ⟨(z,2),Side.south⟩ →
        visitCount (lapIter k Parity.blank) (z,2) = 1 ∧ OnGamma (lapIter k Parity.blank) ⟨(z,2),(linkSide I z).opposite⟩) ∧
      (¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),Side.south⟩ → visitCount (lapIter k Parity.blank) (z,2) = 0) := by
  -- hA and hB name the profile. The proof uses it only through the schedule
  have _ := hA
  have _ := hB
  intro t h1 h2 lap f2
  obtain ⟨-, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, south⟩ := sch
  have sU := (south t h1 h2).2.mpr lap
  have hm := linkSide_horizontal I z
  have hm' : (linkSide I z).opposite = Side.east ∨ (linkSide I z).opposite = Side.west := by
    rcases hm with g | g <;> rw [g]
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  obtain ⟨low, high⟩ := link_ends hz 2
  have foot := (vertical_use_ends hk hm' I 2).1 sU
  rw [low] at foot
  have top := fun c => ((corner_eligibility_step _ _ k hk ⟨(z,2),linkSide I z⟩).2 f2).mp c foot
  have nH : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,2),Side.north⟩ := fun c => top ((vertical_use_ends hk hm z 2).2 c)
  have nU : ¬ OnGamma (lapIter t Parity.blank) ⟨(I,2),Side.north⟩ := fun c =>
    top (high ▸ (vertical_use_ends hk hm' I 2).2 c)
  have f3 : ¬ OnGamma (lapIter t Parity.blank) ⟨(z,3),linkSide I z⟩ := fun c =>
    top (high_low z 2 hm ▸ ((corner_eligibility_step _ _ k hk _).1 c).1)
  have f2' : ¬ OnGamma (lapIter t Parity.blank) ⟨(I,2),(linkSide I z).opposite⟩ := by
    have c := onGamma_cross (lapIter t Parity.blank) ⟨(z,2),linkSide I z⟩
    have x : cross ⟨(z,2),linkSide I z⟩ = ⟨(I,2),(linkSide I z).opposite⟩ := by
      rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
      · rw [show I = z + 1 by omega]; rfl
      · rw [show I = z - 1 by omega]; rfl
    rw [x] at c
    exact fun g => f2 (c.mp g)
  have use := fun p => ind_one_iff t 0 p
  have idle := fun p => ind_zero_iff t 0 p
  have vU : _ = visitCount (lapIter t Parity.blank) (I,2) := ind_ns t 0 (I,2)
  have oU : _ = visitCount (lapIter t Parity.blank) (I,2) := ind_opp t 0 (I,2) (linkSide I z)
  have vH : _ = visitCount (lapIter t Parity.blank) (z,2) := ind_ns t 0 (z,2)
  have oH : _ = visitCount (lapIter t Parity.blank) (z,2) := ind_opp t 0 (z,2) (linkSide I z)
  rw [(idle _).mpr nU, (use _).mpr sU] at vU
  rw [(idle _).mpr f2'] at oU
  rw [(idle _).mpr nH] at vH
  rw [(idle _).mpr f2] at oH
  refine ⟨nH, nU, f3, vU.symm, (use _).mp (by omega), fun c => ?_, fun c => ?_⟩
  · rw [(use _).mpr c] at vH
    exact ⟨vH.symm, (use _).mp (by omega)⟩
  · rw [(idle _).mpr c] at vH
    exact vH.symm

/-- **The diagonal corner for a single visit at q.** Let (z, 1) have one visit at q in the profile (3, 0), and let C = (2z - I, 2). At e and
q the cell C uses neither `linkSide I z` nor south. On every other lap a north use of C comes with a use of `linkSide I z`. -/
theorem y_single_diagonal_sides (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (h1 : visitCount (lapIter q Parity.blank) (z,1) = 1) :
    ∀ k, u ≤ k → k < v →
      ((k = e ∨ k = q) → ¬ OnGamma (lapIter k Parity.blank) ⟨(2*z-I,2),linkSide I z⟩ ∧
        ¬ OnGamma (lapIter k Parity.blank) ⟨(2*z-I,2),Side.south⟩) ∧
      (k ≠ e → k ≠ q → OnGamma (lapIter k Parity.blank) ⟨(2*z-I,2),Side.north⟩ →
        OnGamma (lapIter k Parity.blank) ⟨(2*z-I,2),linkSide I z⟩) := by
  intro t g1 g2
  obtain ⟨-, hz, -⟩ := eight_equality_y_interface_bounds u v hu hv huv h heq hs b m e q ha I z hy
  have hm := linkSide_horizontal I z
  obtain ⟨k, hk⟩ := exists_component_corner_potential (tiling (lapIter t Parity.blank)) axisEdge
  -- the sides d of J and L lead to (z, 0) and (z, 1)
  have next : ∀ y : Int, cross ⟨(z,y),(linkSide I z).opposite⟩ = ⟨(2*z-I,y),linkSide I z⟩ := fun y => by
    rcases link_cases I z hz with ⟨g, r, -⟩ | ⟨g, r, -⟩ <;> rw [r]
    · rw [show 2*z-I = z - 1 by omega]; rfl
    · rw [show 2*z-I = z + 1 by omega]; rfl
  have side : ∀ y : Int, ¬ OnGamma (lapIter t Parity.blank) ⟨(z,y),(linkSide I z).opposite⟩ →
      ¬ OnGamma (lapIter t Parity.blank) ⟨(2*z-I,y),linkSide I z⟩ := fun y c g => by
    rw [← next y] at g
    exact c ((onGamma_cross _ _).mp g)
  have s0 := (link_stack_step hk hm (2*z-I) 0).2 (side 0 (unused_of_zero u v _ hB t g1 g2))
  have s1 := (link_stack_step hk hm (2*z-I) 1).2
    (side 1 (y_single_h_free u v hu hv huv h heq hs b m e q ha I z hy hA hB h1 t g1 g2))
  have foot : CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(2*z-I,2),linkSide I z⟩) ↔
      CornerEligible18 axisEdge k (PlateauFourArcReduction.cornerLow ⟨(2*z-I,0),linkSide I z⟩) :=
    s1.trans ((not_congr s0).trans Classical.not_not)
  obtain ⟨barred, eligible⟩ := y_diagonal_foot u v hu hv huv h heq hs b m e q ha I z hy t g1 g2 k hk
  refine ⟨fun g => ⟨fun c => ?_, fun c => ?_⟩, fun he hq north => ?_⟩
  · exact barred g (foot.mp ((corner_eligibility_step _ _ k hk _).1 c).1)
  · exact barred g (foot.mp ((vertical_use_ends hk hm (2*z-I) 2).1 c))
  · rcases eligible he hq with g | g
    · exact absurd north (quiet_side (reflected_loop_above_zero t g (2*z-I,2) (by show (1:Int) ≤ 2; omega)) _)
    · refine Classical.byContradiction fun c => ?_
      exact ((corner_eligibility_step _ _ k hk _).2 c).mp ((vertical_use_ends hk hm (2*z-I) 2).2 north) (foot.mpr g)

end TurmiteLean.Highways.PlateauBoundary
