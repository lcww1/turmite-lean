import TurmiteLean.Highways.PlateauEighteenLap.NeighbourSchedules

/-!
# The links in row one when the heavy neighbour has no outward use

**Conditional scope.** `u` and `v` = u + 18 are odd returns of the actual blank history with equal return data. All
statements about the history are necessary conditions on such a hypothetical pair, and they treat only the case F1 in which
the outward weight of X is 0 (`ZeroOut18`). It is not shown that a pair exists or that none does. No periodicity of the
history is assumed, and no stage is evaluated.

**Cells.** b is the rotor of the side of O = (0, 0) of weight 12, in either physical orientation, and m = `pairSide b` points
from O to X. X = `pairCell b` and Y = `lightCell b` are the neighbours of O, and P is the cell two steps from O towards X.
U, V, Z and J lie immediately above O, X, Y and P. Offsets k refer to `lap18 u p k` and are not stages.

**Results.**
* `row_above_exclusion_zero`: if a curve uses the south side of O and a horizontal side of U, then it uses the same side of
  O. This holds for every configuration.
* `f1_row_one_links`: E is the offset at which X uses its south side outside its reflected loop, and `slots` are the offsets
  of the south uses of V. There are two tables, with E = 0 and E = 3 (`F1Table18`). The south uses of U, V and Z are
  determined. The horizontal sides of U are only bounded: it is not claimed that they are used.
* `f1_exceptional_parity`: at E the side of V towards J is not used. So V is not visited, or it is visited once, through its
  north and its inward side, from the block b and with a symbol of the parity of E. Which alternative holds is left open.
* `f1_links_and_exception`: both statements with the same E and `slots`.

**Argument.** Both lower corners of O are ends of its used south side. If the curve misses a horizontal side of O, the
corner potential is constant along it and the colour changes, so the upper end cannot lie on the curve. Hence a horizontal
use of U forces one of O, which the common clock lists. A reflected loop does not reach row one. At E the other crossing of
row zero is at X, so `row_above_exclusion` applies to the inward side of P, which is not used. For the parity, the south
counter of V is the north counter of X, which is even at E, since the symbol and the south counter of X both have the parity
of E there.
-/

namespace TurmiteLean.Highways.PlateauEighteenLap
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact

/-- The cell U above the origin. -/
def cellU18 : Cell := (0,1)

/-- The cell V above X = `pairCell b`. -/
def cellV18 (b : Rotor) : Cell := ((pairCell b).1,1)

/-- The cell Z above Y = `lightCell b`. -/
def cellZ18 (b : Rotor) : Cell := ((lightCell b).1,1)

/-- The cell P two steps from the origin towards X. -/
def cellP18 (b : Rotor) : Cell := if b = .left then (-2,0) else (2,0)

/-- The cell J above P. -/
def cellJ18 (b : Rotor) : Cell := ((cellP18 b).1,1)

/-- The two tables: the exceptional offset E and the offsets of the south uses of V. -/
def F1Table18 (E : Nat) (slots : List Nat) : Prop :=
  (E = 0 ∧ slots = [2,3,8,9,16,17]) ∨ (E = 3 ∧ slots = [0,1,4,5,12,13])

/-- The uses in row one by offsets from p, with the exceptional south use of X, the active laps and the loops. -/
def F1LinksAt (u p : Nat) (b : Rotor) (E : Nat) (slots : List Nat) : Prop :=
  F1Table18 E slots ∧
  ∀ k, k < 18 →
    let t := lap18 u p k
    let σ := lapIter t Parity.blank
    let m := pairSide b
    (OnGamma σ ⟨cellU18,Side.south⟩ ↔ k = 0 ∨ k = 3) ∧
    (OnGamma σ ⟨cellV18 b,Side.south⟩ ↔ k ∈ slots) ∧
    (OnGamma σ ⟨cellZ18 b,Side.south⟩ ↔ k ∈ [0,3,10,11]) ∧
    (OnGamma σ ⟨cellU18,m⟩ → k = E ∨ k ∈ slots) ∧
    (OnGamma σ ⟨cellU18,m.opposite⟩ → k ∈ [0,3,10,11]) ∧
    (OnGamma σ ⟨pairCell b,Side.south⟩ ∧ ¬ Loop18 b t ↔ k = E) ∧
    (ActiveLap t ↔ k ∈ slots ∨ k = 10 ∨ k = 11) ∧
    (k ≠ E → ¬ ActiveLap t → Loop18 b t ∨ Loop18 (otherBlock b) t) ∧
    ¬ OnGamma σ ⟨pairCell b,m⟩

/-- The lap at the exceptional offset E: V does not use its outward side, and a visit is single, through north and the
inward side, from the block b and with a symbol of the parity of E. -/
def F1Exceptional18 (u p : Nat) (b : Rotor) (E : Nat) : Prop :=
  let t := lap18 u p E
  let σ := lapIter t Parity.blank
  let x := cellV18 b
  ¬ OnGamma σ ⟨x,pairSide b⟩ ∧
    (visitCount σ x = 0 ∨
      (visitCount σ x = 1 ∧ OnGamma σ ⟨x,Side.north⟩ ∧
       OnGamma σ ⟨x,(pairSide b).opposite⟩ ∧ rotorOf (σ x) = b ∧ (σ x).val % 2 = E % 2))

/-! ## The row above the origin -/

/-- **The row above the origin.** If the curve of q uses the south side of (0, 0) and the east or west side of (0, 1), then
it uses the same side of (0, 0). The tiling is arbitrary, and nothing is assumed about other crossings of row zero. -/
theorem row_above_exclusion_zero (T : Configuration) (q : LatticeHalfEdge)
    (hs : T.CurveConnected q ⟨(0,0),Side.south⟩) (m : Side)
    (hm : m = Side.east ∨ m = Side.west) :
    T.CurveConnected q ⟨(0,1),m⟩ → T.CurveConnected q ⟨(0,0),m⟩ := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential T q
  have low := component_corner_invariant T q k hk _ hs
  have table : ∀ x y c d w : Fin 2, x + c = w → y + d = w → c ≠ d → x ≠ y := by decide
  intro habove
  have up := (component_corner_invariant T q k hk _ habove).1
  rcases hm with rfl | rfl
  · exact (hk ⟨(0,0),Side.east⟩).mp (table _ _ _ _ _ low.2 up (by decide))
  · exact (hk ⟨(0,0),Side.west⟩).mp (table _ _ _ _ _ low.1 up (by decide))

/-! ## Shared sides -/

/-- The south side of (i, 1) is the north side of (i, 0). -/
private theorem south_above (σ : SymbolField) (i : Int) :
    OnGamma σ ⟨(i,1),Side.south⟩ ↔ OnGamma σ ⟨(i,0),Side.north⟩ := onGamma_cross σ ⟨(i,0),Side.north⟩

private theorem pair_column (b : Rotor) : ∃ i : Int, (i = 0 ∨ i = 1 ∨ i = -1) ∧ pairCell b = (i,0) ∧ cellV18 b = (i,1) := by
  cases b
  · exact ⟨-1, Or.inr (Or.inr rfl), rfl, rfl⟩
  · exact ⟨1, Or.inr (Or.inl rfl), rfl, rfl⟩

private theorem south_V (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellV18 b,Side.south⟩ ↔ OnGamma σ ⟨pairCell b,Side.north⟩ := by
  cases b
  · exact south_above σ (-1)
  · exact south_above σ 1

private theorem south_Z (σ : SymbolField) (b : Rotor) :
    OnGamma σ ⟨cellZ18 b,Side.south⟩ ↔ OnGamma σ ⟨lightCell b,Side.north⟩ := by
  cases b
  · exact south_above σ 1
  · exact south_above σ (-1)

/-- A use of the side of U towards X forces the inward use of X. -/
private theorem inward_X (σ : SymbolField) (b : Rotor) (h : OnGamma σ ⟨cellU18,pairSide b⟩) :
    OnGamma σ ⟨pairCell b,(pairSide b).opposite⟩ := by
  have k : OnGamma σ ⟨(0,0),pairSide b⟩ :=
    row_above_exclusion_zero (tiling σ) axisEdge (onGamma_axis σ) (pairSide b) (by cases b <;> decide) h
  have e : cross ⟨(0,0),pairSide b⟩ = ⟨pairCell b,(pairSide b).opposite⟩ := by cases b <;> rfl
  rw [← e]
  exact (onGamma_cross σ _).mpr k

/-- A use of the side of U towards Z forces the inward use of Y. -/
private theorem inward_Y (σ : SymbolField) (b : Rotor) (h : OnGamma σ ⟨cellU18,(pairSide b).opposite⟩) :
    OnGamma σ ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ := by
  have k : OnGamma σ ⟨(0,0),(pairSide b).opposite⟩ :=
    row_above_exclusion_zero (tiling σ) axisEdge (onGamma_axis σ) (pairSide b).opposite (by cases b <;> decide) h
  have e : cross ⟨(0,0),(pairSide b).opposite⟩ = ⟨lightCell b,(pairSide (otherBlock b)).opposite⟩ := by cases b <;> rfl
  rw [← e]
  exact (onGamma_cross σ _).mpr k

/-- A lap with a reflected loop uses no side of a cell above row zero. -/
private theorem loop_above (c : Rotor) (t : Nat) (h : Loop18 c t) (x : Cell) (hx : 1 ≤ x.2) (s : Side) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨x,s⟩ := by
  have hl : WestLoopAt t ∨ EastLoopAt t := by
    cases c
    · exact Or.inl h
    · exact Or.inr h
  exact (visitCount_zero_iff _ _).mp (reflected_loop_above_zero t hl x hx) s

/-- A visit uses the north or the south side. -/
private theorem north_or_south (t : Nat) (x : Cell) (h : visitCount (lapIter t Parity.blank) x = 1) :
    OnGamma (lapIter t Parity.blank) ⟨x,Side.north⟩ ∨ OnGamma (lapIter t Parity.blank) ⟨x,Side.south⟩ := by
  have e : ind t 0 ⟨x,Side.north⟩ + ind t 0 ⟨x,Side.south⟩ = visitCount (lapIter t Parity.blank) x :=
    ind_opp t 0 x Side.north
  have l := ind_le_one t 0 ⟨x,Side.north⟩
  by_cases g : ind t 0 ⟨x,Side.north⟩ = 1
  · exact Or.inl ((ind_one_iff t 0 _).mp g)
  · exact Or.inr ((ind_one_iff t 0 _).mp (by omega))

/-! ## The two tables at X -/

/-- The part of the layout at X that is used below, in one form for both tables. -/
private def XData (u p : Nat) (b : Rotor) (E : Nat) (slots : List Nat) : Prop :=
  ∀ k, k < 18 →
    let t := lap18 u p k
    let σ := lapIter t Parity.blank
    ¬ OnGamma σ ⟨pairCell b,pairSide b⟩ ∧
    (OnGamma σ ⟨pairCell b,Side.north⟩ ↔ k ∈ slots) ∧
    (OnGamma σ ⟨pairCell b,Side.south⟩ ∧ ¬ Loop18 b t ↔ k = E) ∧
    (Loop18 b t ↔ k ≠ E ∧ k ∉ slots ∧ k ∉ [6,7,10,11,14,15]) ∧
    (Loop18 (otherBlock b) t ↔ k ∈ [6,7,14,15]) ∧
    (ActiveLap t ↔ k ∈ slots ∨ k = 10 ∨ k = 11)

private theorem symbol_add_one : ∀ a : Symbol, (a + increment 1).val % 2 = (a.val + 1) % 2 := by decide

/-- One of the two tables holds, and before the exceptional lap the symbol of X has the parity of E. For E = 3 the three
laps before it are single visits. -/
private theorem x_data (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hc : CommonClock18 u v b p) (hz : ZeroOut18 u b p) :
    ∃ E slots, F1Table18 E slots ∧ XData u p b E slots ∧
      (lapIter (lap18 u p E) Parity.blank (pairCell b)).val % 2 = E % 2 := by
  have L0 := (lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).1
  rcases hz with ⟨g, H⟩ | ⟨g, H⟩
  · refine ⟨0, _, Or.inl ⟨rfl, rfl⟩, fun k hk => ?_, ?_⟩
    · obtain ⟨a1, a2, a3, -, -, a6, a7, a8⟩ := H k hk
      refine ⟨fun o => List.not_mem_nil (a1.mp o), a3, ?_, ?_, a7, ?_⟩
      · rw [a2, a6]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [a6]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [a8]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · rw [L0]
      exact g.2.1
  · refine ⟨3, _, Or.inr ⟨rfl, rfl⟩, fun k hk => ?_, ?_⟩
    · obtain ⟨a1, a2, a3, -, -, a6, a7, a8⟩ := H k hk
      refine ⟨fun o => List.not_mem_nil (a1.mp o), a3, ?_, ?_, a7, ?_⟩
      · rw [a2, a6]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [a6]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [a8]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · obtain ⟨i, hi, e, -⟩ := pair_column b
      have step : ∀ k, k < 3 → (lapIter (lap18 u p (k+1)) Parity.blank (pairCell b)).val % 2 =
          ((lapIter (lap18 u p k) Parity.blank (pairCell b)).val + 1) % 2 := by
        intro k hk
        have inw := (ind_one_iff (lap18 u p k) 0 _).mpr ((hc.2.2.2 k (by omega)).2.2.2.1.mpr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega))
        have out := (ind_zero_iff (lap18 u p k) 0 _).mpr fun o => List.not_mem_nil ((H k (by omega)).1.mp o)
        have s : ind (lap18 u p k) 0 ⟨pairCell b,pairSide b⟩ + ind (lap18 u p k) 0 ⟨pairCell b,(pairSide b).opposite⟩ =
          visitCount (lapIter (lap18 u p k) Parity.blank) (pairCell b) := ind_opp _ 0 _ _
        have one : visitCount (lapIter (lap18 u p k) Parity.blank) (pairCell b) = 1 := by omega
        have st := lap18_symbol_step u v p hu hv h18 h i hi k
        rw [← e, one] at st
        rw [st]
        exact symbol_add_one _
      have s0 := step 0 (by decide)
      have s1 := step 1 (by decide)
      have s2 := step 2 (by decide)
      have g0 := g.2.1
      rw [← L0] at g0
      simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
      omega

/-! ## The links -/

private theorem links_of_data {u v p : Nat} {b : Rotor} (hc : CommonClock18 u v b p) {E : Nat} {slots : List Nat}
    (ht : F1Table18 E slots) (hx : XData u p b E slots) : F1LinksAt u p b E slots := by
  refine ⟨ht, fun k hk => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hx k hk
  obtain ⟨-, c2, -, c4, -, -, c7, c8, c9⟩ := hc.2.2.2 k hk
  refine ⟨?_, (south_V _ b).trans d2, (south_Z _ b).trans c8, fun g => ?_, fun g => ?_, d3, d6, fun hE ha => ?_, d1⟩
  · -- the lap uses the south side of O, so it uses the north side exactly at a double visit
    refine Iff.trans ?_ c2
    refine (south_above _ 0).trans ⟨fun g => ?_, fun g => (visitCount_two_iff _ _).mp g _⟩
    have e : ind (lap18 u p k) 0 ⟨(0,0),Side.north⟩ + ind (lap18 u p k) 0 ⟨(0,0),Side.south⟩ =
      visitCount (lapIter (lap18 u p k) Parity.blank) (0,0) := ind_opp _ 0 _ Side.north
    have n := (ind_one_iff (lap18 u p k) 0 _).mpr g
    have s := (ind_one_iff (lap18 u p k) 0 _).mpr (onGamma_axis _)
    unfold axisEdge at s
    omega
  · have i := c4.mp (inward_X _ b g)
    have nl := not_congr d4 |>.mp fun l => loop_above b _ l cellU18 (Int.le_refl 1) _ g
    by_cases hs : k ∈ slots
    · exact Or.inr hs
    · refine Or.inl (Classical.byContradiction fun hE => nl ⟨hE, hs, fun m => ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at i m
      omega
  · rcases north_or_south _ _ (c7.mp (inward_Y _ b g)) with n | s
    · exact c8.mp n
    · exact absurd g (loop_above _ _ (d5.mpr (c9.mp s)) cellU18 (Int.le_refl 1) _)
  · by_cases hl : k ∈ [6,7,14,15]
    · exact Or.inr (d5.mpr hl)
    · refine Or.inl (d4.mpr ⟨hE, fun hs => ha (d6.mpr (Or.inl hs)), fun m => ?_⟩)
      have h10 : k ≠ 10 := fun e => ha (d6.mpr (Or.inr (Or.inl e)))
      have h11 : k ≠ 11 := fun e => ha (d6.mpr (Or.inr (Or.inr e)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl m
      omega

/-- **The links in row one.** In the case without outward use of X there are E and `slots` from one of the two tables with
all statements of `F1LinksAt`. -/
theorem f1_row_one_links (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    ∃ E slots, F1LinksAt u p b E slots := by
  have _ := huv  -- this premise and the next are not needed here
  have _ := hb
  obtain ⟨E, slots, ht, hx, -⟩ := x_data u v hu hv h18 h b p hc hz
  exact ⟨E, slots, links_of_data hc ht hx⟩

/-! ## The exceptional lap -/

/-- If the lap crosses row zero at X and X does not use its outward side, then V does not use its outward side. -/
private theorem outward_V (t : Nat) (b : Rotor) (hs : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩)
    (ho : ¬ OnGamma (lapIter t Parity.blank) ⟨pairCell b,pairSide b⟩) :
    ¬ OnGamma (lapIter t Parity.blank) ⟨cellV18 b,pairSide b⟩ := by
  obtain ⟨a, ha, hc⟩ := stage_exact_mirror_crossings Parity.blank blank_blockAligned blank_reflInvariant t
  cases b
  · have e : a = -1 := by have := (hc (-1)).mp hs; omega
    have k := (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc (-2) (by decide) (by decide)).2
      (by unfold EastOK; omega) fun g => ho ((onGamma_cross _ ⟨(-1,0),Side.west⟩).mp g)
    exact fun g => k ((onGamma_cross _ ⟨(-1,1),Side.west⟩).mpr g)
  · have e : a = 1 := by have := (hc 1).mp hs; omega
    have k := (row_above_exclusion (tiling (lapIter t Parity.blank)) axisEdge a ha hc 2 (by decide) (by decide)).1
      (by unfold WestOK; omega) fun g => ho ((onGamma_cross _ ⟨(1,0),Side.east⟩).mp g)
    exact fun g => k ((onGamma_cross _ ⟨(1,1),Side.east⟩).mpr g)

/-- In the other block the north side of V is paired with its outward side. -/
private theorem V_other (b : Rotor) :
    (Tile.ofRotor (oddColour (cellV18 b)) (otherBlock b)).mate Side.north = pairSide b := by cases b <;> decide

private theorem rotor_cases (b r : Rotor) : r = b ∨ r = otherBlock b := by cases b <;> cases r <;> decide

/-- **Transfer of the parity.** If the lap at t uses the south side of X and the north side of V, and the symbol of X has the
parity of t, then so has the symbol of V: the counter of the side shared by X and V is even. -/
private theorem parity_V (t : Nat) (b : Rotor) (hs : OnGamma (lapIter t Parity.blank) ⟨pairCell b,Side.south⟩)
    (hn : OnGamma (lapIter t Parity.blank) ⟨cellV18 b,Side.north⟩)
    (hx : (lapIter t Parity.blank (pairCell b)).val % 2 = t % 2) :
    (lapIter t Parity.blank (cellV18 b)).val % 2 = t % 2 := by
  obtain ⟨i, -, eX, eV⟩ := pair_column b
  rw [eX] at hs hx
  rw [eV] at hn ⊢
  have cs := countAt_mod_two_on_gamma t _ hs
  have cn := countAt_mod_two_on_gamma t _ hn
  have shared : countersIter t Parity.blank zeroCounters ⟨(i,0),Side.north⟩ =
    countersIter t Parity.blank zeroCounters ⟨(i,1),Side.south⟩ := blank_counters_north_eq_south t i 0
  have tX := blankVisitTotal_eq_north_add_south t (i,0)
  have tV := blankVisitTotal_eq_north_add_south t (i,1)
  rw [countAt_eq] at cs cn
  rw [blank_symbol_val_eq_visitTotal_mod_four] at hx ⊢
  omega

private theorem exceptional_of_data {u v p : Nat} {b : Rotor} (h18 : v = u + 18) (hc : CommonClock18 u v b p) {E : Nat}
    {slots : List Nat} (ht : F1Table18 E slots) (hx : XData u p b E slots)
    (hp : (lapIter (lap18 u p E) Parity.blank (pairCell b)).val % 2 = E % 2) : F1Exceptional18 u p b E := by
  have hE : E < 18 ∧ E ∉ slots := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨d1, d2, d3, -⟩ := hx E hE.1
  have hs := (d3.mpr rfl).1
  have ep : lap18 u p E % 2 = E % 2 := ((lap18_window u v p h18 hc.1 hc.2.1 hc.2.2.1).2.1 E hE.1).2.2
  have hout := outward_V _ b hs d1
  have hsouth : ¬ OnGamma (lapIter (lap18 u p E) Parity.blank) ⟨cellV18 b,Side.south⟩ :=
    fun g => hE.2 (d2.mp ((south_V _ b).mp g))
  refine ⟨hout, ?_⟩
  rcases visitCount_cases (lapIter (lap18 u p E) Parity.blank) (cellV18 b) with z | z | z
  · exact Or.inl z
  · have hn := (north_or_south _ _ z).resolve_right hsouth
    have e : ind (lap18 u p E) 0 ⟨cellV18 b,pairSide b⟩ + ind (lap18 u p E) 0 ⟨cellV18 b,(pairSide b).opposite⟩ =
      visitCount (lapIter (lap18 u p E) Parity.blank) (cellV18 b) := ind_opp _ 0 _ _
    have o := (ind_zero_iff (lap18 u p E) 0 _).mpr hout
    refine Or.inr ⟨z, hn, (ind_one_iff (lap18 u p E) 0 _).mp (by omega), ?_, ?_⟩
    · refine (rotor_cases b _).resolve_right fun r => hout ?_
      have k := (onGamma_mate (lapIter (lap18 u p E) Parity.blank) (cellV18 b) Side.north).mpr hn
      rw [tiling_apply, r, V_other] at k
      exact k
    · exact (parity_V _ b hs hn (hp.trans ep.symm)).trans ep
  · exact absurd ((visitCount_two_iff _ _).mp z _) hout

/-- **The exceptional lap.** For any E with the links of `F1LinksAt`. The offset E is the only one with a south use of X
outside its loop, so it is the one of the table of `ZeroOut18`. -/
theorem f1_exceptional_parity (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p)
    (E : Nat) (slots : List Nat) (hl : F1LinksAt u p b E slots) :
    F1Exceptional18 u p b E := by
  have _ := huv  -- this premise and the next are not needed here
  have _ := hb
  obtain ⟨E', slots', ht, hx, hp⟩ := x_data u v hu hv h18 h b p hc hz
  have hE' : E' < 18 := by
    rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have e : E' = E := (hl.2 E' hE').2.2.2.2.2.1.mp ((hx E' hE').2.2.1.mpr rfl)
  rw [← e]
  exact exceptional_of_data h18 hc ht hx hp

/-- **The links and the exceptional lap**, with the same E and `slots`. -/
theorem f1_links_and_exception (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h18 : v = u + 18) (h : BlankReturnDataEq u v)
    (b : Rotor) (p : Nat) (hb : Heavy18 u v b) (hc : CommonClock18 u v b p)
    (hz : ZeroOut18 u b p) :
    ∃ E slots, F1LinksAt u p b E slots ∧ F1Exceptional18 u p b E := by
  obtain ⟨E, slots, hl⟩ := f1_row_one_links u v hu hv huv h18 h b p hb hc hz
  exact ⟨E, slots, hl, f1_exceptional_parity u v hu hv huv h18 h b p hb hc hz E slots hl⟩

end TurmiteLean.Highways.PlateauEighteenLap
