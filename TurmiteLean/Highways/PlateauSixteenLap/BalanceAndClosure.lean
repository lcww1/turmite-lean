import TurmiteLean.Highways.PlateauFourteenLap.GeneralOmission

/-!
# Block balance at a cell and closed loops of eight ports

Neither ingredient assumes a fixed separation or BlankReturnDataEq. Block balance uses the endpoint rotor equality at the chosen cell.

**Part I: what is counted.** The window is [u, v), so the lap at v is not counted, and rotors are read before each lap.
`blockUnits u v x b` is the number of visits to the cell x on those laps of the window that start with the rotor b at x.
A single visit gives one unit and a double visit two: `blockVisit` counts every such lap with a visit once, and
`blockDouble` adds the second unit of a double visit.

* `block_units_split`: the units are the single visits plus twice the double visits, for all u and v.
* `block_balance`: if u ≤ v and the rotor of x at v is that at u, the units of the two blocks differ by at most one.

Besides u ≤ v, the equality of the two rotors is the only hypothesis. The symbols at u and v may differ, the laps u and v
may have any parity, u = v is allowed, and x is any cell, on a return mask or off it. The bound one is not improved to an
equality of the two totals.

**Part II: what is excluded.** A *port* is a half-edge: a cell together with one of its four sides. A cell has four ports,
paired by its tile into two arcs. The square with indices (i, j) consists of the four cells (i, j), (i+1, j), (i+1, j+1)
and (i, j+1); (i, j) is its bottom left cell. `squarePorts i j` lists the eight ports of these cells on the four edges that
meet at the common corner, two at each cell, and `SquareLoop T i j` says that each of the four tiles pairs its two.

* `closed_ports_iff`: a set of ports closed under `cross` and under the tile pairing is a union of components.
* `square_ports_closed`, `square_component_iff`: under `SquareLoop` the eight ports are exactly one component. This holds
  for an arbitrary configuration and arbitrary integers i, j; nothing is assumed about any other tile.
* `square_above_exclusion`: if moreover 0 ≤ j, none of the eight ports is on Γ, for every symbol field. The condition on j
  keeps the axis port, the south port of the origin, off the list. At j = 0 the origin may be a lower cell, but then only
  its north port and one horizontal port are listed. At j = -1 the conclusion fails whenever a reflected loop is present.
* `west_loop_ports_iff`, `east_loop_ports_iff`: for the blank history, `WestLoopAt t` and `EastLoopAt t` make Γ equal to
  the eight ports of the square (-1, -1), respectively (0, -1). Reflection of the blank laps supplies the two lower tiles.
* `reflected_loop_above_zero`: on such a lap no cell with positive second coordinate is visited.

**Scope.** The exclusion concerns the eight ports and not the four cells: the other arc of any of these cells may be on Γ.
It is not shown that any square loop or reflected loop occurs. No separation is excluded and no stage is evaluated.

**Route.** The potential 0, 1, 2, 1 of the symbols 0, 1, 2, 3 rises by the visit count in the block `left` and falls by it
in the block `right`, because a double visit starts at an even symbol. Summing the changes over the window relates the two
totals. Within one block the potential varies by at most one. For the squares, connectedness is transported along paths
in both directions.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open TurmiteLean.Parity PlateauSixLap PlateauTenLap PlateauTwelveLap PlateauFourteenLap

/-! ## Visits in a block -/

/-- The visits to x on the laps of [u, v) that start with the rotor b at x; a double visit gives two units. -/
noncomputable def blockUnits (u v : Nat) (x : Cell) (b : Rotor) : Nat :=
  lapTally u (blockVisit x b) (v-u) + lapTally u (blockDouble x b) (v-u)

/-- **Units.** The units of a block are its single visits and twice its double visits. -/
theorem block_units_split (u v : Nat) (x : Cell) (b : Rotor) :
    blockUnits u v x b =
      lapTally u (blockSingle x b) (v-u) + 2 * lapTally u (blockDouble x b) (v-u) := by
  have h := blockVisit_tally_split u (v-u) x b
  unfold blockUnits
  omega

/-- The potential 0, 1, 2, 1 at the symbols 0, 1, 2, 3. -/
private def pot (a : Symbol) : Nat := if a = 0 then 0 else if a = 2 then 2 else 1

private theorem pot_table : ∀ (a : Symbol) (m : Fin 3), (m.val = 2 → parity a = 0) →
    (rotorOf a = .left ∧ pot (a + increment m.val) = pot a + m.val) ∨
    (rotorOf a = .right ∧ pot (a + increment m.val) + m.val = pot a) := by decide

/-- Within one block the potential varies by at most one. -/
private theorem pot_close : ∀ a b : Symbol, rotorOf a = rotorOf b → pot a ≤ pot b + 1 ∧ pot b ≤ pot a + 1 := by decide

/-- One lap raises the potential of a cell by its visit count at the rotor `left` and lowers it at `right`. -/
private theorem pot_step (u k : Nat) (x : Cell) :
    (rotorOf (lapIter (u+k) Parity.blank x) = .left ∧
      pot (lapIter (u+(k+1)) Parity.blank x) = pot (lapIter (u+k) Parity.blank x) + vis u k x) ∨
    (rotorOf (lapIter (u+k) Parity.blank x) = .right ∧
      pot (lapIter (u+(k+1)) Parity.blank x) + vis u k x = pot (lapIter (u+k) Parity.blank x)) := by
  rw [symbol_step]
  exact pot_table _ ⟨vis u k x, Nat.lt_succ_of_le (visitCount_le_two _ x)⟩
    (stageH1 Parity.blank blank_blockAligned (u+k) x)

open Classical in
/-- The contribution of the lap at u + k to a tally. -/
private noncomputable def slot (u k : Nat) (P : Nat → Prop) : Nat := if P (u+k) then 1 else 0

private theorem tally_succ (u : Nat) (P : Nat → Prop) (n : Nat) :
    lapTally u P (n+1) = lapTally u P n + slot u n P := rfl

private theorem slot_one {u k : Nat} {P : Nat → Prop} (h : P (u+k)) : slot u k P = 1 := ite_eq_left h

private theorem slot_zero {u k : Nat} {P : Nat → Prop} (h : ¬ P (u+k)) : slot u k P = 0 := ite_eq_right h

/-- At the rotor b the units of one lap are its visits. -/
private theorem units_in {u k : Nat} {x : Cell} {b : Rotor} (h : rotorOf (lapIter (u+k) Parity.blank x) = b) :
    slot u k (blockVisit x b) + slot u k (blockDouble x b) = vis u k x := by
  have hle : vis u k x ≤ 2 := visitCount_le_two _ x
  rcases (show vis u k x = 0 ∨ vis u k x = 1 ∨ vis u k x = 2 by omega) with e | e | e
  · rw [e, slot_zero fun g => Nat.ne_of_gt g.2 e, slot_zero fun g => by have := e.symm.trans g.2; omega]
  · rw [e, slot_one ⟨h, Nat.lt_of_lt_of_eq Nat.zero_lt_one e.symm⟩,
      slot_zero fun g => by have := e.symm.trans g.2; omega]
  · rw [e, slot_one ⟨h, Nat.lt_of_lt_of_eq Nat.zero_lt_two e.symm⟩, slot_one ⟨h, e⟩]

/-- At the other rotor a lap has no units. -/
private theorem units_out {u k : Nat} {x : Cell} {b : Rotor} (h : rotorOf (lapIter (u+k) Parity.blank x) ≠ b) :
    slot u k (blockVisit x b) + slot u k (blockDouble x b) = 0 := by
  rw [slot_zero fun g => h g.1, slot_zero fun g => h g.1]

/-- The units of the two blocks over the laps u, …, u + n - 1 and the potentials at the two ends. -/
private theorem units_sum (u : Nat) (x : Cell) : ∀ n,
    lapTally u (blockVisit x .left) n + lapTally u (blockDouble x .left) n + pot (lapIter u Parity.blank x) =
      lapTally u (blockVisit x .right) n + lapTally u (blockDouble x .right) n +
        pot (lapIter (u+n) Parity.blank x) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally_succ]
    rcases pot_step u n x with ⟨hr, hp⟩ | ⟨hr, hp⟩
    · have h1 := units_in hr
      have h2 := units_out (b := .right) (by rw [hr]; decide)
      omega
    · have h1 := units_in hr
      have h2 := units_out (b := .left) (by rw [hr]; decide)
      omega

/-- **Block balance.** If the rotor of x at v is that at u, the visits to x in the two blocks differ by at most one. -/
theorem block_balance (u v : Nat) (huv : u ≤ v) (x : Cell)
    (hr : rotorOf (lapIter v Parity.blank x) = rotorOf (lapIter u Parity.blank x)) :
    blockUnits u v x .left ≤ blockUnits u v x .right + 1 ∧
    blockUnits u v x .right ≤ blockUnits u v x .left + 1 := by
  have h := units_sum u x (v-u)
  rw [Nat.add_sub_cancel' huv] at h
  have hc := pot_close _ _ hr
  unfold blockUnits
  omega

/-! ## Closed sets of ports -/

/-- The eight ports of the square with bottom left cell (i, j) on the four edges at its central corner. -/
def squarePorts (i j : Int) : List LatticeHalfEdge :=
  [⟨(i,j),Side.north⟩, ⟨(i,j),Side.east⟩,
   ⟨(i+1,j),Side.west⟩, ⟨(i+1,j),Side.north⟩,
   ⟨(i+1,j+1),Side.south⟩, ⟨(i+1,j+1),Side.west⟩,
   ⟨(i,j+1),Side.east⟩, ⟨(i,j+1),Side.south⟩]

/-- Each of the four tiles of the square pairs its two sides at the central corner. -/
def SquareLoop (T : Configuration) (i j : Int) : Prop :=
  (T (i,j)).mate Side.north = Side.east ∧
  (T (i+1,j)).mate Side.north = Side.west ∧
  (T (i+1,j+1)).mate Side.south = Side.west ∧
  (T (i,j+1)).mate Side.south = Side.east

private theorem closed_forward (T : Configuration) (P : LatticeHalfEdge → Prop)
    (hc : ∀ r, P r → P (cross r)) (hi : ∀ r, P r → P (T.internal r))
    (p q : LatticeHalfEdge) (h : T.CurveConnected p q) (hp : P p) : P q := by
  induction h with
  | refl => exact hp
  | segment _ ih => exact hc _ ih
  | repairing _ ih => exact hi _ ih

/-- **Closed sets.** Membership in a set of ports closed under both matchings is constant on components. -/
theorem closed_ports_iff (T : Configuration) (P : LatticeHalfEdge → Prop)
    (hc : ∀ r, P r → P (cross r)) (hi : ∀ r, P r → P (T.internal r))
    (p q : LatticeHalfEdge) (h : T.CurveConnected p q) : P p ↔ P q :=
  ⟨closed_forward T P hc hi p q h, closed_forward T P hc hi q p (T.curve_equivalence.symm h)⟩

/-! ## The square -/

private theorem mem_square {i j : Int} {p : LatticeHalfEdge} : p ∈ squarePorts i j ↔
    p = ⟨(i,j),Side.north⟩ ∨ p = ⟨(i,j),Side.east⟩ ∨
    p = ⟨(i+1,j),Side.west⟩ ∨ p = ⟨(i+1,j),Side.north⟩ ∨
    p = ⟨(i+1,j+1),Side.south⟩ ∨ p = ⟨(i+1,j+1),Side.west⟩ ∨
    p = ⟨(i,j+1),Side.east⟩ ∨ p = ⟨(i,j+1),Side.south⟩ := by
  simp only [squarePorts, List.mem_cons, List.not_mem_nil, or_false]

private theorem mate_back {t : Tile} {s s' : Side} (h : t.mate s = s') : t.mate s' = s := by
  rw [← h, Tile.mate_involutive]

/-- The tile pairing at a port whose partner is known. -/
private theorem internal_eq (T : Configuration) {c : Cell} {s s' : Side} (h : (T c).mate s = s') :
    T.internal ⟨c,s⟩ = ⟨c,s'⟩ := congrArg (HalfEdge.mk c) h

private theorem cross_west (i j : Int) : cross ⟨(i+1,j),Side.west⟩ = ⟨(i,j),Side.east⟩ := by
  show (⟨(i+1-1,j),Side.east⟩ : LatticeHalfEdge) = _
  rw [Int.add_sub_cancel]

private theorem cross_south (i j : Int) : cross ⟨(i,j+1),Side.south⟩ = ⟨(i,j),Side.north⟩ := by
  show (⟨(i,j+1-1),Side.north⟩ : LatticeHalfEdge) = _
  rw [Int.add_sub_cancel]

private theorem cross_east (i j : Int) : cross ⟨(i,j),Side.east⟩ = ⟨(i+1,j),Side.west⟩ := rfl

private theorem cross_north (i j : Int) : cross ⟨(i,j),Side.north⟩ = ⟨(i,j+1),Side.south⟩ := rfl

/-- **Closure.** The eight ports of a square loop are closed under both matchings. -/
theorem square_ports_closed (T : Configuration) (i j : Int) (hs : SquareLoop T i j) :
    ∀ p, p ∈ squarePorts i j →
      cross p ∈ squarePorts i j ∧ T.internal p ∈ squarePorts i j := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  intro p hp
  rcases mem_square.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cross_north, internal_eq T h1]; simp [mem_square]
  · rw [cross_east, internal_eq T (mate_back h1)]; simp [mem_square]
  · rw [cross_west, internal_eq T (mate_back h2)]; simp [mem_square]
  · rw [cross_north, internal_eq T h2]; simp [mem_square]
  · rw [cross_south, internal_eq T h3]; simp [mem_square]
  · rw [cross_west, internal_eq T (mate_back h3)]; simp [mem_square]
  · rw [cross_east, internal_eq T (mate_back h4)]; simp [mem_square]
  · rw [cross_south, internal_eq T h4]; simp [mem_square]

private theorem step_cross {T : Configuration} {p q r : LatticeHalfEdge} (h : T.CurveConnected p q)
    (e : cross q = r) : T.CurveConnected p r := by
  subst e
  exact AlternatingGraph.Connected.segment h

private theorem step_internal {T : Configuration} {p q r : LatticeHalfEdge} (h : T.CurveConnected p q)
    (e : T.internal q = r) : T.CurveConnected p r := by
  subst e
  exact AlternatingGraph.Connected.repairing h

/-- One traversal of the loop reaches all eight ports from the north port of the bottom left cell. -/
private theorem square_reach (T : Configuration) (i j : Int) (hs : SquareLoop T i j) (q : LatticeHalfEdge)
    (hq : q ∈ squarePorts i j) : T.CurveConnected ⟨(i,j),Side.north⟩ q := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have c0 : T.CurveConnected ⟨(i,j),Side.north⟩ ⟨(i,j),Side.north⟩ := T.curve_equivalence.refl _
  have c1 := step_internal c0 (internal_eq T h1)
  have c2 := step_cross c1 (cross_east i j)
  have c3 := step_internal c2 (internal_eq T (mate_back h2))
  have c4 := step_cross c3 (cross_north (i+1) j)
  have c5 := step_internal c4 (internal_eq T h3)
  have c6 := step_cross c5 (cross_west i (j+1))
  have c7 := step_internal c6 (internal_eq T (mate_back h4))
  rcases mem_square.mp hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

/-- **The component.** The component of any of the eight ports of a square loop consists of exactly these ports. -/
theorem square_component_iff (T : Configuration) (i j : Int) (hs : SquareLoop T i j)
    (p : LatticeHalfEdge) (hp : p ∈ squarePorts i j) (q : LatticeHalfEdge) :
    T.CurveConnected p q ↔ q ∈ squarePorts i j := by
  constructor
  · intro h
    exact (closed_ports_iff T (· ∈ squarePorts i j) (fun r hr => (square_ports_closed T i j hs r hr).1)
      (fun r hr => (square_ports_closed T i j hs r hr).2) p q h).mp hp
  · intro hq
    exact T.curve_equivalence.trans (T.curve_equivalence.symm (square_reach T i j hs p hp))
      (square_reach T i j hs q hq)

/-- The south ports of the list belong to the upper row. -/
private theorem south_row {i j : Int} {p : LatticeHalfEdge} (hp : p ∈ squarePorts i j)
    (hs : p.side = Side.south) : p.cell.2 = j + 1 := by
  rcases mem_square.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | cases hs

private theorem port_row {i j : Int} {p : LatticeHalfEdge} (hp : p ∈ squarePorts i j) :
    p.cell.2 = j ∨ p.cell.2 = j + 1 := by
  rcases mem_square.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- **Exclusion.** No port of a square loop with lower row j ≥ 0 is on Γ. The other arcs of its cells may be. -/
theorem square_above_exclusion (σ : SymbolField) (i j : Int) (hj : 0 ≤ j)
    (hs : SquareLoop (tiling σ) i j) :
    ∀ p, p ∈ squarePorts i j → ¬ OnGamma σ p := by
  intro p hp hg
  have ha : axisEdge ∈ squarePorts i j :=
    (square_component_iff _ i j hs p hp axisEdge).mp ((tiling σ).curve_equivalence.symm hg)
  have h0 : (0 : Int) = j + 1 := south_row ha rfl
  omega

/-! ## The two reflected loops -/

/-- The tile below row zero is the switched tile of row zero. -/
private theorem below (t : Nat) (i : Int) :
    tiling (lapIter t Parity.blank) (i,-1) = (tiling (lapIter t Parity.blank) (i,0)).switch :=
  tiling_reflect (lapIter_reflect t _ blank_reflInvariant) (i,0)

private theorem switch_west : ∀ T : Tile, T.mate Side.south = Side.west → T.switch.mate Side.north = Side.west := by
  intro T; cases T <;> decide

private theorem switch_east : ∀ T : Tile, T.mate Side.south = Side.east → T.switch.mate Side.north = Side.east := by
  intro T; cases T <;> decide

private theorem west_square (t : Nat) (hw : WestLoopAt t) :
    SquareLoop (tiling (lapIter t Parity.blank)) (-1) (-1) := by
  have h1 := mate_back hw.2
  refine ⟨?_, ?_, hw.1, h1⟩
  · rw [below]; exact switch_east _ h1
  · show (tiling (lapIter t Parity.blank) (0,-1)).mate Side.north = Side.west
    rw [below]; exact switch_west _ hw.1

private theorem east_square (t : Nat) (he : EastLoopAt t) :
    SquareLoop (tiling (lapIter t Parity.blank)) 0 (-1) := by
  have h1 := mate_back he.2
  refine ⟨?_, ?_, h1, he.1⟩
  · rw [below]; exact switch_east _ he.1
  · show (tiling (lapIter t Parity.blank) (1,-1)).mate Side.north = Side.west
    rw [below]; exact switch_west _ h1

/-- **West loop.** With the west loop, Γ consists of the eight ports of the square with bottom left cell (-1, -1). -/
theorem west_loop_ports_iff (t : Nat) (hw : WestLoopAt t) (p : LatticeHalfEdge) :
    OnGamma (lapIter t Parity.blank) p ↔ p ∈ squarePorts (-1) (-1) :=
  square_component_iff _ (-1) (-1) (west_square t hw) axisEdge (by decide) p

/-- **East loop.** With the east loop, Γ consists of the eight ports of the square with bottom left cell (0, -1). -/
theorem east_loop_ports_iff (t : Nat) (he : EastLoopAt t) (p : LatticeHalfEdge) :
    OnGamma (lapIter t Parity.blank) p ↔ p ∈ squarePorts 0 (-1) :=
  square_component_iff _ 0 (-1) (east_square t he) axisEdge (by decide) p

/-- **Above row zero.** A lap with a reflected loop visits no cell with positive second coordinate. -/
theorem reflected_loop_above_zero (t : Nat) (hl : WestLoopAt t ∨ EastLoopAt t)
    (x : Cell) (hx : 1 ≤ x.2) : visitCount (lapIter t Parity.blank) x = 0 := by
  rw [visitCount_zero_iff]
  intro s hg
  have h : x.2 = -1 ∨ x.2 = -1 + 1 := by
    rcases hl with hw | he
    · exact port_row ((west_loop_ports_iff t hw _).mp hg)
    · exact port_row ((east_loop_ports_iff t he _).mp hg)
  omega

end TurmiteLean.Highways.PlateauSixteenLap
