import TurmiteLean.Highways.PlateauTopRightCell.FirstContact

/-!
# The south side of a prescribed top-right footprint cell carries label difference 1 (new module)

New in the M2 milestone of 2026-12-06. It formalises the premise P★ of step 0 of section 5 of
`docs/m2_lower_row_separation_equality_case_report.md`, δ q★ = 1 for q★ = ⟨c★, Side.south⟩, which that report left
as a paper premise of its shared-curve corollary. It changes no existing module, definition or theorem statement. It
imports `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` only; every other declaration it uses is reached
through that import.

**Setting.** For return indices `u` and `v` of the blank start write t(r) for
`returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`; F for `walkFootprint Parity.blank (t u) (t v)`,
the HALF-OPEN walk footprint, the head cells of the actual walk at the times t u, …, t v − 1; T_u for
`tiling (lapIter u Parity.blank)`, the tiling of the stage field at `u`; δ for `labelDifference u v`, the sum of the
actual history labels `historyParity Parity.blank blank_blockAligned u` and `historyParity Parity.blank
blank_blockAligned v` (each the parity of the actual crossing counter at its return time); and M for
`returnMask u v`, the toggle mask `changeMask δ`. A cell `c` is top-right in F when `c ∈ F`, `d.2 ≤ c.2` for every
`d ∈ F` (the row maximum) and `d.1 ≤ c.1` for every `d ∈ F` with `d.2 = c.2` (the column maximum on that row).

**What is proved.** `topRight_cell_south_support_side`: if `u % 2 = 1`, `v % 2 = 1`, `u < v` and
`BlankReturnDataEq u v`, then for every cell `c` that is top-right in F, `labelDifference u v ⟨c, Side.south⟩ = 1`.
The cell `c` is PRESCRIBED: it is bound with its top-right hypothesis, and the value is proved at the literal side
`Side.south` of that cell.

**Hypotheses.** Exactly `u % 2 = 1`, `v % 2 = 1`, `u < v`, `BlankReturnDataEq u v` and the top-right conjunction for
`c`. There is no offset ρ, no `FirstSinglePass`, no gap equality, no lower bound on ρ, no hypothesis on the two-step
slide in either direction (neither `BlankReturnDataEq (u + 2) (v + 2)` nor its negation), and no departure, mask or
arc hypothesis: the single departure, the mask membership and the arc facts are derived.

**How (the commission's route, in its order).**
(a1) `topRight_cell_one_departure`: `firstSinglePass_exists` provides a least single-pass offset τ (obtained inside
the proof, not assumed); `topRight_cell_ne_first_contact` at τ provides a top-right cell of F with one departure in
[t u, t v); `topRight_cell_unique` identifies that cell with the prescribed `c` (the row maxima in both directions,
then the column maxima on the common row). So `departureCount Parity.blank (t u) (t v - t u) c = 1`.
(a2) `one_departure_mem_returnMask`: `W_symbols_interval` and `W_returnTime_symbols` turn the one departure into
`lapIter v Parity.blank c = lapIter u Parity.blank c + increment 1`, a changed symbol (`symbol_add_increment_ne`);
`field_eq_toggle` and `toggleOn_of_not` keep every symbol off M, so `c` lies in M.
(a3) `north_neighbour_absent` and `east_neighbour_absent`: the row maximum excludes the north neighbour of `c` from F
(`neighbour_north_coords`), the column maximum its east neighbour (`neighbour_east_coords`).
`blank_return_cells_eq`: the head cells at t u and at t v are both (0, 0) (`atOrigin_W_returnTime`).
`closing_move_end_mem`, THE CLOSING MOVE: the last move of the interval, at the time t v − 1, ends at the head cell at
the time t v, which lies outside the half-open list of times; `succ_mem_walkFootprint`, given the common return cell,
places it in F. `move_endpoints_mem`: both endpoints of every move at a time n of [t u, t v) lie in F
(`cell_mem_walkFootprint`; for n = t v − 1 the end cell is that of the closing move). `no_move_crosses`: a move at
such a time crosses the edge of ⟨c, s⟩ (`crossesAt`) only from `c` through `s` or from the neighbour of `c` through
`s` (`cross`, `cross_involutive`), so that neighbour is an endpoint of the move; when it is not in F, no move of the
interval crosses the edge.
(a4) `countP_range_add_of_false` and `counters_eq_of_no_crossing`: by `W_counters_eq_moves` the actual counter of a
half-edge at a time n counts the crossing moves at the times 0, …, n − 1, so with no crossing move in [t u, t v) the
counters at t v and at t u are equal. `labelDifference_zero_of_counters_eq`: equal counters give equal history
labels, and δ = h + h = 0 (`parity_double`). `labelDifference_zero_of_absent` assembles (a3) and (a4); it gives
`labelDifference u v ⟨c, Side.north⟩ = 0` and `labelDifference u v ⟨c, Side.east⟩ = 0`.
(a5) δ is an admissible change of the stage field at `u` (`labelDifference_admissible`), so it is constant along the
arcs of T_u (`AdmissibleChange.arc_constant`, through `arcEntry_value`). `north_east_paired`: if north and east lay
on different arcs of the tile of `c` in T_u, `arcEntry_pair` would make their entry representatives the two entry
sides of `c`, both with δ = 0, against `c ∈ M`; so the tile pairs north with east. `south_side_one`: south then lies
on the other arc, the south–west arc; by `arcEntry_pair` the entry sides of the two arcs carry δ at north and δ at
south, which differ because `c ∈ M`; δ is 0 at north, so `labelDifference u v ⟨c, Side.south⟩ = 1` (the parity
table `parity_eq_one_of_ne`, with `parity_one_ne_zero`).

**Inherited, not reproved.** `topRight_cell_ne_first_contact` (`PlateauTopRightCell.FirstContact`);
`firstSinglePass_exists` (`Contact`); `parity_eq_one_of_ne` and `parity_one_ne_zero` (`Bounds`); `departureCount`,
`W_symbols_interval` and `countP_range_succ` (`IntervalVisits`); `walkFootprint`, `cell_mem_walkFootprint`,
`succ_mem_walkFootprint` and `symbol_add_increment_ne` (`NonRepetition`); `neighbour_north_coords` and
`neighbour_east_coords` (`ExtremalCell`); `W`, `emptyVisited`, `zeroCounters`, `blank`, `blank_blockAligned`,
`BlockAligned.finiteRotorSupport`, `returnTime`, `W_returnTime_symbols` and `atOrigin_W_returnTime` (`Returns`);
`returnTime_lt_of_lt` (`BoundedReturns`); `crossesAt` and `W_counters_eq_moves` (`History`);
`exitSide` and `initial` (`Walker`); `historyParity` (`DecisionDomains`); `BlankReturnDataEq` (`ReturnDataBridge`);
`labelDifference`, `returnMask`, `labelDifference_admissible` and `field_eq_toggle` (plateau-separation shadow
module); `AdmissibleChange` with its field `arc_constant`, and `changeMask` (`AdmissibleChange`); `toggleOn` and
`toggleOn_of_not` (`ComponentToggle`); `parity_double` (`Propagation`); `increment`, `tiling`, `entryPair`, `arcEntry`,
`arcEntry_mem` and `arcEntry_pair` (`Symbols`); `lapIter` (`Transport`); `oddColour` and `Tile.mate`
(`TruchetTiles`); `neighbour`, `cross` and `cross_involutive` (`Lattice`).

**The theorem is CONDITIONAL** on its hypotheses. This module does not assert that a pair of returns with these
hypotheses exists, nor that none exists. Every helper is private.

**Still open, and outside this module.** Nothing here states anything about a first-contact cell, a shared curve, a
lap after u + ρ, a prescribed upper contact, the general same-side case, base anchors, terminal pairs or
reachability; the shared-curve corollary of the equality case is not formalised in this module. Offsets are added to
the variable indices only; no stage is evaluated at a concrete index.
-/

namespace TurmiteLean.Highways.PlateauSouthSupportSide
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Step (a1): two top-right cells of one list are equal (row maxima both ways, then column maxima on that row). -/
private theorem topRight_cell_unique (L : List Cell) (c c' : Cell)
    (hc : c ∈ L ∧ (∀ d ∈ L, d.2 ≤ c.2) ∧ (∀ d ∈ L, d.2 = c.2 → d.1 ≤ c.1))
    (hc' : c' ∈ L ∧ (∀ d ∈ L, d.2 ≤ c'.2) ∧ (∀ d ∈ L, d.2 = c'.2 → d.1 ≤ c'.1)) : c' = c := by
  have r₁ : c'.2 ≤ c.2 := hc.2.1 c' hc'.1
  have r₂ : c.2 ≤ c'.2 := hc'.2.1 c hc.1
  have hrow : c'.2 = c.2 := by omega
  have k₁ : c'.1 ≤ c.1 := hc.2.2 c' hc'.1 hrow
  have k₂ : c.1 ≤ c'.1 := hc'.2.2 c hc.1 hrow.symm
  have hcol : c'.1 = c.1 := by omega
  exact Prod.ext hcol hrow

/-- Step (a1): the prescribed top-right cell is departed from exactly once at the times t u, …, t v − 1. -/
private theorem topRight_cell_one_departure (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) c = 1 := by
  obtain ⟨τ, hτ, -⟩ := firstSinglePass_exists u v hu hv huv h
  obtain ⟨c', hc', hone, -⟩ := PlateauTopRightCell.topRight_cell_ne_first_contact u v τ hu hv huv h hτ
  rw [← topRight_cell_unique _ c c' hc hc']
  exact hone

/-- Step (a2): a cell departed from exactly once at the times t u, …, t v − 1 lies in the return mask. -/
private theorem one_departure_mem_returnMask (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (x : Cell)
    (hx : departureCount Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) x = 1) :
    returnMask u v x := by
  have hlt : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  have hs := W_symbols_interval Parity.blank
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
    (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) x
  change (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u +
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u))).symbols x =
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).symbols x +
      increment (departureCount Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
          returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) x) at hs
  rw [hx, Nat.add_sub_of_le (Nat.le_of_lt hlt), W_returnTime_symbols Parity.blank blank_blockAligned v,
    W_returnTime_symbols Parity.blank blank_blockAligned u] at hs
  apply Classical.byContradiction
  intro hm
  have ht := congrFun (field_eq_toggle u v hu hv h) x
  rw [toggleOn_of_not _ hm, hs] at ht
  exact (symbol_add_increment_ne (lapIter u Parity.blank x)).1 ht

/-- Step (a3): the row maximum excludes the north neighbour of a top-right cell from the list. -/
private theorem north_neighbour_absent (L : List Cell) (c : Cell) (hrow : ∀ d ∈ L, d.2 ≤ c.2) :
    neighbour c Side.north ∉ L := by
  intro hn
  have h₁ := hrow (neighbour c Side.north) hn
  obtain ⟨-, h₂⟩ := neighbour_north_coords c
  omega

/-- Step (a3): the column maximum excludes the east neighbour of a top-right cell from the list. -/
private theorem east_neighbour_absent (L : List Cell) (c : Cell) (hcol : ∀ d ∈ L, d.2 = c.2 → d.1 ≤ c.1) :
    neighbour c Side.east ∉ L := by
  intro hn
  obtain ⟨h₁, h₂⟩ := neighbour_east_coords c
  have h₃ := hcol (neighbour c Side.east) hn h₂
  omega

/-- The common return cell: the head cells at the times t u and t v are both (0, 0). -/
private theorem blank_return_cells_eq (u v : Nat) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).cell =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).cell :=
  (atOrigin_W_returnTime Parity.blank blank_blockAligned u).1.trans
    (atOrigin_W_returnTime Parity.blank blank_blockAligned v).1.symm

/-- THE CLOSING MOVE: the move at the last time t v − 1 ends at the head cell at t v, the common return cell, in F. -/
private theorem closing_move_end_mem (u v : Nat) (huv : u < v) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v - 1 + 1)).cell ∈
      walkFootprint Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) := by
  have hlt : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  exact succ_mem_walkFootprint Parity.blank _ _ _ (blank_return_cells_eq u v) (by omega) (by omega)

/-- Step (a3): both endpoints of every move at a time of [t u, t v) lie in F (the closing move at n = t v − 1). -/
private theorem move_endpoints_mem (u v : Nat) (huv : u < v) (n : Nat)
    (h₁ : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ n)
    (h₂ : n < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) :
    (W Parity.blank n).cell ∈ walkFootprint Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
      (W Parity.blank (n + 1)).cell ∈ walkFootprint Parity.blank
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
        (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) := by
  refine ⟨cell_mem_walkFootprint Parity.blank _ _ n h₁ h₂, ?_⟩
  rcases Nat.lt_or_ge (n + 1) (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) with hlt | hge
  · exact cell_mem_walkFootprint Parity.blank _ _ (n + 1) (Nat.le_succ_of_le h₁) hlt
  · have e : n = returnTime Parity.blank blank_blockAligned.finiteRotorSupport v - 1 := by omega
    rw [e]
    exact closing_move_end_mem u v huv

/-- Step (a3): no move at a time of [t u, t v) crosses the edge of ⟨c, s⟩ if the neighbour through s is not in F. -/
private theorem no_move_crosses (u v : Nat) (huv : u < v) (c : Cell) (s : Side)
    (hs : neighbour c s ∉ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    ∀ k, returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ k →
      k < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v →
      ¬ crossesAt (initial Parity.blank emptyVisited zeroCounters) k ⟨c, s⟩ := by
  intro k h₁ h₂ hk
  have hk' : (⟨c, s⟩ : LatticeHalfEdge) = ⟨(W Parity.blank k).cell, exitSide (W Parity.blank k)⟩ ∨
      (⟨c, s⟩ : LatticeHalfEdge) = cross ⟨(W Parity.blank k).cell, exitSide (W Parity.blank k)⟩ := hk
  obtain ⟨hmem₀, hmem₁⟩ := move_endpoints_mem u v huv k h₁ h₂
  apply hs
  rcases hk' with e | e
  · have hcell : c = (W Parity.blank k).cell := congrArg HalfEdge.cell e
    have hside : s = exitSide (W Parity.blank k) := congrArg HalfEdge.side e
    have hnext : (W Parity.blank (k + 1)).cell =
        neighbour (W Parity.blank k).cell (exitSide (W Parity.blank k)) := rfl
    rw [hcell, hside, ← hnext]
    exact hmem₁
  · have e₂ : cross ⟨c, s⟩ = ⟨(W Parity.blank k).cell, exitSide (W Parity.blank k)⟩ := by
      rw [e, cross_involutive]
    have hcell : neighbour c s = (W Parity.blank k).cell := congrArg HalfEdge.cell e₂
    rw [hcell]
    exact hmem₀

/-- Step (a4): a Boolean predicate false at every time of [a, a + n) adds nothing to its count over `List.range`. -/
private theorem countP_range_add_of_false (f : Nat → Bool) (a : Nat) :
    ∀ n, (∀ k, a ≤ k → k < a + n → f k = false) →
      (List.range (a + n)).countP f = (List.range a).countP f := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Nat.add_zero]
  | succ n ih =>
    intro hf
    have e : a + (n + 1) = a + n + 1 := (Nat.add_assoc a n 1).symm
    have hfalse : f (a + n) = false := hf (a + n) (Nat.le_add_right a n) (by omega)
    have hp : ¬ (f (a + n) = true) := fun ht => Bool.noConfusion (hfalse.symm.trans ht)
    rw [e, countP_range_succ, ite_eq_right hp, Nat.add_zero]
    exact ih (fun k h₁ h₂ => hf k h₁ (by omega))

open Classical in
/-- Step (a4): with no crossing move in [t u, t v), the actual counter of p is the same at t v as at t u. -/
private theorem counters_eq_of_no_crossing (u v : Nat) (huv : u < v) (p : LatticeHalfEdge)
    (hno : ∀ k, returnTime Parity.blank blank_blockAligned.finiteRotorSupport u ≤ k →
      k < returnTime Parity.blank blank_blockAligned.finiteRotorSupport v →
      ¬ crossesAt (initial Parity.blank emptyVisited zeroCounters) k p) :
    (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).counters p =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters p := by
  have hlt : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u <
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport huv
  have e : returnTime Parity.blank blank_blockAligned.finiteRotorSupport u +
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v -
        returnTime Parity.blank blank_blockAligned.finiteRotorSupport u) =
      returnTime Parity.blank blank_blockAligned.finiteRotorSupport v :=
    Nat.add_sub_of_le (Nat.le_of_lt hlt)
  rw [W_counters_eq_moves, W_counters_eq_moves, ← e]
  apply countP_range_add_of_false
  intro k h₁ h₂
  exact decide_eq_false (hno k h₁ (by omega))

/-- Step (a4): equal actual counters of p at t v and at t u give equal history labels, so δ p = 0. -/
private theorem labelDifference_zero_of_counters_eq (u v : Nat) (p : LatticeHalfEdge)
    (hcnt : (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).counters p =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters p) :
    labelDifference u v p = 0 := by
  have hh : historyParity Parity.blank blank_blockAligned v p =
      historyParity Parity.blank blank_blockAligned u p := by
    apply Fin.ext
    show (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)).counters p % 2 =
      (W Parity.blank (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)).counters p % 2
    rw [hcnt]
  show historyParity Parity.blank blank_blockAligned u p + historyParity Parity.blank blank_blockAligned v p = 0
  rw [hh]
  exact parity_double _

/-- Steps (a3) and (a4): δ vanishes at a side of `c` whose neighbour through that side is not in F. -/
private theorem labelDifference_zero_of_absent (u v : Nat) (huv : u < v) (c : Cell) (s : Side)
    (hs : neighbour c s ∉ walkFootprint Parity.blank
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
      (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v)) :
    labelDifference u v ⟨c, s⟩ = 0 :=
  labelDifference_zero_of_counters_eq u v ⟨c, s⟩
    (counters_eq_of_no_crossing u v huv ⟨c, s⟩ (no_move_crosses u v huv c s hs))

/-- Step (a5): an admissible δ takes the same value at a side and at the entry side of that side's arc. -/
private theorem arcEntry_value {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (s : Side) : δ ⟨x, arcEntry (oddColour x) (tiling σ x) s⟩ = δ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with e | e
  · rw [e]
  · rw [e]
    exact hδ.arc_constant ⟨x, s⟩

/-- Step (a5): on a mask cell of an admissible δ with δ = 0 at north and at east, the tile pairs north with east. -/
private theorem north_east_paired {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (hm : changeMask δ x) (hN : δ ⟨x, Side.north⟩ = 0) (hE : δ ⟨x, Side.east⟩ = 0) :
    (tiling σ x).mate Side.north = Side.east := by
  have hm₂ : δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩ := hm
  apply Classical.byContradiction
  intro hne
  have hu : Side.east ≠ Side.north := by decide
  have hm' : Side.east ≠ (tiling σ x).mate Side.north := fun e => hne e.symm
  have aN := arcEntry_value hδ x Side.north
  have aE := arcEntry_value hδ x Side.east
  apply hm₂
  rcases arcEntry_pair (oddColour x) (tiling σ x) Side.north Side.east hu hm' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁] at aN
    rw [e₂] at aE
    rw [aN, aE, hN, hE]
  · rw [e₁] at aN
    rw [e₂] at aE
    rw [aN, aE, hN, hE]

/-- Step (a5): on such a cell with north paired to east, δ is 1 at the literal south side (the south–west arc). -/
private theorem south_side_one {σ : SymbolField} {V : Cell → Bool} {δ : Labels} (hδ : AdmissibleChange σ V δ)
    (x : Cell) (hm : changeMask δ x) (hN : δ ⟨x, Side.north⟩ = 0)
    (hpair : (tiling σ x).mate Side.north = Side.east) : δ ⟨x, Side.south⟩ = 1 := by
  have hm₂ : δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩ := hm
  have hu : Side.south ≠ Side.north := by decide
  have hm' : Side.south ≠ (tiling σ x).mate Side.north := by
    rw [hpair]
    decide
  have aN := arcEntry_value hδ x Side.north
  have aS := arcEntry_value hδ x Side.south
  have hne : δ ⟨x, Side.north⟩ ≠ δ ⟨x, Side.south⟩ := by
    rcases arcEntry_pair (oddColour x) (tiling σ x) Side.north Side.south hu hm' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁] at aN
      rw [e₂] at aS
      rw [← aN, ← aS]
      exact hm₂
    · rw [e₁] at aN
      rw [e₂] at aS
      rw [← aN, ← aS]
      exact fun e => hm₂ e.symm
  rw [hN] at hne
  rcases parity_eq_one_of_ne _ _ hne with e | e
  · exact absurd e.symm parity_one_ne_zero
  · exact e

/-- **The south side of a prescribed top-right footprint cell carries label difference 1.** For odd return indices
`u < v` of the blank start with equal return data, let `c` be a top-right cell of the half-open walk footprint of the
times t u, …, t v − 1, where t r is `returnTime Parity.blank blank_blockAligned.finiteRotorSupport r`. Then the label
difference `labelDifference u v` (the sum of the actual history labels at the returns `u` and `v`) is 1 at the south
side of `c`. No offset ρ, no first-single-pass or gap hypothesis and no hypothesis on the two-step slide is assumed;
the single departure of `c`, its membership of the return mask and the pairing of its sides are derived. -/
theorem topRight_cell_south_support_side (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)
    (h : BlankReturnDataEq u v) (c : Cell)
    (hc : c ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport u)
            (returnTime Parity.blank blank_blockAligned.finiteRotorSupport v), d.2 = c.2 → d.1 ≤ c.1)) :
    labelDifference u v ⟨c, Side.south⟩ = 1 := by
  -- (a1) the single departure of the prescribed cell at the times t u, …, t v − 1
  have hdep := topRight_cell_one_departure u v hu hv huv h c hc
  -- (a2) mask membership
  have hmask : returnMask u v c := one_departure_mem_returnMask u v hu hv huv h c hdep
  -- (a3) the two outside neighbours
  have hN := north_neighbour_absent _ c hc.2.1
  have hE := east_neighbour_absent _ c hc.2.2
  -- (a3) and (a4) no move of the interval crosses the north or the east side, so δ = 0 there
  have hN₀ := labelDifference_zero_of_absent u v huv c Side.north hN
  have hE₀ := labelDifference_zero_of_absent u v huv c Side.east hE
  -- (a5) the two zero sides are paired in T_u, and the south–west arc carries δ = 1
  have hδ := labelDifference_admissible u v hu hv h
  have hpair := north_east_paired hδ c hmask hN₀ hE₀
  exact south_side_one hδ c hmask hN₀ hpair

#print axioms topRight_cell_south_support_side

end TurmiteLean.Highways.PlateauSouthSupportSide
