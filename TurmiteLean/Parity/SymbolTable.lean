import TurmiteLean.Parity.BlankReplayState
import TurmiteLean.Parity.CurvePeriod

/-!
# Effective curve tracing, item 1: finite symbol data

Item 1 of the m6-curve-tracing commission (effective frozen-curve tracing and first-lap construction from finite
symbol data, producing the two origin-curve domains needed by C2).

* `SymbolTable`: a finite support-cover list `cover` and one symbol per listed cell, `entry`. The table is indexed by
  the member subtype `{x : Cell // x ∈ cover}` — the finite-indexed form of the reviewed `BlankReplayState` rows —
  enumerated by the explicit list `cover.attach` of length |cover| (`tableRows_enumeration`). The list need only
  cover the cells with a nonblank symbol: it may list cells whose symbol is blank, and it need not be the exact
  support.
* `tableSymbols F`: the symbol field the table denotes — the listed symbol on the cover and the blank start's symbol
  `blank x` everywhere else (`tableSymbols_of_mem`, `tableSymbols_of_not_mem`). Membership in the cover is decided by
  the reviewed structural `blankReplayMemDec` (a local instance here, as in every reviewed table lookup). Off the
  cover the decoded rotor is `left` (`tableSymbols_rotor_of_not_mem`); a nonblank decoded symbol, and a decoded
  rotor `right`, lie on the cover (`tableSymbols_mem_of_ne_blank`, `tableSymbols_mem_of_rotor_right`).
* Finite rotor support is PROVED from the representation, not accepted as an input:
  `tableSymbols_finiteRotorSupport` (the reviewed `finitePorts_mono` from the cover), hence a finite origin component
  (`tableSymbols_finiteOrigin`, by the reviewed `finiteOrigin_of_finiteRotorSupport`) and a finite curve component
  through every half-edge (`tableSymbols_componentFinite`, by the reviewed
  `component_finite_of_finiteRotorSupport`).
* `tableOfSnapshot st`: the adapter from a generated replay snapshot `st : BlankReplayState D`. It reads ONLY the
  snapshot's finite symbol table `st.symbols` (with its domain list `D` as the cover) — never the snapshot's time,
  head cell, heading, visited flags or crossing parities — and it decodes to the reviewed decoder
  `blankReplaySymbols st` (`tableOfSnapshot_symbols`, by `rfl`: the two decoders are the same table lookup).

The operational inputs of this layer are the cover and the entries. Nothing here refers to a curve, a return index, a
period, a record, an oracle or a history, and nothing is evaluated.
-/

namespace TurmiteLean.Parity

attribute [local instance high] blankReplayMemDec

/-- **Finite symbol data**: a support-cover list and one symbol per listed cell. The list need only cover the cells
with a nonblank symbol; it may contain blank-symbol cells and need not be the exact support. -/
structure SymbolTable where
  /-- The support cover: a finite cell list containing every cell whose symbol is not blank. -/
  cover : List Cell
  /-- The symbol of each listed cell. -/
  entry : {x : Cell // x ∈ cover} → Symbol

/-- **The rows are finite**: the index type of a table is enumerated by an explicit list of length |cover|. -/
theorem tableRows_enumeration (F : SymbolTable) :
    ∃ rows : List {x : Cell // x ∈ F.cover}, rows.length = F.cover.length ∧
      ∀ y : {x : Cell // x ∈ F.cover}, y ∈ rows :=
  ⟨F.cover.attach, List.length_attach, List.mem_attach F.cover⟩

/-- **The symbol field a table denotes**: the listed symbol on the cover, the blank start's symbol elsewhere. -/
def tableSymbols (F : SymbolTable) : SymbolField := fun x =>
  if h : x ∈ F.cover then F.entry ⟨x, h⟩ else blank x

theorem tableSymbols_of_mem (F : SymbolTable) (x : Cell) (h : x ∈ F.cover) :
    tableSymbols F x = F.entry ⟨x, h⟩ := dite_eq_left h

theorem tableSymbols_of_not_mem (F : SymbolTable) (x : Cell) (h : x ∉ F.cover) :
    tableSymbols F x = blank x := dite_eq_right h

/-- The cover covers the nonblank symbols: a cell whose decoded symbol is not blank is listed. -/
theorem tableSymbols_mem_of_ne_blank (F : SymbolTable) (x : Cell) (h : tableSymbols F x ≠ blank x) :
    x ∈ F.cover :=
  Classical.byContradiction (fun hx => h (tableSymbols_of_not_mem F x hx))

/-- Off the cover the decoded rotor is `left` (the blank symbol 0 has rotor `left`). -/
theorem tableSymbols_rotor_of_not_mem (F : SymbolTable) (x : Cell) (h : x ∉ F.cover) :
    rotorOf (tableSymbols F x) = .left := by
  rw [tableSymbols_of_not_mem F x h]
  rfl

/-- A cell whose decoded rotor is `right` is listed. -/
theorem tableSymbols_mem_of_rotor_right (F : SymbolTable) (x : Cell) (h : rotorOf (tableSymbols F x) = .right) :
    x ∈ F.cover :=
  Classical.byContradiction (fun hx => by
    have h' := (tableSymbols_rotor_of_not_mem F x hx).symm.trans h
    cases h')

/-- **Finite rotor support, proved from the representation**: the R-rotor cells are among the listed cells. -/
theorem tableSymbols_finiteRotorSupport (F : SymbolTable) : FiniteRotorSupport (tableSymbols F) :=
  finitePorts_mono (fun x hx => tableSymbols_mem_of_rotor_right F x hx) ⟨F.cover.attach, List.mem_attach F.cover⟩

/-- The origin component of a decoded table is finite. -/
theorem tableSymbols_finiteOrigin (F : SymbolTable) : FiniteOrigin (tableSymbols F) :=
  finiteOrigin_of_finiteRotorSupport (tableSymbols_finiteRotorSupport F)

/-- Every curve component of the frozen tiling of a decoded table is finite. -/
theorem tableSymbols_componentFinite (F : SymbolTable) (p : LatticeHalfEdge) :
    FinitePorts {q : LatticeHalfEdge // (tiling (tableSymbols F)).CurveConnected p q} :=
  component_finite_of_finiteRotorSupport (tableSymbols_finiteRotorSupport F) p

/-- **The adapter from a generated replay snapshot**: its domain list is the cover and its symbol rows are the
entries. Nothing else of the snapshot is read. -/
def tableOfSnapshot {D : List Cell} (st : BlankReplayState D) : SymbolTable := ⟨D, st.symbols⟩

theorem tableOfSnapshot_cover {D : List Cell} (st : BlankReplayState D) : (tableOfSnapshot st).cover = D := rfl

/-- The adapter decodes to the reviewed decoder of the snapshot. -/
theorem tableOfSnapshot_symbols {D : List Cell} (st : BlankReplayState D) :
    tableSymbols (tableOfSnapshot st) = blankReplaySymbols st := rfl

end TurmiteLean.Parity
