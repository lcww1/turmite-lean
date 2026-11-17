import TurmiteLean.Parity.Itinerary

/-!
# Complete laps from closed first-return facts

General lemmas of the m6-stage3-oc-witness milestone (`docs/m6_stage3_oc_witness_instruction_verbatim.md`), for
ANY symbol field σ; nothing here concerns a particular history.

* `visitCount_eq_count_itinerary_cells`: for a lap of σ — the minimal positive period of the frozen directed
  itinerary, a value of the reviewed type `Lap` — the visit count of every cell equals its number of occurrences in
  the cell list of one period. This is the reviewed counting theorem `Lap.occurrences_eq_visitCount` (the bridge from a
  complete lap to the visit counts) restated with `List.count`.
* `exists_lap_of_first_return`: a positive L with `itinerary σ L = axisEdge` and no return of the axis edge at any
  index 0 < m < L is the length of a lap of σ. The closure and the first-return property are exactly the fields
  `period` and `minimal` of `Lap`, so no finiteness hypothesis is needed.
* `visitCount_eq_count_of_first_return`: the two combined — the closure, the first-return property and the cell
  list of one period determine the visit count of every cell.

These lemmas turn closed facts about an explicit field (a period, the absence of an earlier return, the cell list of
one period: each a finite computation) into statements about the semantic `visitCount`, which is defined through the
origin component of the tiling and is never evaluated itself.
-/

namespace TurmiteLean.Parity
open Classical

/-- In a complete lap the visit count of every cell is its number of occurrences in one period of the frozen
itinerary (the reviewed `Lap.occurrences_eq_visitCount`, restated with `List.count`). -/
theorem visitCount_eq_count_itinerary_cells : ∀ (σ : SymbolField) (lap : Lap σ) (x : Cell), visitCount σ x = ((List.range lap.length).map (fun k => (itinerary σ k).cell)).count x := by
  intro σ lap x
  rw [← lap.occurrences_eq_visitCount x, List.count_eq_countP, List.countP_map]
  exact List.countP_congr (fun _ _ =>
    ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h), fun h => decide_eq_true (beq_iff_eq.mp h)⟩)

/-- A closure `itinerary σ L = axisEdge` at a positive index L with no earlier return of the axis edge gives a lap of
length L: the complete first directed period. -/
theorem exists_lap_of_first_return : ∀ (σ : SymbolField) (L : Nat), 0 < L → itinerary σ L = axisEdge → (∀ m : Nat, m < L → 0 < m → itinerary σ m ≠ axisEdge) → ∃ lap : Lap σ, lap.length = L :=
  fun _ L hL hper hmin => ⟨⟨L, hL, hper, fun m hm h => hmin m hm h.1 h.2⟩, rfl⟩

/-- The closure, the first-return property and the cell list of one period determine the visit count of every
cell. -/
theorem visitCount_eq_count_of_first_return : ∀ (σ : SymbolField) (L : Nat) (cells : List Cell), 0 < L → itinerary σ L = axisEdge → (∀ m : Nat, m < L → 0 < m → itinerary σ m ≠ axisEdge) → (List.range L).map (fun k => (itinerary σ k).cell) = cells → ∀ x : Cell, visitCount σ x = cells.count x := by
  intro σ L cells hL hper hmin hcells x
  obtain ⟨lap, hlen⟩ := exists_lap_of_first_return σ L hL hper hmin
  rw [visitCount_eq_count_itinerary_cells σ lap x, hlen, hcells]

end TurmiteLean.Parity
