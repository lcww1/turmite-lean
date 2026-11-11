import TurmiteLean.Lattice

/-!
# Corner cells of a Boolean cell set

Item 2 of the m6-corner-avoidance commission (`docs/m6_corner_avoidance_instruction_verbatim.md`). For a Boolean
cell set `D : Cell → Bool` and a cell `c`, `IsCornerCell D c` states: `c` belongs to `D`, and two ADJACENT
cardinal neighbours of `c` do not belong to `D`. Adjacency of the two sides is spelled out as the commission says:
they are distinct (`s ≠ t`) and not opposite (`s ≠ t.opposite`, with `Side.opposite` of `Lattice.lean`).
`adjacent_sides_iff_pairs` checks, as a closed finite table, that these are exactly the four pairs north/east,
east/south, south/west and west/north, in either order; `isCornerCell_iff_pairs` restates the predicate with the
four pairs, and `isCornerCell_iff` unfolds it.

The condition is LOCAL, a grid-corner condition at `c` alone. Nothing is said about the other two neighbours of
`c` (they may be absent as well: cells with additional missing neighbours are allowed), nor about extrema of `D`
(`c` need not be extremal in any coordinate), nor about holes or connectedness of `D`. It is not every boundary
cell: one absent neighbour, or two OPPOSITE absent neighbours, do not make a corner. `isCornerCell_of_absent_pair`
introduces the predicate from any adjacent absent pair, whatever the other two neighbours are.

A plain proposition: no Boolean test, no list, no membership procedure and no new oracle interface; nothing is
evaluated. This module imports `TurmiteLean.Lattice` only and says nothing about the walk.
-/

namespace TurmiteLean.Parity

/-- **The corner predicate** (item 2): `c` belongs to the cell set `D`, and the neighbours of `c` on two ADJACENT
sides `s`, `t` (distinct and not opposite) do not. A local condition; the other two neighbours are unconstrained. -/
def IsCornerCell (D : Cell → Bool) (c : Cell) : Prop :=
  D c = true ∧ ∃ s t : Side, s ≠ t ∧ s ≠ t.opposite ∧ D (neighbour c s) = false ∧ D (neighbour c t) = false

/-- The predicate unfolded: exactly its membership clause and an adjacent absent pair. -/
theorem isCornerCell_iff : ∀ (D : Cell → Bool) (c : Cell), IsCornerCell D c ↔
    (D c = true ∧ ∃ s t : Side, s ≠ t ∧ s ≠ t.opposite ∧
      D (neighbour c s) = false ∧ D (neighbour c t) = false) :=
  fun _ _ => Iff.rfl

/-- **Adjacent sides as a finite table**: distinct and not opposite is exactly one of the four pairs north/east,
east/south, south/west, west/north, in either order (eight ordered pairs; checked by `decide`). -/
theorem adjacent_sides_iff_pairs : ∀ (s t : Side), (s ≠ t ∧ s ≠ t.opposite) ↔
    ((s = Side.north ∧ t = Side.east) ∨ (s = Side.east ∧ t = Side.north) ∨
     (s = Side.east ∧ t = Side.south) ∨ (s = Side.south ∧ t = Side.east) ∨
     (s = Side.south ∧ t = Side.west) ∨ (s = Side.west ∧ t = Side.south) ∨
     (s = Side.west ∧ t = Side.north) ∨ (s = Side.north ∧ t = Side.west)) := by
  intro s t
  cases s <;> cases t <;> decide

/-- **The four pairs**: a corner cell is a member of `D` with the neighbours on one of the four adjacent pairs
north/east, east/south, south/west or west/north absent. -/
theorem isCornerCell_iff_pairs : ∀ (D : Cell → Bool) (c : Cell), IsCornerCell D c ↔
    (D c = true ∧
      ((D (neighbour c Side.north) = false ∧ D (neighbour c Side.east) = false) ∨
       (D (neighbour c Side.east) = false ∧ D (neighbour c Side.south) = false) ∨
       (D (neighbour c Side.south) = false ∧ D (neighbour c Side.west) = false) ∨
       (D (neighbour c Side.west) = false ∧ D (neighbour c Side.north) = false))) := by
  intro _ _
  constructor
  · rintro ⟨hc, s, t, hst, hso, hs, ht⟩
    refine ⟨hc, ?_⟩
    rcases (adjacent_sides_iff_pairs s t).mp ⟨hst, hso⟩ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hs, ht⟩
    · exact Or.inl ⟨ht, hs⟩
    · exact Or.inr (Or.inl ⟨hs, ht⟩)
    · exact Or.inr (Or.inl ⟨ht, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hs, ht⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ht, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hs, ht⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht, hs⟩))
  · rintro ⟨hc, ⟨hN, hE⟩ | ⟨hE, hS⟩ | ⟨hS, hW⟩ | ⟨hW, hN⟩⟩
    · exact ⟨hc, Side.north, Side.east, by decide, by decide, hN, hE⟩
    · exact ⟨hc, Side.east, Side.south, by decide, by decide, hE, hS⟩
    · exact ⟨hc, Side.south, Side.west, by decide, by decide, hS, hW⟩
    · exact ⟨hc, Side.west, Side.north, by decide, by decide, hW, hN⟩

/-- **Introduction**: any adjacent pair of absent neighbours makes a member of `D` a corner cell, whatever the
other two neighbours are. -/
theorem isCornerCell_of_absent_pair : ∀ (D : Cell → Bool) (c : Cell) (s t : Side), D c = true → s ≠ t → s ≠ t.opposite →
    D (neighbour c s) = false → D (neighbour c t) = false → IsCornerCell D c :=
  fun _ _ s t hc hst hso hs ht => ⟨hc, s, t, hst, hso, hs, ht⟩

end TurmiteLean.Parity
