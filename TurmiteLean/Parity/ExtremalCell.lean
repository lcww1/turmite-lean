import TurmiteLean.Lattice

/-!
# The top-right cell of a finite list of cells

Item 2 of the m6-return-separation commission (`docs/m6_return_separation_instruction_verbatim.md`): the
finite-list extremal-cell lemma `exists_topRight`. A NONEMPTY list of cells — nonemptiness is the hypothesis
`L ≠ []`; for the actual footprint of the walk it is derived (`walkFootprint_ne_nil`, `NonRepetition.lean`) —
has a member `c` (membership is a conclusion, not an assumption) that is maximal in the second coordinate and,
among the members with that second coordinate, maximal in the first; its north and east neighbours are
therefore not members.

Coordinates (`neighbour`, `Lattice.lean`): `Cell = Int × Int`; the north neighbour of `c` is `(c.1, c.2 + 1)`
(north raises the SECOND coordinate) and the east neighbour is `(c.1 + 1, c.2)` (east raises the FIRST);
`neighbour_north_coords` and `neighbour_east_coords` record both by `rfl`.

Proof: `exists_lexMax`, by induction on the list, gives a lexicographic maximum (second coordinate first,
`omega` on the integer coordinates); the two absences follow from the coordinates of the two neighbours. No
`Finset` and no new dependency: this module imports `TurmiteLean.Lattice` only.
-/

namespace TurmiteLean.Parity

/-- North raises the second coordinate. -/
theorem neighbour_north_coords (c : Cell) :
    (neighbour c Side.north).1 = c.1 ∧ (neighbour c Side.north).2 = c.2 + 1 := ⟨rfl, rfl⟩

/-- East raises the first coordinate. -/
theorem neighbour_east_coords (c : Cell) :
    (neighbour c Side.east).1 = c.1 + 1 ∧ (neighbour c Side.east).2 = c.2 := ⟨rfl, rfl⟩

/-- A nonempty list of cells has a lexicographic maximum, ordered by the second coordinate and then by the
first. -/
theorem exists_lexMax : ∀ (L : List Cell), L ≠ [] →
    ∃ c, c ∈ L ∧ ∀ d, d ∈ L → d.2 < c.2 ∨ (d.2 = c.2 ∧ d.1 ≤ c.1) := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _
    by_cases ht : t = []
    · refine ⟨x, List.mem_cons.mpr (Or.inl rfl), ?_⟩
      intro d hd
      rw [ht] at hd
      rcases List.mem_cons.mp hd with hdx | hdt
      · rw [hdx]
        exact Or.inr ⟨rfl, Int.le_refl _⟩
      · cases hdt
    · obtain ⟨c', hc'mem, hc'max⟩ := ih ht
      by_cases hx : x.2 < c'.2 ∨ (x.2 = c'.2 ∧ x.1 ≤ c'.1)
      · refine ⟨c', List.mem_cons.mpr (Or.inr hc'mem), ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with hdx | hdt
        · rw [hdx]
          exact hx
        · exact hc'max d hdt
      · refine ⟨x, List.mem_cons.mpr (Or.inl rfl), ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with hdx | hdt
        · rw [hdx]
          exact Or.inr ⟨rfl, Int.le_refl _⟩
        · have hd' := hc'max d hdt
          omega

/-- **The finite-list extremal-cell lemma.** A nonempty list of cells has a member maximal in the second
coordinate and then in the first, whose north and east neighbours are not in the list. -/
theorem exists_topRight : ∀ (L : List Cell), L ≠ [] →
    ∃ c, c ∈ L ∧ (∀ d, d ∈ L → d.2 ≤ c.2) ∧ (∀ d, d ∈ L → d.2 = c.2 → d.1 ≤ c.1) ∧
      neighbour c Side.north ∉ L ∧ neighbour c Side.east ∉ L := by
  intro L hL
  obtain ⟨c, hcmem, hmax⟩ := exists_lexMax L hL
  refine ⟨c, hcmem, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have h1 := hmax d hd
    omega
  · intro d hd hd2
    have h1 := hmax d hd
    omega
  · intro hn
    have h1 := hmax _ hn
    have h2 := neighbour_north_coords c
    omega
  · intro hn
    have h1 := hmax _ hn
    have h2 := neighbour_east_coords c
    omega

end TurmiteLean.Parity
