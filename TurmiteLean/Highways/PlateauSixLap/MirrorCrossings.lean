import TurmiteLean.Parity.AxisHistory

/-!
# Exact mirror crossings at every stage (L3)

For a block-aligned, reflection-invariant start, the axis edges on the origin curve of the stage field
`lapIter i σ₀` are exactly two: the distinguished axis edge (column 0) and one further edge at an odd column
`a`, the physical edge of the half-period crossing. Nothing is assumed about the sign of `a`. No collision or
six-lap hypothesis is used.
-/

namespace TurmiteLean.Parity
open Classical

/-- **Exact mirror crossings.** At every stage the origin curve meets the mirror line's axis edges in
exactly the column 0 and one odd column `a`. Here `axisHalfEdge k` is the south side of the cell (k, 0). -/
theorem stage_exact_mirror_crossings (σ₀ : SymbolField) (hb : BlockAligned σ₀)
    (href : ReflInvariant σ₀) (i : Nat) :
    ∃ a : Int, a % 2 = 1 ∧
      ∀ k : Int, OnGamma (lapIter i σ₀) (axisHalfEdge k) ↔ k = 0 ∨ k = a := by
  have hρ := lapIter_reflect i σ₀ href
  have lap : Lap (lapIter i σ₀) := stageLap σ₀ hb.finiteRotorSupport i
  obtain ⟨h, hL, hpos⟩ := lap_half hρ lap
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  refine ⟨(itinerary (lapIter i σ₀) (m + 1)).cell.1, second_crossing_odd hρ lap m hL, ?_⟩
  intro k
  constructor
  · intro hg
    by_cases hk : k % 2 = 0
    · by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact absurd hg (axis_exclusion hρ lap k hk hk0)
    · right
      have hk1 : k % 2 = 1 := by omega
      have he := (isEntry_cross_axisHalfEdge_iff k).mpr hk1
      have hgc : OnGamma (lapIter i σ₀) (cross (axisHalfEdge k)) :=
        (onGamma_axisHalfEdge_cross_iff _ k).mpr hg
      obtain ⟨n, hn, hit⟩ := (lap.onGamma_entry_iff _ he).mp hgc
      have hon : OnMirrorLine (itinerary (lapIter i σ₀) n) := by
        rw [hit]
        exact onMirrorLine_cross_axisHalfEdge k
      rcases (itinerary_onMirrorLine_iff hρ lap n hn).mp hon with h0 | h2
      · subst h0
        have hside := (first_crossing (lapIter i σ₀)).2.2
        rw [hit, cross_axisHalfEdge] at hside
        cases hside
      · have hn' : n = m + 1 := by omega
        subst hn'
        have hcol := congrArg (fun p : LatticeHalfEdge => p.cell.1) hit
        rw [cross_axisHalfEdge] at hcol
        exact hcol.symm
  · rintro (rfl | rfl)
    · rw [axisHalfEdge_zero]
      exact onGamma_axis _
    · have hmem := itinerary_onGamma (lapIter i σ₀) (m + 1)
      rw [second_crossing_eq hρ lap m hL] at hmem
      exact (onGamma_axisHalfEdge_cross_iff _ _).mp hmem

end TurmiteLean.Parity
