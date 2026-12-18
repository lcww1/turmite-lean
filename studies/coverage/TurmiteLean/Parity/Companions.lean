import TurmiteLean.Parity.LapPreservation

/-!
# Attached companions and the one-lap confinement of the origin curve

Semantic objects of a lap, defined from geometric incidence and the exchange rule (M6_DEPENDENCY_GRAPH.md §0;
M7_PARITY_REDUCTION.md §1.2):

* `AttachedAt σ x u`: `x` is a site of the lap of `σ` — passed once by the origin curve Γ(σ) and exchanged by
  the lap — and `⟨x, u⟩` is a half-edge of its other arc (off Γ(σ));
* `OnCompanion σ p`: `p` lies on a companion attached by the lap: the curve component, in the tiling of `σ`,
  of a site's other arc. At a singly passed attachment site the companion occupies the other arc and passes
  that site once (the site's origin-curve arc is on Γ, and a curve through it would be Γ — see
  `companion_site_once` in `Anchors.lean`); a companion may pass other cells twice and may have several
  attachment sites; no uniqueness is imposed;
* `GammaCell`, `CompanionCell`: the cell sets.

No parity label enters these definitions. The one-lap confinement lemma `onGamma_lap_confined` — every
half-edge of the origin curve of `lapSymbols σ` lies on Γ(σ) or on a companion attached by the lap of `σ` — is
proved directly by induction on curve connectivity through the pointwise tile switch `tiling_lap`: at an
exchanged cell every half-edge is on Γ (doubly passed) or on Γ or the attached companion (singly passed,
`site_sides`); at an unexchanged cell the tile is unchanged. It needs no finiteness, termination or segment
lemma.
-/

namespace TurmiteLean.Parity
open Classical

/-- `x` is a singly passed exchanged site of the lap of `σ` and `⟨x, u⟩` lies on its other arc. -/
def AttachedAt (σ : SymbolField) (x : Cell) (u : Side) : Prop :=
  visitCount σ x = 1 ∧ Exchanged σ x ∧ ¬ OnGamma σ ⟨x, u⟩

/-- `p` lies on a companion attached by the lap of `σ`: the T_σ-curve through a site's other arc. -/
def OnCompanion (σ : SymbolField) (p : LatticeHalfEdge) : Prop :=
  ∃ x u, AttachedAt σ x u ∧ (tiling σ).CurveConnected ⟨x, u⟩ p

/-- The cells of the origin curve of `σ`. -/
def GammaCell (σ : SymbolField) (x : Cell) : Prop := ∃ s, OnGamma σ ⟨x, s⟩

/-- The cells of the companions attached by the lap of `σ`. -/
def CompanionCell (σ : SymbolField) (x : Cell) : Prop := ∃ s, OnCompanion σ ⟨x, s⟩

theorem gammaCell_iff (σ : SymbolField) (x : Cell) : GammaCell σ x ↔ 0 < visitCount σ x :=
  originCell_iff σ x

theorem not_gammaCell_iff (σ : SymbolField) (x : Cell) : ¬ GammaCell σ x ↔ Untouched σ x := by
  rw [gammaCell_iff]
  unfold Untouched
  omega

theorem onCompanion_cross {σ : SymbolField} {p : LatticeHalfEdge} (h : OnCompanion σ p) :
    OnCompanion σ (cross p) := by
  obtain ⟨x, u, ha, hc⟩ := h
  exact ⟨x, u, ha, hc.segment⟩

theorem onCompanion_internal {σ : SymbolField} {p : LatticeHalfEdge} (h : OnCompanion σ p) :
    OnCompanion σ ((tiling σ).internal p) := by
  obtain ⟨x, u, ha, hc⟩ := h
  exact ⟨x, u, ha, hc.repairing⟩

theorem onCompanion_mate (σ : SymbolField) (x : Cell) (s : Side) :
    OnCompanion σ ⟨x, (tiling σ x).mate s⟩ ↔ OnCompanion σ ⟨x, s⟩ := by
  constructor
  · intro h
    have h' := onCompanion_internal h
    change OnCompanion σ ⟨x, (tiling σ x).mate ((tiling σ x).mate s)⟩ at h'
    rw [Tile.mate_involutive] at h'
    exact h'
  · intro h
    exact onCompanion_internal h

theorem onCompanion_connected {σ : SymbolField} {p q : LatticeHalfEdge} (h : OnCompanion σ p)
    (hpq : (tiling σ).CurveConnected p q) : OnCompanion σ q := by
  obtain ⟨x, u, ha, hc⟩ := h
  exact ⟨x, u, ha, (tiling σ).curveGraph.connected_trans hc hpq⟩

/-- At a singly passed exchanged site, every half-edge off the origin curve lies on the attached companion. -/
theorem site_sides (σ : SymbolField) (x : Cell) (hc : visitCount σ x = 1) (hx : Exchanged σ x)
    (s : Side) (hs : ¬ OnGamma σ ⟨x, s⟩) : OnCompanion σ ⟨x, s⟩ := by
  refine ⟨x, arcEntry (oddColour x) (tiling σ x) s,
    ⟨hc, hx, fun h => hs ((onGamma_arcEntry σ x s).mp h)⟩, ?_⟩
  rcases arcEntry_mem (oddColour x) (tiling σ x) s with h | h
  · rw [h]
    exact .refl _
  · rw [h]
    have := (AlternatingGraph.Connected.refl (G := (tiling σ).curveGraph) ⟨x, (tiling σ x).mate s⟩).repairing
    change (tiling σ).CurveConnected ⟨x, (tiling σ x).mate s⟩ ⟨x, (tiling σ x).mate ((tiling σ x).mate s)⟩ at this
    rw [Tile.mate_involutive] at this
    exact this

/-- **One-lap confinement.** Every half-edge of the origin curve after the lap lies on the origin curve
before it or on a companion attached by the lap. -/
theorem onGamma_lap_confined (σ : SymbolField) (p : LatticeHalfEdge) (h : OnGamma (lapSymbols σ) p) :
    OnGamma σ p ∨ OnCompanion σ p := by
  unfold OnGamma at h
  induction h with
  | refl => exact Or.inl (onGamma_axis σ)
  | @segment q _ ih =>
    rcases ih with h | h
    · exact Or.inl ((onGamma_cross σ q).mpr h)
    · exact Or.inr (onCompanion_cross h)
  | @repairing q _ ih =>
    obtain ⟨c, s⟩ := q
    show OnGamma σ ⟨c, (tiling (lapSymbols σ) c).mate s⟩ ∨ OnCompanion σ ⟨c, (tiling (lapSymbols σ) c).mate s⟩
    by_cases hx : Exchanged σ c
    · rcases (exchanged_iff σ c).mp hx with ⟨hc1, _⟩ | hc2
      · by_cases hg : OnGamma σ ⟨c, (tiling (lapSymbols σ) c).mate s⟩
        · exact Or.inl hg
        · exact Or.inr (site_sides σ c hc1 hx _ hg)
      · exact Or.inl ((visitCount_two_iff σ c).mp hc2 _)
    · rw [tiling_lap_of_not σ c hx]
      rcases ih with h | h
      · exact Or.inl ((onGamma_mate σ c s).mpr h)
      · exact Or.inr ((onCompanion_mate σ c s).mpr h)

/-- The cells of the next origin curve lie on the current origin curve or on the attached companions. -/
theorem gammaCell_lap_confined (σ : SymbolField) (x : Cell) (h : GammaCell (lapSymbols σ) x) :
    GammaCell σ x ∨ CompanionCell σ x := by
  obtain ⟨s, hs⟩ := h
  rcases onGamma_lap_confined σ ⟨x, s⟩ hs with h | h
  · exact Or.inl ⟨s, h⟩
  · exact Or.inr ⟨s, h⟩

/-- An arc of the next origin curve at a cell off the current origin curve lies on an attached companion. -/
theorem gamma_lap_arc_on_companion (σ : SymbolField) (x : Cell) (s : Side)
    (h : OnGamma (lapSymbols σ) ⟨x, s⟩) (hx : ¬ GammaCell σ x) : OnCompanion σ ⟨x, s⟩ := by
  rcases onGamma_lap_confined σ ⟨x, s⟩ h with h' | h'
  · exact absurd ⟨s, h'⟩ hx
  · exact h'

end TurmiteLean.Parity
