import TurmiteLean.Parity.FiniteSupport

/-!
# The complete component of a half-edge in the all-left configuration

The m6-stage3-residual-components milestone (`docs/m6_stage3_residual_components_instruction_verbatim.md`). A general
lemma about the all-left configuration `allLeft` (FiniteSupport.lean) and its curve graph; nothing about any symbol
history.

* `allLeftOrbits p`: the eight half-edges `Q^i p` and `Q^i (cross p)`, i < 4, where `Q` is the frozen map of the curve
  graph of `allLeft`: one complete directed period of the orbit of `p` and one of the orbit of its crossing partner.
* `allLeft_connected_iff`: the curve component of `p` in `allLeft` is EXACTLY this list. Forward, by the reviewed
  `connected_iff_two_orbits` every half-edge connected to `p` lies in the orbit of `p` or in that of `cross p`, and
  the reviewed `orbit_iff_period_representatives`, with the period four of `allLeft_power_four`, places it among the
  first four iterates (the route of the reviewed `allLeft_component_finite`). Backward, by `connected_power`, after
  one crossing for the second orbit.

So a component of the all-left configuration is certified by a complete directed period of both orbits, which
together hold the exit and the entry half-edges of its loop, and not by a path prefix.
-/

namespace TurmiteLean.Parity
open Classical

/-- The two directed orbits, of `p` and of `cross p`, in the all-left configuration: four iterates each. -/
def allLeftOrbits (p : LatticeHalfEdge) : List LatticeHalfEdge :=
  (List.range 4).map (fun i => allLeft.curveGraph.power i p) ++
    (List.range 4).map (fun i => allLeft.curveGraph.power i (cross p))

/-- **The complete component** of a half-edge in the all-left configuration: the half-edges curve-connected to `p` are
exactly the eight elements of `allLeftOrbits p`. -/
theorem allLeft_connected_iff : ∀ (p q : LatticeHalfEdge), allLeft.CurveConnected p q ↔ q ∈ allLeftOrbits p := by
  intro p q
  constructor
  · intro hq
    rcases (allLeft.curveGraph.connected_iff_two_orbits p q).mp hq with ho | ho
    · obtain ⟨i, hi⟩ := (allLeft.curveGraph.orbit_iff_period_representatives (by decide)
        (allLeft_power_four p) q).mp ho
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, hi⟩))
    · obtain ⟨i, hi⟩ := (allLeft.curveGraph.orbit_iff_period_representatives (by decide)
        (allLeft_power_four (cross p)) q).mp ho
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, hi⟩))
  · intro hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      rw [← hi]
      exact allLeft.curveGraph.connected_power p i
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      rw [← hi]
      exact allLeft.curveGraph.connected_trans
        ((AlternatingGraph.Connected.refl (G := allLeft.curveGraph) p).segment)
        (allLeft.curveGraph.connected_power (cross p) i)

end TurmiteLean.Parity
