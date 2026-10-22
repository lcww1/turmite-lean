import TurmiteLean.Parity.AxisIncidence
import TurmiteLean.Parity.TracingC

/-!
# The general axis-zero theorem on actual history, and semantic anchor-D corollaries

**The theorem** (`axis_zero`): at the return T_i of a block-aligned, reflection-invariant start σ₀, every
half-edge p off the current origin component whose component meets the mirror line has actual crossing
parity zero. The component of p is finite because every component at a return is (`exists_curvePeriod_at_return`,
from the finite-support chain — the finiteness of the origin component alone would not do), the geometric
bridge supplies an even-column axis edge k ≠ 0 on the component, and `axis_curve_parity_zero` — the zero
actual counter on that excluded edge followed by curve-label constancy — gives the conclusion. No
replacement label and no certificate carrying the value is introduced. The theorem holds at every return,
odd or even, INCLUDING i = 0 (where every counter is zero anyway). **The origin exception is explicit**: the
origin component meets the line (`origin_meetsLine`) and its label is i mod 2 (`origin_label`), i.e. 1 at an
odd return (`origin_label_odd`), so the exclusion `¬ OnGamma` is necessary. The blank-start corollary
instantiates σ₀ = 0.

**Semantic anchor D.** `anchorD_arc`: an arc of a non-origin component either of whose endpoints lies on the
mirror line has label 0 (either endpoint, i.e. either half-edge of the local arc, is on the component).
`anchorD_trace`: for a valid context and a recorded trace path, a recorded key or the other endpoint of its
local arc on the mirror line gives label 0 for the starting other arc — through `traceC_path_on_curve` and
the context's `start_off_gamma`; `anchorD_trace_decision` converts the label through the receiving
context's `NodeKind.bitOf` under the existing validity and odd-return premises. These are soundness
statements only: no tracer, cache, request, schedule or vector interface is changed, and the curve label τ
stays distinct from the decision bit.
-/

namespace TurmiteLean.Parity
open Classical

section Actual
variable (σ₀ : SymbolField) (hb : BlockAligned σ₀)

/-- **The general axis-zero theorem.** At every return of a block-aligned reflection-invariant start, a
half-edge off the current origin component whose component meets the mirror line has crossing parity zero. -/
theorem axis_zero (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge) (hp : ¬ OnGamma (lapIter i σ₀) p)
    (hmeet : MeetsLine (tiling (lapIter i σ₀)) p) : historyParity σ₀ hb i p = 0 := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (physEntry p)
  obtain ⟨k, hk, hk0, hconn⟩ := nonorigin_bridge (lapIter i σ₀) p hp L hmeet
  exact axis_curve_parity_zero σ₀ hb hρ i k hk hk0 ((tiling (lapIter i σ₀)).curveGraph.connected_symm hconn)

/-- The same for the physical-edge entry representative of p. -/
theorem axis_zero_physEntry (hρ : ReflInvariant σ₀) (i : Nat) (p : LatticeHalfEdge)
    (hp : ¬ OnGamma (lapIter i σ₀) p) (hmeet : MeetsLine (tiling (lapIter i σ₀)) p) :
    historyParity σ₀ hb i (physEntry p) = 0 := by
  apply axis_zero σ₀ hb hρ i
  · intro h
    exact hp ((tiling (lapIter i σ₀)).curveGraph.connected_trans h
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (connected_physEntry _ p)))
  · exact (meetsLine_iff_of_connected _ (connected_physEntry _ p)).mp hmeet

/-- The origin component's label at the return T_i is i mod 2. -/
theorem origin_label (i : Nat) : historyParity σ₀ hb i axisEdge = natParity i := by
  apply Fin.ext
  exact history_origin_label σ₀ hb i

/-- **The origin exception**: at an odd return the origin component — which meets the line — has label 1. -/
theorem origin_label_odd (i : Nat) (hi : i % 2 = 1) : historyParity σ₀ hb i axisEdge = 1 := by
  rw [origin_label]
  exact Fin.ext hi

theorem origin_meetsLine_at_return (i : Nat) : MeetsLine (tiling (lapIter i σ₀)) axisEdge :=
  origin_meetsLine _

/-- At the start (i = 0) every counter is zero, so the theorem's conclusion holds trivially there. -/
theorem historyParity_zero_at_start (p : LatticeHalfEdge) : historyParity σ₀ hb 0 p = 0 := rfl

/-! ## Semantic anchor D -/

/-- **Anchor D (arc form).** An arc of a non-origin component with an endpoint on the mirror line has label 0:
either half-edge of the local arc at the cell x. -/
theorem anchorD_arc (hρ : ReflInvariant σ₀) (i : Nat) (x : Cell) (s : Side)
    (hp : ¬ OnGamma (lapIter i σ₀) ⟨x, s⟩)
    (hline : OnMirrorLine ⟨x, s⟩ ∨ OnMirrorLine ⟨x, (tiling (lapIter i σ₀) x).mate s⟩) :
    historyParity σ₀ hb i ⟨x, s⟩ = 0 := by
  apply axis_zero σ₀ hb hρ i ⟨x, s⟩ hp
  rcases hline with h | h
  · exact ⟨_, .refl _, h⟩
  · exact ⟨_, (AlternatingGraph.Connected.refl (G := (tiling (lapIter i σ₀)).curveGraph) _).repairing, h⟩

/-- Anchor D on a component: any half-edge on the line on the component of a non-origin half-edge. -/
theorem anchorD_component (hρ : ReflInvariant σ₀) (i : Nat) {p q : LatticeHalfEdge}
    (hp : ¬ OnGamma (lapIter i σ₀) p) (hq : (tiling (lapIter i σ₀)).CurveConnected p q) (hl : OnMirrorLine q) :
    historyParity σ₀ hb i p = 0 :=
  axis_zero σ₀ hb hρ i p hp ⟨q, hq, hl⟩

end Actual

/-! ## Anchor D on a recorded trace path -/

section Trace
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Anchor D on a recorded path.** For a valid context, a recorded key of the trace — or the other endpoint
of its local arc — on the mirror line gives label 0 for the starting other arc (the start is off the origin
component by validity, the key is on its curve by the path-on-curve theorem). -/
theorem anchorD_trace (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (c : CurveCache) (fuel : Nat) (k : LatticeHalfEdge) (hk : k ∈ (traceC R o ov ctx c fuel).path)
    (hline : OnMirrorLine k ∨ OnMirrorLine ((tiling (lapIter i σ₀)).internal k)) :
    historyParity σ₀ hb i ctx.start = 0 := by
  have hcurve := (traceC_path_on_curve hR hb o ho ov ctx c fuel k hk).1
  apply axis_zero σ₀ hb hρ i ctx.start hv.start_off_gamma
  rcases hline with h | h
  · exact ⟨k, hcurve, h⟩
  · exact ⟨_, hcurve.repairing, h⟩

/-- The decision bit of the receiving context, through its kind's `bitOf`, under the existing validity and
odd-return premises. -/
theorem anchorD_trace_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (c : CurveCache) (fuel : Nat) (k : LatticeHalfEdge) (hk : k ∈ (traceC R o ov ctx c fuel).path)
    (hline : OnMirrorLine k ∨ OnMirrorLine ((tiling (lapIter i σ₀)).internal k)) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf 0 := by
  rw [hv.decisionParity_eq hb hi, anchorD_trace hR hb hρ o ho ov ctx hv c fuel k hk hline]

end Trace

/-! ## The blank start -/

theorem blank_axis_zero (i : Nat) (p : LatticeHalfEdge) (hp : ¬ OnGamma (lapIter i blank) p)
    (hmeet : MeetsLine (tiling (lapIter i blank)) p) : historyParity blank blank_blockAligned i p = 0 :=
  axis_zero blank blank_blockAligned blank_reflInvariant i p hp hmeet

theorem blank_anchorD_arc (i : Nat) (x : Cell) (s : Side) (hp : ¬ OnGamma (lapIter i blank) ⟨x, s⟩)
    (hline : OnMirrorLine ⟨x, s⟩ ∨ OnMirrorLine ⟨x, (tiling (lapIter i blank) x).mate s⟩) :
    historyParity blank blank_blockAligned i ⟨x, s⟩ = 0 :=
  anchorD_arc blank blank_blockAligned blank_reflInvariant i x s hp hline

end TurmiteLean.Parity
