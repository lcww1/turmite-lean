import TurmiteLean.Parity.TableTraceCorrespondence

/-!
# Effective companion tracing, item 2: the generic entry-based closed trace

Item 2 of the m6-companion-tracing commission, first part. The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

The tracer is the reviewed `tableTrace` (unchanged) from an ENTRY half-edge e₀ over the total blank-default decoder
`tableTiles`: neither the support cover nor any visited set confines a curve. For a closed trace (the minimal period
is derived inside each proof by the reviewed `tableTrace_period_of_closed`; no period is an input of any
definition):

* exact directed period: the reviewed `tableTrace_closed_first_return`, `tableTrace_path_of_period` and
  `tableTrace_length_of_period`; no repeated directed state (`tableTrace_closed_nodup`);
* captured tiles and entry coverage: the visits are exactly the entry half-edges of the component of e₀ with their
  frozen tiles (`tableTrace_closed_mem`);
* conversion to unrestricted half-edge coverage: a half-edge lies on the component iff it is a recorded state (an
  entry half-edge) or the in-cell mate of one (an exit half-edge) (`tableTrace_closed_halfEdge`);
* exact captured arcs and cells of the component (`tableTrace_closed_arcs`, `tableTrace_closed_cells`).

Without closure every recorded visit, arc and cell of ANY trace (closed or exhausted) is still sound
(`tableTrace_mem_connected`, `tableTrace_arcs_sound`, `tableTrace_cells_sound`): partial evidence is never unsound.
`DescribesComponent σ e₀ r` packages the closed facts as one classical proposition for theorem statements (no
operational definition reads it); `tableTrace_describesComponent` proves it and the accessors read it back.
-/

namespace TurmiteLean.Parity

/-! ## Item 2: the generic entry-based closed trace -/

/-- A curve component is closed under the in-cell mate of the tiling. -/
theorem curveConnected_mateClosed (T : Configuration) (e₀ : LatticeHalfEdge) : MateClosed T (T.CurveConnected e₀) := by
  intro x s
  constructor
  · intro h
    have h' : T.CurveConnected e₀ (T.internal ⟨x, (T x).mate s⟩) := h.repairing
    change T.CurveConnected e₀ ⟨x, (T x).mate ((T x).mate s)⟩ at h'
    rw [Tile.mate_involutive] at h'
    exact h'
  · intro h
    exact h.repairing

/-- A side and the entry side of its arc lie on the same components. -/
theorem curveConnected_arcEntry (T : Configuration) (e₀ : LatticeHalfEdge) (x : Cell) (s : Side) :
    T.CurveConnected e₀ ⟨x, arcEntry (oddColour x) (T x) s⟩ ↔ T.CurveConnected e₀ ⟨x, s⟩ := by
  rcases arcEntry_mem (oddColour x) (T x) s with h | h
  · rw [h]
  · rw [h]
    exact curveConnected_mateClosed T e₀ x s

/-- **No repeated directed states** in a closed trace (the period is derived in the proof). -/
theorem tableTrace_closed_nodup (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    ((tableTrace F e₀ fuel).path.map Visit.state).Nodup ∧ (tableTrace F e₀ fuel).path.Nodup := by
  obtain ⟨L, _⟩ := tableTrace_period_of_closed F e₀ fuel hc
  exact tableTrace_nodup_of_period F L hc

/-- **Captured tiles and entry coverage**: from an entry start, the visits of a closed trace are exactly the entry
half-edges of the start's component, each with the frozen tile of its cell. -/
theorem tableTrace_closed_mem (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (he : TruchetOrientation.isEntry e₀ = true) (hc : (tableTrace F e₀ fuel).outcome = .closed) (v : Visit) :
    v ∈ (tableTrace F e₀ fuel).path ↔
      (TruchetOrientation.isEntry v.state = true ∧ (tiling (tableSymbols F)).CurveConnected e₀ v.state ∧
        v.tile = tiling (tableSymbols F) v.state.cell) := by
  obtain ⟨L, _⟩ := tableTrace_period_of_closed F e₀ fuel hc
  rw [← List.mem_reverse, tableTrace_path_of_period F L hc, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩
    obtain ⟨h1, h2⟩ := CurvePeriod.power_entry_onCurve (T := tiling (tableSymbols F)) he k
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨hent, hconn, htile⟩
    obtain ⟨n, hn, hne⟩ := (L.entry_iff he v.state hent).mp hconn
    refine ⟨n, List.mem_range.mpr hn, ?_⟩
    show (⟨(tiling (tableSymbols F)).curveGraph.power n e₀,
      tableTile F ((tiling (tableSymbols F)).curveGraph.power n e₀).cell⟩ : Visit) = v
    rw [hne, tableTile_eq, ← htile]

/-- **Conversion to unrestricted half-edge coverage**: a half-edge lies on the start's component iff it is a recorded
directed state (an entry half-edge) or the in-cell mate of one (an exit half-edge). -/
theorem tableTrace_closed_halfEdge (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (he : TruchetOrientation.isEntry e₀ = true) (hc : (tableTrace F e₀ fuel).outcome = .closed)
    (q : LatticeHalfEdge) :
    (tiling (tableSymbols F)).CurveConnected e₀ q ↔
      ∃ v ∈ (tableTrace F e₀ fuel).path, v.state = q ∨ v.state = (tiling (tableSymbols F)).internal q := by
  constructor
  · intro hq
    cases hqe : TruchetOrientation.isEntry q with
    | true =>
      exact ⟨⟨q, tiling (tableSymbols F) q.cell⟩,
        (tableTrace_closed_mem F e₀ fuel he hc _).mpr ⟨hqe, hq, rfl⟩, Or.inl rfl⟩
    | false =>
      have he' : TruchetOrientation.isEntry ((tiling (tableSymbols F)).internal q) = true := by
        rw [TruchetOrientation.internal_entry, hqe]
        rfl
      have hq' : (tiling (tableSymbols F)).CurveConnected e₀ ((tiling (tableSymbols F)).internal q) := hq.repairing
      exact ⟨⟨(tiling (tableSymbols F)).internal q,
          tiling (tableSymbols F) ((tiling (tableSymbols F)).internal q).cell⟩,
        (tableTrace_closed_mem F e₀ fuel he hc _).mpr ⟨he', hq', rfl⟩, Or.inr rfl⟩
  · rintro ⟨v, hv, hs | hs⟩
    · obtain ⟨_, hconn, _⟩ := (tableTrace_closed_mem F e₀ fuel he hc v).mp hv
      rw [← hs]
      exact hconn
    · obtain ⟨_, hconn, _⟩ := (tableTrace_closed_mem F e₀ fuel he hc v).mp hv
      rw [hs] at hconn
      have h2 : (tiling (tableSymbols F)).CurveConnected e₀
          ((tiling (tableSymbols F)).internal ((tiling (tableSymbols F)).internal q)) := hconn.repairing
      rw [Configuration.internal_involutive] at h2
      exact h2

/-- **Exact captured arcs**: the arcs of a closed entry-based trace are exactly the registered arcs of the start's
component. -/
theorem tableTrace_closed_arcs (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (he : TruchetOrientation.isEntry e₀ = true) (hc : (tableTrace F e₀ fuel).outcome = .closed) (a : StoredArc) :
    a ∈ traceArcs (tableTrace F e₀ fuel) ↔
      arcsOf (tiling (tableSymbols F)) ((tiling (tableSymbols F)).CurveConnected e₀) a := by
  rw [mem_traceArcs]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hconn, htile⟩ := (tableTrace_closed_mem F e₀ fuel he hc v).mp hv
    refine ⟨v.state.side, hconn, ?_⟩
    show v.tile.corner v.state.side = (tiling (tableSymbols F) v.state.cell).corner v.state.side
    rw [htile]
  · rintro ⟨s, hs, hcor⟩
    have hs' : (tiling (tableSymbols F)).CurveConnected e₀
        ⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩ :=
      (curveConnected_arcEntry _ e₀ a.cell s).mpr hs
    have he' : TruchetOrientation.isEntry
        (⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩ : LatticeHalfEdge) = true := by
      rw [isEntry_eq']
      exact arcEntry_entry _ _ s
    refine ⟨⟨⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩,
      tiling (tableSymbols F) a.cell⟩, (tableTrace_closed_mem F e₀ fuel he hc _).mpr ⟨he', hs', rfl⟩, ?_⟩
    have hcorner : (tiling (tableSymbols F) a.cell).corner
        (arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s) =
        (tiling (tableSymbols F) a.cell).corner s := by
      rcases arcEntry_mem (oddColour a.cell) (tiling (tableSymbols F) a.cell) s with h | h
      · rw [h]
      · rw [h, Tile.partner_same_corner]
    show a = (⟨a.cell, _⟩ : StoredArc)
    rw [hcorner, ← hcor]

/-- **Exact captured cells** of a closed entry-based trace. -/
theorem tableTrace_closed_cells (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (he : TruchetOrientation.isEntry e₀ = true) (hc : (tableTrace F e₀ fuel).outcome = .closed) (x : Cell) :
    x ∈ traceCells (tableTrace F e₀ fuel) ↔ ∃ s, (tiling (tableSymbols F)).CurveConnected e₀ ⟨x, s⟩ := by
  rw [mem_traceCells]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hconn, _⟩ := (tableTrace_closed_mem F e₀ fuel he hc v).mp hv
    exact ⟨v.state.side, hconn⟩
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv, h | h⟩ := (tableTrace_closed_halfEdge F e₀ fuel he hc ⟨x, s⟩).mp hs
    · exact ⟨v, hv, by rw [h]⟩
    · exact ⟨v, hv, by rw [h]; rfl⟩

/-- **Soundness without closure**: every recorded visit of any trace (closed or exhausted) lies on the start's
component, with the frozen tile of its cell. -/
theorem tableTrace_mem_connected (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit)
    (hv : v ∈ (tableTrace F e₀ fuel).path) :
    (tiling (tableSymbols F)).CurveConnected e₀ v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell := by
  rcases tableTraceFrom_mem F e₀ fuel e₀ [] v hv with h | ⟨⟨n, _, hs⟩, ht⟩
  · cases h
  · refine ⟨?_, ht⟩
    rw [hs]
    exact (tiling (tableSymbols F)).curveGraph.connected_power e₀ n

/-- Every captured arc of any trace is a registered arc of the start's component. -/
theorem tableTrace_arcs_sound (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (a : StoredArc)
    (ha : a ∈ traceArcs (tableTrace F e₀ fuel)) :
    arcsOf (tiling (tableSymbols F)) ((tiling (tableSymbols F)).CurveConnected e₀) a := by
  obtain ⟨v, hv, rfl⟩ := (mem_traceArcs _ a).mp ha
  obtain ⟨hconn, htile⟩ := tableTrace_mem_connected F e₀ fuel v hv
  refine ⟨v.state.side, hconn, ?_⟩
  show v.tile.corner v.state.side = (tiling (tableSymbols F) v.state.cell).corner v.state.side
  rw [htile]

/-- Every captured cell of any trace carries a half-edge of the start's component. -/
theorem tableTrace_cells_sound (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat) (x : Cell)
    (hx : x ∈ traceCells (tableTrace F e₀ fuel)) :
    ∃ s, (tiling (tableSymbols F)).CurveConnected e₀ ⟨x, s⟩ := by
  obtain ⟨v, hv, rfl⟩ := (mem_traceCells _ x).mp hx
  exact ⟨v.state.side, (tableTrace_mem_connected F e₀ fuel v hv).1⟩

/-- **A result describes the component of `e₀`**: closed; oldest first it is one directed period with the frozen
tiles; its visits are exactly the entry half-edges of the component with their tiles; a half-edge lies on the
component iff it is a recorded state or the in-cell mate of one; no directed state repeats; its arcs are the
registered arcs of the component; its cells are the cells of the component. A classical proposition, for theorem
statements only. -/
def DescribesComponent (σ : SymbolField) (e₀ : LatticeHalfEdge) (r : ReplayResult) : Prop :=
  r.outcome = .closed ∧
    (∀ L : CurvePeriod (tiling σ) e₀, r.path.reverse =
      (List.range L.length).map (fun k =>
        (⟨(tiling σ).curveGraph.power k e₀, tiling σ ((tiling σ).curveGraph.power k e₀).cell⟩ : Visit))) ∧
    (∀ v : Visit, v ∈ r.path ↔
      (TruchetOrientation.isEntry v.state = true ∧ (tiling σ).CurveConnected e₀ v.state ∧
        v.tile = tiling σ v.state.cell)) ∧
    (∀ q : LatticeHalfEdge, (tiling σ).CurveConnected e₀ q ↔
      ∃ v ∈ r.path, v.state = q ∨ v.state = (tiling σ).internal q) ∧
    (r.path.map Visit.state).Nodup ∧
    (∀ a : StoredArc, a ∈ traceArcs r ↔ arcsOf (tiling σ) ((tiling σ).CurveConnected e₀) a) ∧
    (∀ x : Cell, x ∈ traceCells r ↔ ∃ s, (tiling σ).CurveConnected e₀ ⟨x, s⟩)

/-- **Every closed entry-based trace describes its component.** -/
theorem tableTrace_describesComponent (F : SymbolTable) (e₀ : LatticeHalfEdge) (fuel : Nat)
    (he : TruchetOrientation.isEntry e₀ = true) (hc : (tableTrace F e₀ fuel).outcome = .closed) :
    DescribesComponent (tableSymbols F) e₀ (tableTrace F e₀ fuel) :=
  ⟨hc, fun L => tableTrace_path_of_period F L hc, tableTrace_closed_mem F e₀ fuel he hc,
    tableTrace_closed_halfEdge F e₀ fuel he hc, (tableTrace_closed_nodup F e₀ fuel hc).1,
    tableTrace_closed_arcs F e₀ fuel he hc, tableTrace_closed_cells F e₀ fuel he hc⟩

/-- The description depends on the field only. -/
theorem describesComponent_congr {σ σ' : SymbolField} (h : σ = σ') {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (hd : DescribesComponent σ e₀ r) : DescribesComponent σ' e₀ r :=
  h ▸ hd

theorem DescribesComponent.closed {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) : r.outcome = .closed := h.1

theorem DescribesComponent.path {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) (L : CurvePeriod (tiling σ) e₀) :
    r.path.reverse = (List.range L.length).map (fun k =>
      (⟨(tiling σ).curveGraph.power k e₀, tiling σ ((tiling σ).curveGraph.power k e₀).cell⟩ : Visit)) :=
  h.2.1 L

theorem DescribesComponent.mem {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) (v : Visit) :
    v ∈ r.path ↔ (TruchetOrientation.isEntry v.state = true ∧ (tiling σ).CurveConnected e₀ v.state ∧
      v.tile = tiling σ v.state.cell) :=
  h.2.2.1 v

theorem DescribesComponent.halfEdge {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) (q : LatticeHalfEdge) :
    (tiling σ).CurveConnected e₀ q ↔ ∃ v ∈ r.path, v.state = q ∨ v.state = (tiling σ).internal q :=
  h.2.2.2.1 q

theorem DescribesComponent.nodup {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) : (r.path.map Visit.state).Nodup := h.2.2.2.2.1

theorem DescribesComponent.arcs {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) (a : StoredArc) :
    a ∈ traceArcs r ↔ arcsOf (tiling σ) ((tiling σ).CurveConnected e₀) a := h.2.2.2.2.2.1 a

theorem DescribesComponent.cells {σ : SymbolField} {e₀ : LatticeHalfEdge} {r : ReplayResult}
    (h : DescribesComponent σ e₀ r) (x : Cell) :
    x ∈ traceCells r ↔ ∃ s, (tiling σ).CurveConnected e₀ ⟨x, s⟩ := h.2.2.2.2.2.2 x

end TurmiteLean.Parity
