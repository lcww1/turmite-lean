import TurmiteLean.Parity.TableTrace

/-!
# Effective curve tracing, item 3: termination and the exact outputs of the origin trace

Item 3 of the m6-curve-tracing commission.

**Readers** (operational, on any `ReplayResult`): `tracePassCount r x`, the number of recorded directed states in the
cell x (one per traversed tile arc, so a doubly passed cell counts two); `traceCells r`, the cells of the recorded
states without duplicates (the reviewed `dedupCells`); `traceCountOne r`, the traced cells passed exactly once
(duplicate-free, `traceCountOne_nodup`); `traceArcs r`, the stored arc of each recorded visit.

**Termination.** The origin component of a decoded table is finite (`tableSymbols_finiteOrigin`, from the
representation's finite rotor support), so the reviewed `exists_lap` gives a minimal positive period INSIDE the proof;
`Lap.toCurvePeriod` reads it as a period of the frozen orbit of `axisEdge`, and every fuel beyond it closes
(`tableOriginTrace_exists_fuel`), with stability thereafter (`tableOriginTrace_stable`,
`tableOriginTrace_eventually_stable`). The tracer consumes the public fuel only.

**The exact outputs of a closed origin trace** r (for every table F, with σ = `tableSymbols F`):
* the first directed period: `r.path.reverse` is the itinerary of one period with the frozen tiles
  (`tableOriginTrace_path`, `tableOriginTrace_length`, for every `Lap σ`);
* no repeated directed states (`tableOriginTrace_nodup`) — while a cell may be passed twice
  (`tableOriginTrace_passCount_le_two` from the reviewed `visitCount_le_two`, `tableOriginTrace_passCount_two_iff`);
* the recorded visits are exactly the ENTRY half-edges of Γ(σ) with their frozen tiles (`tableOriginTrace_mem`), and
  the conversion to unrestricted half-edge membership is proved, not assumed: a half-edge lies on Γ(σ) iff it is a
  recorded state or the in-cell mate (`internal`) of one (`tableOriginTrace_halfEdge`);
* the captured arcs are exactly the registered origin-curve arcs `arcsOf (tiling σ) (OnGamma σ)`
  (`tableOriginTrace_arcs`);
* the computed pass count equals `visitCount σ` on EVERY cell, zero off the curve (`tableOriginTrace_passCount`); the
  traced cells are exactly the cells of Γ(σ) (`tableOriginTrace_cells`, `tableOriginTrace_gammaCell`);
* the count-one list is exactly the cells passed once, duplicate-free (`tableOriginTrace_countOne`).

`DescribesOrigin σ r` packages these facts as one proposition (a classical statement about σ, used in theorem
statements only; no operational definition reads it), `tableOriginTrace_describes` proves it for every closed origin
trace, and the accessors `DescribesOrigin.closed` … `DescribesOrigin.cells` read it back.
-/

namespace TurmiteLean.Parity

/-- **The pass count of a cell**: the number of recorded directed states in that cell. -/
def tracePassCount (r : ReplayResult) (x : Cell) : Nat := r.path.countP (fun v => decide (v.state.cell = x))

/-- **The traced cells**: the cells of the recorded states, duplicate-free. -/
def traceCells (r : ReplayResult) : List Cell := dedupCells (r.path.map (fun v => v.state.cell))

/-- **The count-one list**: the traced cells passed exactly once. -/
def traceCountOne (r : ReplayResult) : List Cell := (traceCells r).filter (fun x => decide (tracePassCount r x = 1))

/-- **The captured arcs**: the stored arc of each recorded visit. -/
def traceArcs (r : ReplayResult) : List StoredArc := r.path.map Visit.arc

/-! ## The readers -/

theorem mem_traceCells (r : ReplayResult) (x : Cell) : x ∈ traceCells r ↔ ∃ v ∈ r.path, v.state.cell = x := by
  show x ∈ dedupCells (r.path.map (fun v => v.state.cell)) ↔ _
  rw [mem_dedupCells, List.mem_map]

theorem tracePassCount_pos_iff (r : ReplayResult) (x : Cell) :
    0 < tracePassCount r x ↔ ∃ v ∈ r.path, v.state.cell = x := by
  show 0 < r.path.countP (fun v => decide (v.state.cell = x)) ↔ _
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, of_decide_eq_true h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, decide_eq_true h⟩

theorem mem_traceCells_iff_pos (r : ReplayResult) (x : Cell) : x ∈ traceCells r ↔ 0 < tracePassCount r x :=
  (mem_traceCells r x).trans (tracePassCount_pos_iff r x).symm

/-- Off the traced cells the pass count is zero. -/
theorem tracePassCount_eq_zero (r : ReplayResult) (x : Cell) (h : x ∉ traceCells r) : tracePassCount r x = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => h ((mem_traceCells_iff_pos r x).mpr hp))

theorem mem_traceCountOne (r : ReplayResult) (x : Cell) : x ∈ traceCountOne r ↔ tracePassCount r x = 1 := by
  show x ∈ (traceCells r).filter (fun y => decide (tracePassCount r y = 1)) ↔ _
  rw [List.mem_filter, decide_eq_true_iff, mem_traceCells_iff_pos]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by omega, h⟩

theorem traceCells_nodup (r : ReplayResult) : (traceCells r).Nodup := dedupCells_nodup _

/-- The count-one list is duplicate-free. -/
theorem traceCountOne_nodup (r : ReplayResult) : (traceCountOne r).Nodup :=
  List.Nodup.sublist List.filter_sublist (traceCells_nodup r)

theorem mem_traceArcs (r : ReplayResult) (a : StoredArc) : a ∈ traceArcs r ↔ ∃ v ∈ r.path, a = v.arc := by
  show a ∈ r.path.map Visit.arc ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

/-! ## Laps as curve periods; termination of the origin trace -/

/-- A lap of `σ` is a minimal positive period of the frozen directed orbit of the axis edge. -/
def Lap.toCurvePeriod {σ : SymbolField} (lap : Lap σ) : CurvePeriod (tiling σ) axisEdge :=
  ⟨lap.length, lap.positive, lap.period, lap.minimal⟩

theorem Lap.toCurvePeriod_length {σ : SymbolField} (lap : Lap σ) : lap.toCurvePeriod.length = lap.length := rfl

/-- A lap of any field the table decodes to bounds the fuel needed by the origin trace. -/
theorem tableOriginTrace_closed_of_lap (F : SymbolTable) {σ : SymbolField} (hσ : tableSymbols F = σ) (lap : Lap σ)
    {fuel : Nat} (hf : lap.length ≤ fuel) : (tableOriginTrace F fuel).outcome = .closed := by
  subst hσ
  show (tableTrace F axisEdge fuel).outcome = .closed
  rw [tableTrace_closed_of_period F lap.toCurvePeriod hf]

/-- **Termination of the origin trace for every table**: the period is derived inside the proof. -/
theorem tableOriginTrace_exists_fuel (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel → (tableOriginTrace F fuel).outcome = .closed := by
  obtain ⟨lap⟩ := exists_lap (tableSymbols_finiteOrigin F)
  exact ⟨lap.length, fun fuel hf => tableOriginTrace_closed_of_lap F rfl lap hf⟩

/-- **Stability**: a closed origin trace is reproduced at any larger fuel. -/
theorem tableOriginTrace_stable (F : SymbolTable) {fuel fuel' : Nat}
    (hc : (tableOriginTrace F fuel).outcome = .closed) (hle : fuel ≤ fuel') :
    tableOriginTrace F fuel' = tableOriginTrace F fuel :=
  tableTrace_stable F axisEdge hc hle

theorem tableOriginTrace_closed_eq (F : SymbolTable) (fuel fuel' : Nat)
    (hc : (tableOriginTrace F fuel).outcome = .closed) (hc' : (tableOriginTrace F fuel').outcome = .closed) :
    tableOriginTrace F fuel = tableOriginTrace F fuel' :=
  tableTrace_closed_fuel_eq F axisEdge fuel fuel' hc hc'

theorem tableOriginTrace_eventually_stable (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel →
      (tableOriginTrace F fuel).outcome = .closed ∧ tableOriginTrace F fuel = tableOriginTrace F N :=
  tableTrace_eventually_stable F axisEdge

/-! ## The exact outputs of a closed origin trace -/

/-- **Exact correspondence to the first directed period**: oldest first, the itinerary of one lap with its tiles. -/
theorem tableOriginTrace_path (F : SymbolTable) (fuel : Nat) (lap : Lap (tableSymbols F))
    (hc : (tableOriginTrace F fuel).outcome = .closed) :
    (tableOriginTrace F fuel).path.reverse =
      (List.range lap.length).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) :=
  tableTrace_path_of_period F lap.toCurvePeriod hc

theorem tableOriginTrace_length (F : SymbolTable) (fuel : Nat) (lap : Lap (tableSymbols F))
    (hc : (tableOriginTrace F fuel).outcome = .closed) : (tableOriginTrace F fuel).path.length = lap.length :=
  tableTrace_length_of_period F lap.toCurvePeriod hc

/-- **No repeated directed states** (nor visits). -/
theorem tableOriginTrace_nodup (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed) :
    ((tableOriginTrace F fuel).path.map Visit.state).Nodup ∧ (tableOriginTrace F fuel).path.Nodup := by
  obtain ⟨lap⟩ := exists_lap (tableSymbols_finiteOrigin F)
  exact tableTrace_nodup_of_period F lap.toCurvePeriod hc

/-- **Complete entry coverage with the frozen tiles**: the recorded visits are exactly the entry half-edges of Γ(σ). -/
theorem tableOriginTrace_mem (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (v : Visit) :
    v ∈ (tableOriginTrace F fuel).path ↔
      (TruchetOrientation.isEntry v.state = true ∧ OnGamma (tableSymbols F) v.state ∧
        v.tile = tiling (tableSymbols F) v.state.cell) := by
  obtain ⟨lap⟩ := exists_lap (tableSymbols_finiteOrigin F)
  rw [← List.mem_reverse, tableOriginTrace_path F fuel lap hc, List.mem_map]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨itinerary_entry _ k, itinerary_onGamma _ k, rfl⟩
  · rintro ⟨he, hon, htile⟩
    obtain ⟨n, hn, hne⟩ := (lap.onGamma_entry_iff v.state he).mp hon
    refine ⟨n, List.mem_range.mpr hn, ?_⟩
    show (⟨itinerary (tableSymbols F) n, tableTile F (itinerary (tableSymbols F) n).cell⟩ : Visit) = v
    rw [hne, tableTile_eq, ← htile]

/-- **Complete half-edge coverage, with the entry/exit conversion**: a half-edge lies on Γ(σ) iff it is a recorded
directed state (an entry half-edge) or the in-cell mate of one (an exit half-edge). -/
theorem tableOriginTrace_halfEdge (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (q : LatticeHalfEdge) :
    OnGamma (tableSymbols F) q ↔
      ∃ v ∈ (tableOriginTrace F fuel).path, v.state = q ∨ v.state = (tiling (tableSymbols F)).internal q := by
  constructor
  · intro hq
    cases he : TruchetOrientation.isEntry q with
    | true =>
      exact ⟨⟨q, tiling (tableSymbols F) q.cell⟩, (tableOriginTrace_mem F fuel hc _).mpr ⟨he, hq, rfl⟩, Or.inl rfl⟩
    | false =>
      have he' : TruchetOrientation.isEntry ((tiling (tableSymbols F)).internal q) = true := by
        rw [TruchetOrientation.internal_entry, he]
        rfl
      have hq' : OnGamma (tableSymbols F) ((tiling (tableSymbols F)).internal q) := (onGamma_internal _ q).mpr hq
      exact ⟨⟨(tiling (tableSymbols F)).internal q,
          tiling (tableSymbols F) ((tiling (tableSymbols F)).internal q).cell⟩,
        (tableOriginTrace_mem F fuel hc _).mpr ⟨he', hq', rfl⟩, Or.inr rfl⟩
  · rintro ⟨v, hv, hs | hs⟩
    · obtain ⟨_, hon, _⟩ := (tableOriginTrace_mem F fuel hc v).mp hv
      rw [← hs]
      exact hon
    · obtain ⟨_, hon, _⟩ := (tableOriginTrace_mem F fuel hc v).mp hv
      rw [hs] at hon
      exact (onGamma_internal _ q).mp hon

/-- **Pass counts**: the computed count equals the visit count on EVERY cell — zero off the curve, two at a doubly
passed cell (duplicate cells, distinct directed states). -/
theorem tableOriginTrace_passCount (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : tracePassCount (tableOriginTrace F fuel) x = visitCount (tableSymbols F) x := by
  obtain ⟨lap⟩ := exists_lap (tableSymbols_finiteOrigin F)
  have h : (List.range lap.length).countP (fun k => decide ((itinerary (tableSymbols F) k).cell = x)) =
      visitCount (tableSymbols F) x := lap.occurrences_eq_visitCount x
  show (tableOriginTrace F fuel).path.countP (fun v => decide (v.state.cell = x)) = _
  rw [← List.countP_reverse, tableOriginTrace_path F fuel lap hc, List.countP_map]
  exact h

/-- A cell is passed at most twice (the reviewed `visitCount_le_two`). -/
theorem tableOriginTrace_passCount_le_two (F : SymbolTable) (fuel : Nat)
    (hc : (tableOriginTrace F fuel).outcome = .closed) (x : Cell) : tracePassCount (tableOriginTrace F fuel) x ≤ 2 := by
  rw [tableOriginTrace_passCount F fuel hc x]
  exact visitCount_le_two _ x

/-- A cell is passed twice iff both of its arcs lie on Γ(σ). -/
theorem tableOriginTrace_passCount_two_iff (F : SymbolTable) (fuel : Nat)
    (hc : (tableOriginTrace F fuel).outcome = .closed) (x : Cell) :
    tracePassCount (tableOriginTrace F fuel) x = 2 ↔ ∀ s, OnGamma (tableSymbols F) ⟨x, s⟩ := by
  rw [tableOriginTrace_passCount F fuel hc x]
  exact visitCount_two_iff _ x

/-- The traced cells are exactly the cells of Γ(σ) (positive visit count). -/
theorem tableOriginTrace_cells (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : x ∈ traceCells (tableOriginTrace F fuel) ↔ 0 < visitCount (tableSymbols F) x := by
  rw [mem_traceCells_iff_pos, tableOriginTrace_passCount F fuel hc x]

theorem tableOriginTrace_gammaCell (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : x ∈ traceCells (tableOriginTrace F fuel) ↔ GammaCell (tableSymbols F) x :=
  (tableOriginTrace_cells F fuel hc x).trans (gammaCell_iff _ x).symm

/-- **The count-one list** is exactly the cells passed once (duplicate-free by `traceCountOne_nodup`). -/
theorem tableOriginTrace_countOne (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) : x ∈ traceCountOne (tableOriginTrace F fuel) ↔ visitCount (tableSymbols F) x = 1 := by
  rw [mem_traceCountOne, tableOriginTrace_passCount F fuel hc x]

/-- **The captured arcs are exactly the registered origin-curve arcs.** -/
theorem tableOriginTrace_arcs (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (a : StoredArc) :
    a ∈ traceArcs (tableOriginTrace F fuel) ↔ arcsOf (tiling (tableSymbols F)) (OnGamma (tableSymbols F)) a := by
  rw [mem_traceArcs]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hon, htile⟩ := (tableOriginTrace_mem F fuel hc v).mp hv
    refine ⟨v.state.side, hon, ?_⟩
    show v.tile.corner v.state.side = (tiling (tableSymbols F) v.state.cell).corner v.state.side
    rw [htile]
  · rintro ⟨s, hs, hcor⟩
    have hs' : OnGamma (tableSymbols F)
        ⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩ :=
      (onGamma_arcEntry _ a.cell s).mpr hs
    have he' : TruchetOrientation.isEntry
        (⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩ : LatticeHalfEdge) = true := by
      rw [isEntry_eq']
      exact arcEntry_entry _ _ s
    refine ⟨⟨⟨a.cell, arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s⟩,
      tiling (tableSymbols F) a.cell⟩, (tableOriginTrace_mem F fuel hc _).mpr ⟨he', hs', rfl⟩, ?_⟩
    have hcorner : (tiling (tableSymbols F) a.cell).corner
        (arcEntry (oddColour a.cell) (tiling (tableSymbols F) a.cell) s) =
        (tiling (tableSymbols F) a.cell).corner s := by
      rcases arcEntry_mem (oddColour a.cell) (tiling (tableSymbols F) a.cell) s with h | h
      · rw [h]
      · rw [h, Tile.partner_same_corner]
    show a = (⟨a.cell, _⟩ : StoredArc)
    rw [hcorner, ← hcor]

/-! ## The package -/

/-- **A trace describes the origin curve Γ(σ)**: closed; oldest first it is the first directed period with the frozen
tiles; its visits are exactly the entry half-edges of Γ(σ) with their tiles; a half-edge lies on Γ(σ) iff it is a
recorded state or the in-cell mate of one; no directed state repeats; the pass count is the visit count on every
cell; the count-one list is exactly the cells passed once and is duplicate-free; the arcs are the registered arcs of
Γ(σ); the traced cells are the cells of Γ(σ). A classical proposition, for theorem statements only. -/
def DescribesOrigin (σ : SymbolField) (r : ReplayResult) : Prop :=
  r.outcome = .closed ∧
    (∀ lap : Lap σ, r.path.reverse =
      (List.range lap.length).map (fun k => (⟨itinerary σ k, tiling σ (itinerary σ k).cell⟩ : Visit))) ∧
    (∀ v : Visit, v ∈ r.path ↔
      (TruchetOrientation.isEntry v.state = true ∧ OnGamma σ v.state ∧ v.tile = tiling σ v.state.cell)) ∧
    (∀ q : LatticeHalfEdge, OnGamma σ q ↔ ∃ v ∈ r.path, v.state = q ∨ v.state = (tiling σ).internal q) ∧
    (r.path.map Visit.state).Nodup ∧
    (∀ x : Cell, tracePassCount r x = visitCount σ x) ∧
    (∀ x : Cell, x ∈ traceCountOne r ↔ visitCount σ x = 1) ∧
    (traceCountOne r).Nodup ∧
    (∀ a : StoredArc, a ∈ traceArcs r ↔ arcsOf (tiling σ) (OnGamma σ) a) ∧
    (∀ x : Cell, x ∈ traceCells r ↔ 0 < visitCount σ x)

/-- **Every closed origin trace describes Γ of its decoded field.** -/
theorem tableOriginTrace_describes (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed) :
    DescribesOrigin (tableSymbols F) (tableOriginTrace F fuel) :=
  ⟨hc, fun lap => tableOriginTrace_path F fuel lap hc, tableOriginTrace_mem F fuel hc,
    tableOriginTrace_halfEdge F fuel hc, (tableOriginTrace_nodup F fuel hc).1, tableOriginTrace_passCount F fuel hc,
    tableOriginTrace_countOne F fuel hc, traceCountOne_nodup _, tableOriginTrace_arcs F fuel hc,
    tableOriginTrace_cells F fuel hc⟩

/-- The description depends on the field only. -/
theorem describesOrigin_congr {σ σ' : SymbolField} (h : σ = σ') {r : ReplayResult} (hd : DescribesOrigin σ r) :
    DescribesOrigin σ' r :=
  h ▸ hd

theorem DescribesOrigin.closed {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) :
    r.outcome = .closed := h.1

theorem DescribesOrigin.path {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (lap : Lap σ) :
    r.path.reverse = (List.range lap.length).map (fun k => (⟨itinerary σ k, tiling σ (itinerary σ k).cell⟩ : Visit)) :=
  h.2.1 lap

theorem DescribesOrigin.mem {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (v : Visit) :
    v ∈ r.path ↔ (TruchetOrientation.isEntry v.state = true ∧ OnGamma σ v.state ∧ v.tile = tiling σ v.state.cell) :=
  h.2.2.1 v

theorem DescribesOrigin.halfEdge {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (q : LatticeHalfEdge) :
    OnGamma σ q ↔ ∃ v ∈ r.path, v.state = q ∨ v.state = (tiling σ).internal q :=
  h.2.2.2.1 q

theorem DescribesOrigin.nodup {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) :
    (r.path.map Visit.state).Nodup := h.2.2.2.2.1

theorem DescribesOrigin.passCount {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (x : Cell) :
    tracePassCount r x = visitCount σ x := h.2.2.2.2.2.1 x

theorem DescribesOrigin.countOne {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (x : Cell) :
    x ∈ traceCountOne r ↔ visitCount σ x = 1 := h.2.2.2.2.2.2.1 x

theorem DescribesOrigin.countOne_nodup {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) :
    (traceCountOne r).Nodup := h.2.2.2.2.2.2.2.1

theorem DescribesOrigin.arcs {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (a : StoredArc) :
    a ∈ traceArcs r ↔ arcsOf (tiling σ) (OnGamma σ) a := h.2.2.2.2.2.2.2.2.1 a

theorem DescribesOrigin.cells {σ : SymbolField} {r : ReplayResult} (h : DescribesOrigin σ r) (x : Cell) :
    x ∈ traceCells r ↔ 0 < visitCount σ x := h.2.2.2.2.2.2.2.2.2 x

end TurmiteLean.Parity
