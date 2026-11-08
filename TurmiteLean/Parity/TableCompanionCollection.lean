import TurmiteLean.Parity.TableSites
import TurmiteLean.Parity.TableComponentTrace

/-!
# Effective companion tracing, item 2: receipts and the companion arc and cell collections

Item 2 of the m6-companion-tracing commission, second part. The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

* `TableSiteReceipt`: a generated site with the result of tracing its representative (provenance kept).
* `tableSiteReceipts F sites fuel`: one receipt per site, in the sites' order, each representative traced with the
  reviewed `tableTrace` in the same frozen field with the ONE public fuel (`tableSiteReceipts_sites`: the receipts
  list the sites, aligned; `tableSiteReceipts_mem_spec`: provenance).
* `tableOutcomeClosed`, `tableReceiptsClosed`: the Boolean closure test on the recorded outcomes.
* `tableCompanionArcs rs`: every captured arc of every receipt, repetitions KEPT: a component traced through two
  sites contributes its arcs twice, and a cell passed twice by one companion contributes both its arcs; no arc is
  deduplicated. `tableCompanionCells rs`: the captured cells, duplicate-free by the reviewed `dedupCells`; the cell
  deduplication discards no arc (`tableCompanionArcs_cell_mem`, `tableCompanionCells_arc_mem`).

Correspondence, for the sites of a closed origin trace of F (σ = `tableSymbols F`):
* soundness WITHOUT closure of the receipts, so partial unions are sound (`tableSiteReceipts_sound`,
  `tableCompanionArcs_sound`, `tableCompanionCells_sound`);
* completeness when EVERY receipt closed: both directions of the correspondence with `OnCompanion σ` and
  `CompanionCell σ` (`tableCompanionArcs_iff`, `tableCompanionCells_iff`, and `tableCompanionHalfEdge_iff` with the
  entry/exit conversion);
* repetition versus missing coverage: a closed receipt describes its site's component
  (`tableSiteReceipts_describes`); two closed receipts whose sites lie on one component record the same arc set, a
  repetition (`tableSiteReceipts_same_component`); a receipt that did not close is detected by the closure test and is
  an explicit exhaustion with its captured partial path (`tableReceiptsClosed_exists_open`, `tableSiteReceipts_open`,
  `tableSiteReceipts_exhausted_spec`);
* fuel facts for a FIXED site list: stability of closed receipts (`tableSiteReceipts_stable`), a common period bound
  derived from the representation's finite rotor support (`tableSitePeriods_bound`), and closure beyond it
  (`tableSiteReceipts_closed_of_bound`).
-/

namespace TurmiteLean.Parity

/-! ## Item 2: receipts and the companion collections -/

/-- **A site receipt**: the generated site and the result of tracing its representative — provenance kept. -/
structure TableSiteReceipt where
  /-- The generated site: the attachment cell and the entry side of its other arc. -/
  site : Cell × Side
  /-- The trace of the representative, in the same frozen field, with the public fuel. -/
  result : ReplayResult

/-- **The receipts of a site list**: each representative traced in the same frozen field with the ONE public fuel, in
the sites' order (aligned: the k-th receipt belongs to the k-th site). -/
def tableSiteReceipts (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) : List TableSiteReceipt :=
  sites.map (fun s => ⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩)

/-- The closure test of a recorded outcome. -/
def tableOutcomeClosed : ReplayOutcome → Bool
  | .closed => true
  | .exhausted _ => false
  | .missing _ => false

/-- **Every receipt closed** — a Boolean test on the recorded outcomes, no classical decision. -/
def tableReceiptsClosed (rs : List TableSiteReceipt) : Bool := rs.all (fun rc => tableOutcomeClosed rc.result.outcome)

/-- **The companion ARC collection**: every captured arc of every receipt, repetitions KEPT (a component traced from
two sites contributes its arcs twice; a cell passed twice by one companion contributes both its arcs). -/
def tableCompanionArcs (rs : List TableSiteReceipt) : List StoredArc := rs.flatMap (fun rc => traceArcs rc.result)

/-- **The companion CELL collection**, duplicate-free (cells only; no arc is discarded by this deduplication). -/
def tableCompanionCells (rs : List TableSiteReceipt) : List Cell :=
  dedupCells (rs.flatMap (fun rc => traceCells rc.result))

/-! ### Readers -/

theorem mem_tableSiteReceipts (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) (rc : TableSiteReceipt) :
    rc ∈ tableSiteReceipts F sites fuel ↔ ∃ s ∈ sites, rc = ⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩ := by
  show rc ∈ sites.map (fun s => (⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩ : TableSiteReceipt)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- **Provenance of a receipt**: its site is a listed site and its result is the trace of that site's
representative with the public fuel. -/
theorem tableSiteReceipts_mem_spec (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) (rc : TableSiteReceipt)
    (hrc : rc ∈ tableSiteReceipts F sites fuel) :
    rc.site ∈ sites ∧ rc.result = tableTrace F ⟨rc.site.1, rc.site.2⟩ fuel := by
  obtain ⟨s, hs, rfl⟩ := (mem_tableSiteReceipts F sites fuel rc).mp hrc
  exact ⟨hs, rfl⟩

theorem tableSiteReceipts_length (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) :
    (tableSiteReceipts F sites fuel).length = sites.length := by
  show (sites.map (fun s => (⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩ : TableSiteReceipt))).length = sites.length
  rw [List.length_map]

/-- **Alignment**: the receipts list the sites, in order. -/
theorem tableSiteReceipts_sites (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) :
    (tableSiteReceipts F sites fuel).map TableSiteReceipt.site = sites := by
  induction sites with
  | nil => rfl
  | cons s sites ih => exact congrArg (s :: ·) ih

/-- **Extensionality**: tables decoding to the same field give the same receipts. -/
theorem tableSiteReceipts_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x)
    (sites : List (Cell × Side)) (fuel : Nat) : tableSiteReceipts F sites fuel = tableSiteReceipts G sites fuel := by
  show sites.map (fun s => (⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩ : TableSiteReceipt)) =
    sites.map (fun s => (⟨s, tableTrace G ⟨s.1, s.2⟩ fuel⟩ : TableSiteReceipt))
  apply List.map_congr_left
  intro s _
  exact congrArg (TableSiteReceipt.mk s) (tableTrace_ext F G h ⟨s.1, s.2⟩ fuel)

theorem tableOutcomeClosed_iff (o : ReplayOutcome) : tableOutcomeClosed o = true ↔ o = .closed := by
  cases o with
  | closed => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | exhausted e =>
    constructor
    · intro h
      change false = true at h
      cases h
    · intro h
      cases h
  | missing e =>
    constructor
    · intro h
      change false = true at h
      cases h
    · intro h
      cases h

theorem tableReceiptsClosed_iff (rs : List TableSiteReceipt) :
    tableReceiptsClosed rs = true ↔ ∀ rc ∈ rs, rc.result.outcome = .closed := by
  show rs.all (fun rc => tableOutcomeClosed rc.result.outcome) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h rc hrc
    exact (tableOutcomeClosed_iff _).mp (h rc hrc)
  · intro h rc hrc
    exact (tableOutcomeClosed_iff _).mpr (h rc hrc)

/-- The empty receipt list is closed. -/
theorem tableReceiptsClosed_nil : tableReceiptsClosed [] = true := rfl

/-- A failed closure test exhibits a receipt that did not close (missing coverage, detected). -/
theorem tableReceiptsClosed_exists_open (rs : List TableSiteReceipt) (h : tableReceiptsClosed rs = false) :
    ∃ rc ∈ rs, rc.result.outcome ≠ .closed := by
  apply Classical.byContradiction
  intro hno
  have hall : tableReceiptsClosed rs = true := (tableReceiptsClosed_iff rs).mpr (fun rc hrc =>
    Classical.byContradiction (fun hne => hno ⟨rc, hrc, hne⟩))
  rw [hall] at h
  cases h

/-- A receipt that did not close is an explicit exhaustion that recorded exactly `fuel` visits. -/
theorem tableSiteReceipts_open (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat) (rc : TableSiteReceipt)
    (hrc : rc ∈ tableSiteReceipts F sites fuel) (h : rc.result.outcome ≠ .closed) :
    ∃ e, rc.result.outcome = .exhausted e ∧ rc.result.path.length = fuel := by
  obtain ⟨s, _, rfl⟩ := (mem_tableSiteReceipts F sites fuel rc).mp hrc
  rcases tableTraceFrom_outcome F ⟨s.1, s.2⟩ fuel ⟨s.1, s.2⟩ [] with hcl | ⟨e, he⟩
  · exact absurd hcl h
  · exact ⟨e, he, (tableTrace_exhausted_spec F ⟨s.1, s.2⟩ fuel e he).2⟩

/-- **An exhausted receipt retains its captured partial path**: the first `fuel` directed states of the
representative's orbit with their frozen tiles; the terminal state is the `fuel`-th iterate. -/
theorem tableSiteReceipts_exhausted_spec (F : SymbolTable) (sites : List (Cell × Side)) (fuel : Nat)
    (rc : TableSiteReceipt) (hrc : rc ∈ tableSiteReceipts F sites fuel) (e : LatticeHalfEdge)
    (he : rc.result.outcome = .exhausted e) :
    rc.result = tableTrace F ⟨rc.site.1, rc.site.2⟩ fuel ∧
      e = (tiling (tableSymbols F)).curveGraph.power fuel ⟨rc.site.1, rc.site.2⟩ ∧ rc.result.path.length = fuel ∧
      rc.result.path.reverse = (List.range fuel).map (fun k =>
        tableVisit F ((tiling (tableSymbols F)).curveGraph.power k ⟨rc.site.1, rc.site.2⟩)) := by
  obtain ⟨s, _, rfl⟩ := (mem_tableSiteReceipts F sites fuel rc).mp hrc
  obtain ⟨h1, h2⟩ := tableTrace_exhausted_spec F ⟨s.1, s.2⟩ fuel e he
  exact ⟨rfl, h1, h2, tableTrace_exhausted_path F ⟨s.1, s.2⟩ fuel e he⟩

/-- **Stability of closed receipts**: if every receipt closed at `fuel`, the receipts at any larger fuel are the same. -/
theorem tableSiteReceipts_stable (F : SymbolTable) (sites : List (Cell × Side)) {fuel fuel' : Nat}
    (hall : tableReceiptsClosed (tableSiteReceipts F sites fuel) = true) (hle : fuel ≤ fuel') :
    tableSiteReceipts F sites fuel' = tableSiteReceipts F sites fuel := by
  show sites.map (fun s => (⟨s, tableTrace F ⟨s.1, s.2⟩ fuel'⟩ : TableSiteReceipt)) =
    sites.map (fun s => (⟨s, tableTrace F ⟨s.1, s.2⟩ fuel⟩ : TableSiteReceipt))
  apply List.map_congr_left
  intro s hs
  have hcl : (tableTrace F ⟨s.1, s.2⟩ fuel).outcome = .closed :=
    (tableReceiptsClosed_iff _).mp hall _ ((mem_tableSiteReceipts F sites fuel _).mpr ⟨s, hs, rfl⟩)
  exact congrArg (TableSiteReceipt.mk s) (tableTrace_stable F ⟨s.1, s.2⟩ hcl hle)

/-- **A common period bound over a FIXED finite site list**: every representative's component is finite (derived
from the representation's finite rotor support), so each has a minimal positive period, and finitely many periods
have a common bound. -/
theorem tableSitePeriods_bound (F : SymbolTable) (sites : List (Cell × Side)) :
    ∃ M, ∀ s ∈ sites, ∃ L : CurvePeriod (tiling (tableSymbols F)) ⟨s.1, s.2⟩, L.length ≤ M := by
  induction sites with
  | nil => exact ⟨0, fun s hs => by cases hs⟩
  | cons s sites ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨L⟩ := exists_curvePeriod (tiling (tableSymbols F)) ⟨s.1, s.2⟩ (tableSymbols_componentFinite F _)
    refine ⟨max L.length M, fun s' hs' => ?_⟩
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact ⟨L, Nat.le_max_left _ _⟩
    · obtain ⟨L', hL'⟩ := hM s' hs'
      exact ⟨L', Nat.le_trans hL' (Nat.le_max_right _ _)⟩

/-- Fuel beyond a common period bound closes every receipt. -/
theorem tableSiteReceipts_closed_of_bound (F : SymbolTable) (sites : List (Cell × Side)) {M fuel : Nat}
    (hM : ∀ s ∈ sites, ∃ L : CurvePeriod (tiling (tableSymbols F)) ⟨s.1, s.2⟩, L.length ≤ M) (hf : M ≤ fuel) :
    tableReceiptsClosed (tableSiteReceipts F sites fuel) = true := by
  rw [tableReceiptsClosed_iff]
  intro rc hrc
  obtain ⟨s, hs, rfl⟩ := (mem_tableSiteReceipts F sites fuel rc).mp hrc
  obtain ⟨L, hL⟩ := hM s hs
  show (tableTrace F ⟨s.1, s.2⟩ fuel).outcome = .closed
  rw [tableTrace_closed_of_period F L (Nat.le_trans hL hf)]

theorem mem_tableCompanionArcs (rs : List TableSiteReceipt) (a : StoredArc) :
    a ∈ tableCompanionArcs rs ↔ ∃ rc ∈ rs, a ∈ traceArcs rc.result := by
  show a ∈ rs.flatMap (fun rc => traceArcs rc.result) ↔ _
  rw [List.mem_flatMap]

theorem mem_tableCompanionCells (rs : List TableSiteReceipt) (x : Cell) :
    x ∈ tableCompanionCells rs ↔ ∃ rc ∈ rs, x ∈ traceCells rc.result := by
  show x ∈ dedupCells (rs.flatMap (fun rc => traceCells rc.result)) ↔ _
  rw [mem_dedupCells, List.mem_flatMap]

theorem tableCompanionCells_nodup (rs : List TableSiteReceipt) : (tableCompanionCells rs).Nodup :=
  dedupCells_nodup _

/-- The cell of every collected arc is a collected cell. -/
theorem tableCompanionArcs_cell_mem (rs : List TableSiteReceipt) (a : StoredArc) (ha : a ∈ tableCompanionArcs rs) :
    a.cell ∈ tableCompanionCells rs := by
  obtain ⟨rc, hrc, harc⟩ := (mem_tableCompanionArcs rs a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_traceArcs _ a).mp harc
  exact (mem_tableCompanionCells rs _).mpr ⟨rc, hrc, (mem_traceCells _ _).mpr ⟨v, hv, rfl⟩⟩

/-- Every collected cell carries a collected arc (the cell deduplication discards no arc). -/
theorem tableCompanionCells_arc_mem (rs : List TableSiteReceipt) (x : Cell) (hx : x ∈ tableCompanionCells rs) :
    ∃ a ∈ tableCompanionArcs rs, a.cell = x := by
  obtain ⟨rc, hrc, hxc⟩ := (mem_tableCompanionCells rs x).mp hx
  obtain ⟨v, hv, rfl⟩ := (mem_traceCells _ x).mp hxc
  exact ⟨v.arc, (mem_tableCompanionArcs rs _).mpr ⟨rc, hrc, (mem_traceArcs _ _).mpr ⟨v, hv, rfl⟩⟩, rfl⟩

/-! ### Correspondence with the attached companions -/

/-- **Soundness, closure NOT needed**: every recorded visit of every receipt (closed or exhausted) lies on an attached
companion, with the frozen tile of its cell — partial unions are sound. -/
theorem tableSiteReceipts_sound (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed) (rc : TableSiteReceipt)
    (hrc : rc ∈ tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) (v : Visit)
    (hv : v ∈ rc.result.path) :
    OnCompanion (tableSymbols F) v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell := by
  obtain ⟨⟨x, u⟩, hs, rfl⟩ := (mem_tableSiteReceipts F _ fuel rc).mp hrc
  obtain ⟨hconn, htile⟩ := tableTrace_mem_connected F ⟨x, u⟩ fuel v hv
  exact ⟨⟨x, u, tableSites_sound F fuel₀ hc x u hs, hconn⟩, htile⟩

/-- Every collected arc is a registered arc of an attached companion (no closure needed). -/
theorem tableCompanionArcs_sound (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed) (a : StoredArc)
    (ha : a ∈ tableCompanionArcs (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel)) :
    arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a := by
  obtain ⟨rc, hrc, harc⟩ := (mem_tableCompanionArcs _ a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_traceArcs _ a).mp harc
  obtain ⟨hon, htile⟩ := tableSiteReceipts_sound F fuel₀ fuel hc rc hrc v hv
  refine ⟨v.state.side, hon, ?_⟩
  show v.tile.corner v.state.side = (tiling (tableSymbols F) v.state.cell).corner v.state.side
  rw [htile]

/-- Every collected cell is a companion cell (no closure needed). -/
theorem tableCompanionCells_sound (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed) (x : Cell)
    (hx : x ∈ tableCompanionCells (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel)) :
    CompanionCell (tableSymbols F) x := by
  obtain ⟨rc, hrc, hxc⟩ := (mem_tableCompanionCells _ x).mp hx
  obtain ⟨v, hv, rfl⟩ := (mem_traceCells _ x).mp hxc
  exact ⟨v.state.side, (tableSiteReceipts_sound F fuel₀ fuel hc rc hrc v hv).1⟩

/-- **Completeness when every receipt closed**: every registered arc of every attached companion is collected. -/
theorem tableCompanionArcs_complete (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed)
    (hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true)
    (a : StoredArc) (ha : arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a) :
    a ∈ tableCompanionArcs (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) := by
  obtain ⟨s, hs, hcor⟩ := ha
  obtain ⟨⟨x, u⟩, hxu, hconn⟩ := (tableSites_onCompanion_iff F fuel₀ hc ⟨a.cell, s⟩).mp hs
  have hrc : (⟨(x, u), tableTrace F ⟨x, u⟩ fuel⟩ : TableSiteReceipt) ∈
      tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel :=
    (mem_tableSiteReceipts F _ fuel _).mpr ⟨(x, u), hxu, rfl⟩
  have hcl : (tableTrace F ⟨x, u⟩ fuel).outcome = .closed := (tableReceiptsClosed_iff _).mp hall _ hrc
  have hent := tableSites_entry F _ x u hxu
  rw [mem_tableCompanionArcs]
  exact ⟨_, hrc, (tableTrace_closed_arcs F ⟨x, u⟩ fuel hent hcl a).mpr ⟨s, hconn, hcor⟩⟩

/-- **The arc collection is exactly the companion arcs** when every receipt closed. -/
theorem tableCompanionArcs_iff (F : SymbolTable) (fuel₀ fuel : Nat) (hc : (tableOriginTrace F fuel₀).outcome = .closed)
    (hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true)
    (a : StoredArc) :
    a ∈ tableCompanionArcs (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) ↔
      arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a :=
  ⟨tableCompanionArcs_sound F fuel₀ fuel hc a, tableCompanionArcs_complete F fuel₀ fuel hc hall a⟩

/-- **The cell collection is exactly the companion cells** when every receipt closed. -/
theorem tableCompanionCells_iff (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed)
    (hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true)
    (x : Cell) :
    x ∈ tableCompanionCells (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) ↔
      CompanionCell (tableSymbols F) x := by
  constructor
  · exact tableCompanionCells_sound F fuel₀ fuel hc x
  · rintro ⟨s, hs⟩
    have ha : arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F))
        ⟨x, (tiling (tableSymbols F) x).corner s⟩ := ⟨s, hs, rfl⟩
    exact tableCompanionArcs_cell_mem _ _ (tableCompanionArcs_complete F fuel₀ fuel hc hall _ ha)

/-- **Half-edge coverage of the companions, with the entry/exit conversion**: a half-edge lies on an attached
companion iff some receipt recorded it or its in-cell mate (when every receipt closed). -/
theorem tableCompanionHalfEdge_iff (F : SymbolTable) (fuel₀ fuel : Nat)
    (hc : (tableOriginTrace F fuel₀).outcome = .closed)
    (hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel) = true)
    (p : LatticeHalfEdge) :
    OnCompanion (tableSymbols F) p ↔
      ∃ rc ∈ tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel,
        ∃ v ∈ rc.result.path, v.state = p ∨ v.state = (tiling (tableSymbols F)).internal p := by
  constructor
  · intro hp
    obtain ⟨⟨x, u⟩, hxu, hconn⟩ := (tableSites_onCompanion_iff F fuel₀ hc p).mp hp
    have hrc : (⟨(x, u), tableTrace F ⟨x, u⟩ fuel⟩ : TableSiteReceipt) ∈
        tableSiteReceipts F (tableSites F (tableOriginTrace F fuel₀)) fuel :=
      (mem_tableSiteReceipts F _ fuel _).mpr ⟨(x, u), hxu, rfl⟩
    have hcl : (tableTrace F ⟨x, u⟩ fuel).outcome = .closed := (tableReceiptsClosed_iff _).mp hall _ hrc
    have hent := tableSites_entry F _ x u hxu
    obtain ⟨v, hv, hvp⟩ := (tableTrace_closed_halfEdge F ⟨x, u⟩ fuel hent hcl p).mp hconn
    exact ⟨_, hrc, v, hv, hvp⟩
  · rintro ⟨rc, hrc, v, hv, hvp | hvp⟩
    · have h := (tableSiteReceipts_sound F fuel₀ fuel hc rc hrc v hv).1
      rw [hvp] at h
      exact h
    · have h := (tableSiteReceipts_sound F fuel₀ fuel hc rc hrc v hv).1
      rw [hvp] at h
      have h2 := onCompanion_internal h
      rw [Configuration.internal_involutive] at h2
      exact h2

/-- **A closed receipt describes the component of its site** (the site representative is an entry half-edge for
the sites of ANY recorded result, `tableSites_entry`, so no closure of the origin trace is needed here). -/
theorem tableSiteReceipts_describes (F : SymbolTable) (r : ReplayResult) (fuel : Nat) (rc : TableSiteReceipt)
    (hrc : rc ∈ tableSiteReceipts F (tableSites F r) fuel) (hclosed : rc.result.outcome = .closed) :
    DescribesComponent (tableSymbols F) ⟨rc.site.1, rc.site.2⟩ rc.result := by
  obtain ⟨⟨x, u⟩, hs, rfl⟩ := (mem_tableSiteReceipts F _ fuel rc).mp hrc
  exact tableTrace_describesComponent F ⟨x, u⟩ fuel (tableSites_entry F _ x u hs) hclosed

/-- **Repetition, not missing coverage**: two closed receipts whose sites lie on one component record the same arc
set (one companion through two attachment sites). -/
theorem tableSiteReceipts_same_component (F : SymbolTable) (r : ReplayResult) (fuel : Nat)
    (rc rc' : TableSiteReceipt) (hrc : rc ∈ tableSiteReceipts F (tableSites F r) fuel)
    (hrc' : rc' ∈ tableSiteReceipts F (tableSites F r) fuel)
    (h : rc.result.outcome = .closed) (h' : rc'.result.outcome = .closed)
    (hconn : (tiling (tableSymbols F)).CurveConnected ⟨rc.site.1, rc.site.2⟩ ⟨rc'.site.1, rc'.site.2⟩) :
    ∀ a : StoredArc, a ∈ traceArcs rc.result ↔ a ∈ traceArcs rc'.result := by
  intro a
  rw [(tableSiteReceipts_describes F r fuel rc hrc h).arcs a,
    (tableSiteReceipts_describes F r fuel rc' hrc' h').arcs a]
  constructor
  · rintro ⟨s, hs, hcor⟩
    exact ⟨s, (tiling (tableSymbols F)).curveGraph.connected_trans
      ((tiling (tableSymbols F)).curveGraph.connected_symm hconn) hs, hcor⟩
  · rintro ⟨s, hs, hcor⟩
    exact ⟨s, (tiling (tableSymbols F)).curveGraph.connected_trans hconn hs, hcor⟩

end TurmiteLean.Parity
