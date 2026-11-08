import TurmiteLean.Parity.TableCompanions
import TurmiteLean.Parity.TablePipeline
import TurmiteLean.Parity.StageRecord

/-!
# Effective companion tracing, item 5: the fossil collection and the exact Π domain

Item 5 of the m6-companion-tracing commission. The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

The reviewed two-curve pipeline is extended additively (`tableFossilPipeline`): on a complete `tablePipeline` run
(r₁, F₁, r₂) the sites of the SECOND origin curve are generated from the CAPTURED trace r₂ with the computed lap
table F₁ (`tableSites F₁ r₂`) and traced over F₁ with the same public fuel.

**Timestamps.** r₁ belongs to σ = `tableSymbols F`; F₁, r₂, the sites, the receipts and the fossil geometry belong to
`lapSymbols σ`; the fossils are `OnCompanion (lapSymbols σ)`, traced in that field, before its next lap (no lap of F₁
is computed); the stored parity associated with the Π domain is σ's (`stageRecord`'s π field;
`tableFossilPipeline_pi_parity` names that field, and no parity is recovered or computed).

**The Π list.** `tablePiList r₁ r₂ rs`: the complete fossil cell collection with the cells on EITHER captured origin
curve removed, two exclusions, both by the computed pass counts of r₁ and r₂; no cover, visited set or membership
decision is read, and Π is not assumed to lie in the visited set or in either support cover. It is duplicate-free
and, on a complete run, EXACTLY the Π domain of `stageRecord σ V` for EVERY V, in both directions
(`tableFossilPipeline_piDom`), with the arc and cell identifications derived through the reviewed definitions
(`arcHalfEdges_arcsOf`, `onCompanion_mateClosed`, `onGamma_mateClosed`, `originCell_iff`). The record's arc fields
arcs0, arcs1 and arcsFos are the three captured collections (`tableFossilPipeline_record_arcs`); the field arcsAtt
(the companions of σ itself) is NOT traced here and is not claimed.

**Branches.** `firstIncomplete` and `secondIncomplete` propagate the reviewed pipeline's failures with their evidence;
`fossilsIncomplete` is the new companion-exhaustion branch (executed: both origin traces and one companion trace per
site), sound and uncertified, with no Π list (`tableFossilPipeline_fossilsIncomplete_spec`); `complete` carries
everything (`tableFossilPipeline_complete_spec`). Sufficient fuel (non-circular: the reviewed pipeline's stable
complete run fixes the second curve and its site list, then a common period bound over that fixed family), stability
and decoded-field extensionality (`FossilEquiv` compares decoded next tables, never the differently indexed tables)
are proved for the complete construction.
-/

namespace TurmiteLean.Parity

/-! ## Item 5: the fossil collection and the exact Π list -/

/-- **The outcome of the fossil pipeline.** -/
inductive TableFossilOutcome where
  /-- The first origin trace did not close (executed: that trace only). -/
  | firstIncomplete (trace₁ : ReplayResult)
  /-- The lap table was formed; the second origin trace did not close (executed: both origin traces). -/
  | secondIncomplete (trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)
  /-- Both origin traces closed; the sites of the SECOND curve were generated and traced in the lap table's field
  with the same fuel; some receipt is exhausted: everything computed is retained, no Π list is formed. (Executed:
  both origin traces and one companion trace per site.) -/
  | fossilsIncomplete (trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)
      (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)
  /-- Everything closed: the two origin traces, the lap table, the sites, the receipts and the Π list. (Executed:
  both origin traces and one companion trace per site.) -/
  | complete (trace₁ : ReplayResult) (next : SymbolTable) (trace₂ : ReplayResult)
      (sites : List (Cell × Side)) (receipts : List TableSiteReceipt) (pi : List Cell)

/-- **The Π cell list**: the fossil cells passed by NEITHER captured origin curve — two exclusions, both by the
computed pass counts (no list-membership decision, no visited set, no cover). -/
def tablePiList (r₁ r₂ : ReplayResult) (rs : List TableSiteReceipt) : List Cell :=
  (tableCompanionCells rs).filter (fun x => decide (tracePassCount r₁ x = 0) && decide (tracePassCount r₂ x = 0))

/-- **The fossil pipeline**: the reviewed two-curve pipeline, then the companions attached by the lap of the lap
table's field — generated from the CAPTURED second origin trace r₂ and traced over the COMPUTED lap table F₁ with
the same fuel. Timestamps: r₁ belongs to σ; F₁, r₂, the sites, the receipts and the fossils belong to
`lapSymbols σ` (the fossils are the companions of `lapSymbols σ`, traced in that field, before its next lap — no lap
of F₁ is computed); the stored parity associated with the Π domain is σ's (`stageRecord`'s π field). -/
def tableFossilPipeline (F : SymbolTable) (fuel : Nat) : TableFossilOutcome :=
  match tablePipeline F fuel with
  | .firstIncomplete r₁ => .firstIncomplete r₁
  | .secondIncomplete r₁ F₁ r₂ => .secondIncomplete r₁ F₁ r₂
  | .complete r₁ F₁ r₂ =>
    match tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) with
    | true => .complete r₁ F₁ r₂ (tableSites F₁ r₂) (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)
        (tablePiList r₁ r₂ (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel))
    | false => .fossilsIncomplete r₁ F₁ r₂ (tableSites F₁ r₂) (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)

/-! ### Readers -/

theorem mem_tablePiList (r₁ r₂ : ReplayResult) (rs : List TableSiteReceipt) (x : Cell) :
    x ∈ tablePiList r₁ r₂ rs ↔
      x ∈ tableCompanionCells rs ∧ tracePassCount r₁ x = 0 ∧ tracePassCount r₂ x = 0 := by
  show x ∈ (tableCompanionCells rs).filter
      (fun x => decide (tracePassCount r₁ x = 0) && decide (tracePassCount r₂ x = 0)) ↔ _
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

/-- The Π list is duplicate-free. -/
theorem tablePiList_nodup (r₁ r₂ : ReplayResult) (rs : List TableSiteReceipt) : (tablePiList r₁ r₂ rs).Nodup :=
  List.Nodup.sublist List.filter_sublist (tableCompanionCells_nodup rs)

/-- The cells carrying a registered arc of a mate-closed set are the cells of the set. -/
theorem arcCells_arcsOf (T : Configuration) (P : LatticeHalfEdge → Prop) (hP : MateClosed T P) (x : Cell) :
    ArcCells (arcHalfEdges (arcsOf T P)) x ↔ ∃ s, P ⟨x, s⟩ := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (arcHalfEdges_arcsOf T P hP ⟨x, s⟩).mp hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (arcHalfEdges_arcsOf T P hP ⟨x, s⟩).mpr hs⟩

/-- **The Π theorem from its ingredients**: if r₁ describes Γ(σ), r₂ describes Γ(lapSymbols σ) and the cell
collection is exactly the companion cells of `lapSymbols σ`, the Π list is exactly the Π domain of the stage record
`stageRecord σ V`, for EVERY V — both directions; the two exclusions are read from the computed pass counts. -/
theorem tablePiList_piDom (σ : SymbolField) (r₁ r₂ : ReplayResult) (rs : List TableSiteReceipt)
    (hd₁ : DescribesOrigin σ r₁) (hd₂ : DescribesOrigin (lapSymbols σ) r₂)
    (hcells : ∀ x, x ∈ tableCompanionCells rs ↔ CompanionCell (lapSymbols σ) x) (V : Cell → Bool) (x : Cell) :
    x ∈ tablePiList r₁ r₂ rs ↔ (stageRecord σ V).erase.PiDom x := by
  have hfos : ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ)))) x ↔
      x ∈ tableCompanionCells rs :=
    (arcCells_arcsOf _ _ (onCompanion_mateClosed _) x).trans (hcells x).symm
  have h0 : ArcCells (arcHalfEdges (arcsOf (tiling σ) (OnGamma σ))) x ↔ 0 < tracePassCount r₁ x := by
    rw [arcCells_arcsOf _ _ (onGamma_mateClosed _) x, originCell_iff, ← hd₁.passCount x]
  have h1 : ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ)))) x ↔
      0 < tracePassCount r₂ x := by
    rw [arcCells_arcsOf _ _ (onGamma_mateClosed _) x, originCell_iff, ← hd₂.passCount x]
  rw [mem_tablePiList]
  show _ ↔ (ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnCompanion (lapSymbols σ)))) x ∧
    ¬ ArcCells (arcHalfEdges (arcsOf (tiling σ) (OnGamma σ))) x ∧
    ¬ ArcCells (arcHalfEdges (arcsOf (tiling (lapSymbols σ)) (OnGamma (lapSymbols σ)))) x)
  rw [hfos, h0, h1]
  constructor
  · rintro ⟨hx, hz₁, hz₂⟩
    exact ⟨hx, by omega, by omega⟩
  · rintro ⟨hx, hz₁, hz₂⟩
    exact ⟨hx, by omega, by omega⟩

/-! ### The case equations -/

theorem tableFossilPipeline_eq_complete (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (hp : tablePipeline F fuel = .complete r₁ F₁ r₂)
    (hall : tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) = true) :
    tableFossilPipeline F fuel = .complete r₁ F₁ r₂ (tableSites F₁ r₂) (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)
      (tablePiList r₁ r₂ (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel)) := by
  delta tableFossilPipeline
  rw [hp]
  dsimp only
  rw [hall]

theorem tableFossilPipeline_eq_fossilsIncomplete (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (hp : tablePipeline F fuel = .complete r₁ F₁ r₂)
    (hnot : tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) = false) :
    tableFossilPipeline F fuel =
      .fossilsIncomplete r₁ F₁ r₂ (tableSites F₁ r₂) (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) := by
  delta tableFossilPipeline
  rw [hp]
  dsimp only
  rw [hnot]

theorem tableFossilPipeline_eq_firstIncomplete (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (hp : tablePipeline F fuel = .firstIncomplete r₁) : tableFossilPipeline F fuel = .firstIncomplete r₁ := by
  delta tableFossilPipeline
  rw [hp]

theorem tableFossilPipeline_eq_secondIncomplete (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (hp : tablePipeline F fuel = .secondIncomplete r₁ F₁ r₂) :
    tableFossilPipeline F fuel = .secondIncomplete r₁ F₁ r₂ := by
  delta tableFossilPipeline
  rw [hp]

/-- The fossil pipeline completes exactly when the two-curve pipeline completes and every fossil receipt closes. -/
theorem tableFossilPipeline_complete_iff (F : SymbolTable) (fuel : Nat) :
    (∃ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) ↔
      ∃ r₁ F₁ r₂, tablePipeline F fuel = .complete r₁ F₁ r₂ ∧
        tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) = true := by
  constructor
  · rintro ⟨r₁, F₁, r₂, sites, rs, pi, h⟩
    cases hp : tablePipeline F fuel with
    | firstIncomplete r₁' =>
      rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁' hp] at h
      cases h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁' F₁' r₂' hp] at h
      cases h
    | complete r₁' F₁' r₂' =>
      cases hb : tableReceiptsClosed (tableSiteReceipts F₁' (tableSites F₁' r₂') fuel) with
      | true => exact ⟨r₁', F₁', r₂', rfl, hb⟩
      | false =>
        rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁' F₁' r₂' hp hb] at h
        cases h
  · rintro ⟨r₁, F₁, r₂, hp, hall⟩
    exact ⟨_, _, _, _, _, _, tableFossilPipeline_eq_complete F fuel r₁ F₁ r₂ hp hall⟩

/-- The components of a complete run. -/
theorem tableFossilPipeline_complete_components (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    tablePipeline F fuel = .complete r₁ F₁ r₂ ∧ sites = tableSites F₁ r₂ ∧ rs = tableSiteReceipts F₁ sites fuel ∧
      tableReceiptsClosed rs = true ∧ pi = tablePiList r₁ r₂ rs := by
  cases hp : tablePipeline F fuel with
  | firstIncomplete r₁' =>
    rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁' hp] at h
    cases h
  | secondIncomplete r₁' F₁' r₂' =>
    rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁' F₁' r₂' hp] at h
    cases h
  | complete r₁' F₁' r₂' =>
    cases hb : tableReceiptsClosed (tableSiteReceipts F₁' (tableSites F₁' r₂') fuel) with
    | true =>
      rw [tableFossilPipeline_eq_complete F fuel r₁' F₁' r₂' hp hb] at h
      cases h
      exact ⟨rfl, rfl, rfl, hb, rfl⟩
    | false =>
      rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁' F₁' r₂' hp hb] at h
      cases h

/-- The components of a run whose fossil receipts did not all close. -/
theorem tableFossilPipeline_fossilsIncomplete_components (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt)
    (h : tableFossilPipeline F fuel = .fossilsIncomplete r₁ F₁ r₂ sites rs) :
    tablePipeline F fuel = .complete r₁ F₁ r₂ ∧ sites = tableSites F₁ r₂ ∧ rs = tableSiteReceipts F₁ sites fuel ∧
      tableReceiptsClosed rs = false := by
  cases hp : tablePipeline F fuel with
  | firstIncomplete r₁' =>
    rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁' hp] at h
    cases h
  | secondIncomplete r₁' F₁' r₂' =>
    rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁' F₁' r₂' hp] at h
    cases h
  | complete r₁' F₁' r₂' =>
    cases hb : tableReceiptsClosed (tableSiteReceipts F₁' (tableSites F₁' r₂') fuel) with
    | true =>
      rw [tableFossilPipeline_eq_complete F fuel r₁' F₁' r₂' hp hb] at h
      cases h
    | false =>
      rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁' F₁' r₂' hp hb] at h
      cases h
      exact ⟨rfl, rfl, rfl, hb⟩

/-! ### The complete run -/

/-- **A complete fossil run**: r₁ describes Γ(σ); the lap table decodes to `lapSymbols σ`; r₂ describes
Γ(lapSymbols σ); the sites are sound attachment sites of the lap of `lapSymbols σ`; every receipt is closed and
describes its site's component in the tiling of `lapSymbols σ`; the arc and cell collections are exactly the fossil
arcs and cells (`OnCompanion (lapSymbols σ)`); and the Π list is duplicate-free and exactly the Π domain of
`stageRecord σ V`, for every V. -/
theorem tableFossilPipeline_complete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧
      DescribesOrigin (lapSymbols (tableSymbols F)) r₂ ∧ sites = tableSites F₁ r₂ ∧
      rs = tableSiteReceipts F₁ sites fuel ∧
      (∀ xu ∈ sites, AttachedAt (lapSymbols (tableSymbols F)) xu.1 xu.2) ∧
      (∀ rc ∈ rs, rc.result.outcome = .closed ∧
        DescribesComponent (lapSymbols (tableSymbols F)) ⟨rc.site.1, rc.site.2⟩ rc.result) ∧
      (∀ a, a ∈ tableCompanionArcs rs ↔
        arcsOf (tiling (lapSymbols (tableSymbols F))) (OnCompanion (lapSymbols (tableSymbols F))) a) ∧
      (∀ x, x ∈ tableCompanionCells rs ↔ CompanionCell (lapSymbols (tableSymbols F)) x) ∧
      pi = tablePiList r₁ r₂ rs ∧ pi.Nodup ∧
      (∀ (V : Cell → Bool) (x : Cell), x ∈ pi ↔ (stageRecord (tableSymbols F) V).erase.PiDom x) := by
  obtain ⟨hp, rfl, rfl, hall, rfl⟩ := tableFossilPipeline_complete_components F fuel r₁ F₁ r₂ sites rs pi h
  obtain ⟨hd₁, hσ₁, hd₂⟩ := tablePipeline_complete_spec F fuel r₁ F₁ r₂ hp
  obtain ⟨_, _, _, hr₂, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ hp
  subst hr₂
  have hcells : ∀ x, x ∈ tableCompanionCells (tableSiteReceipts F₁ (tableSites F₁ (tableOriginTrace F₁ fuel)) fuel) ↔
      CompanionCell (lapSymbols (tableSymbols F)) x := by
    intro x
    rw [← hσ₁]
    exact tableCompanionCells_iff F₁ fuel fuel hc₂ hall x
  refine ⟨hd₁, hσ₁, hd₂, rfl, rfl, ?_, ?_, ?_, hcells, rfl, tablePiList_nodup _ _ _, ?_⟩
  · rintro ⟨x, u⟩ hxu
    rw [← hσ₁]
    exact tableSites_sound F₁ fuel hc₂ x u hxu
  · intro rc hrc
    have hcl := (tableReceiptsClosed_iff _).mp hall rc hrc
    exact ⟨hcl, describesComponent_congr hσ₁ (tableSiteReceipts_describes F₁ _ fuel rc hrc hcl)⟩
  · intro a
    rw [← hσ₁]
    exact tableCompanionArcs_iff F₁ fuel fuel hc₂ hall a
  · intro V x
    exact tablePiList_piDom (tableSymbols F) r₁ _ _ hd₁ hd₂ hcells V x

/-- **The fossil arcs**: the collected arcs are exactly the arcs of the companions attached by the lap of
`lapSymbols σ`, in its tiling. -/
theorem tableFossilPipeline_fossilArcs (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (a : StoredArc) :
    a ∈ tableCompanionArcs rs ↔
      arcsOf (tiling (lapSymbols (tableSymbols F))) (OnCompanion (lapSymbols (tableSymbols F))) a :=
  (tableFossilPipeline_complete_spec F fuel r₁ F₁ r₂ sites rs pi h).2.2.2.2.2.2.2.1 a

/-- **The fossil cells**: the collected cells are exactly the companion cells of `lapSymbols σ`. -/
theorem tableFossilPipeline_fossilCells (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (x : Cell) :
    x ∈ tableCompanionCells rs ↔ CompanionCell (lapSymbols (tableSymbols F)) x :=
  (tableFossilPipeline_complete_spec F fuel r₁ F₁ r₂ sites rs pi h).2.2.2.2.2.2.2.2.1 x

/-- **The exact Π domain**, both directions, for ARBITRARY V: a cell is in the Π list iff it is in the Π domain of
`stageRecord σ V` (fossil cells of `lapSymbols σ` off Γ(σ) and off Γ(lapSymbols σ)). Π is not assumed to lie in the
visited set or in either support cover. -/
theorem tableFossilPipeline_piDom (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (V : Cell → Bool) (x : Cell) :
    x ∈ pi ↔ (stageRecord (tableSymbols F) V).erase.PiDom x :=
  (tableFossilPipeline_complete_spec F fuel r₁ F₁ r₂ sites rs pi h).2.2.2.2.2.2.2.2.2.2.2 V x

/-- The Π list is duplicate-free. -/
theorem tableFossilPipeline_pi_nodup (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) : pi.Nodup :=
  (tableFossilPipeline_complete_spec F fuel r₁ F₁ r₂ sites rs pi h).2.2.2.2.2.2.2.2.2.2.1

/-- **Which field's parity the record stores on Π**: at every listed cell the Π-domain membership holds and the
stage record's stored π field there is the parity of σ = `tableSymbols F` (a name of the field, by its definition;
no parity is recovered or computed from the generated geometry). -/
theorem tableFossilPipeline_pi_parity (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (V : Cell → Bool) (x : Cell) (hx : x ∈ pi) :
    ∃ hx' : (stageRecord (tableSymbols F) V).erase.PiDom x,
      (stageRecord (tableSymbols F) V).π ⟨x, hx'⟩ = parity (tableSymbols F x) :=
  ⟨(tableFossilPipeline_piDom F fuel r₁ F₁ r₂ sites rs pi h V x).mp hx, rfl⟩

/-- **The record's three curve-arc fields are the three captured collections**: arcs0 = the arcs of r₁, arcs1 = the
arcs of r₂, arcsFos = the collected fossil arcs (`arcsAtt`, the companions of σ itself, is not traced here). -/
theorem tableFossilPipeline_record_arcs (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (pi : List Cell)
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (V : Cell → Bool) :
    (∀ a, (stageRecord (tableSymbols F) V).arcs0 a ↔ a ∈ traceArcs r₁) ∧
      (∀ a, (stageRecord (tableSymbols F) V).arcs1 a ↔ a ∈ traceArcs r₂) ∧
      (∀ a, (stageRecord (tableSymbols F) V).arcsFos a ↔ a ∈ tableCompanionArcs rs) := by
  obtain ⟨hd₁, _, hd₂, _, _, _, _, harcs, _⟩ := tableFossilPipeline_complete_spec F fuel r₁ F₁ r₂ sites rs pi h
  exact ⟨fun a => (hd₁.arcs a).symm, fun a => (hd₂.arcs a).symm, fun a => (harcs a).symm⟩

/-! ### The failure branches, with their captured evidence -/

/-- **An incomplete first trace** (executed: that trace only), with its partial evidence. -/
theorem tableFossilPipeline_firstIncomplete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (h : tableFossilPipeline F fuel = .firstIncomplete r₁) :
    tablePipeline F fuel = .firstIncomplete r₁ ∧ r₁ = tableOriginTrace F fuel ∧
      ∃ e, r₁.outcome = .exhausted e ∧ e = itinerary (tableSymbols F) fuel ∧ r₁.path.length = fuel ∧
        r₁.path.reverse = (List.range fuel).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) := by
  have hp : tablePipeline F fuel = .firstIncomplete r₁ := by
    cases hp : tablePipeline F fuel with
    | firstIncomplete r₁' =>
      rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁' hp] at h
      cases h
      rfl
    | secondIncomplete r₁' F₁' r₂' =>
      rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁' F₁' r₂' hp] at h
      cases h
    | complete r₁' F₁' r₂' =>
      cases hb : tableReceiptsClosed (tableSiteReceipts F₁' (tableSites F₁' r₂') fuel) with
      | true =>
        rw [tableFossilPipeline_eq_complete F fuel r₁' F₁' r₂' hp hb] at h
        cases h
      | false =>
        rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁' F₁' r₂' hp hb] at h
        cases h
  exact ⟨hp, tablePipeline_firstIncomplete_spec F fuel r₁ hp⟩

/-- **An incomplete second trace** (executed: both origin traces), with its partial evidence. -/
theorem tableFossilPipeline_secondIncomplete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (h : tableFossilPipeline F fuel = .secondIncomplete r₁ F₁ r₂) :
    tablePipeline F fuel = .secondIncomplete r₁ F₁ r₂ ∧
      DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧
      r₁ = tableOriginTrace F fuel ∧ F₁ = tableLapTable F r₁ ∧ r₂ = tableOriginTrace F₁ fuel ∧
      ∃ e, r₂.outcome = .exhausted e ∧ e = itinerary (tableSymbols F₁) fuel ∧ r₂.path.length = fuel ∧
        r₂.path.reverse = (List.range fuel).map (fun k => tableVisit F₁ (itinerary (tableSymbols F₁) k)) := by
  have hp : tablePipeline F fuel = .secondIncomplete r₁ F₁ r₂ := by
    cases hp : tablePipeline F fuel with
    | firstIncomplete r₁' =>
      rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁' hp] at h
      cases h
    | secondIncomplete r₁' F₁' r₂' =>
      rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁' F₁' r₂' hp] at h
      cases h
      rfl
    | complete r₁' F₁' r₂' =>
      cases hb : tableReceiptsClosed (tableSiteReceipts F₁' (tableSites F₁' r₂') fuel) with
      | true =>
        rw [tableFossilPipeline_eq_complete F fuel r₁' F₁' r₂' hp hb] at h
        cases h
      | false =>
        rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁' F₁' r₂' hp hb] at h
        cases h
  exact ⟨hp, tablePipeline_secondIncomplete_spec F fuel r₁ F₁ r₂ hp⟩

/-- **The companion-exhaustion branch** (executed: both origin traces and one companion trace per site): both origin
traces describe their curves, the lap table decodes to `lapSymbols σ`, the sites are sound, some receipt is exhausted
with exactly `fuel` recorded visits, and every recorded visit lies on a fossil companion with its frozen tile —
sound, uncertified evidence; no Π list is formed. -/
theorem tableFossilPipeline_fossilsIncomplete_spec (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult)
    (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt)
    (h : tableFossilPipeline F fuel = .fossilsIncomplete r₁ F₁ r₂ sites rs) :
    DescribesOrigin (tableSymbols F) r₁ ∧ tableSymbols F₁ = lapSymbols (tableSymbols F) ∧
      DescribesOrigin (lapSymbols (tableSymbols F)) r₂ ∧ sites = tableSites F₁ r₂ ∧
      rs = tableSiteReceipts F₁ sites fuel ∧
      (∀ xu ∈ sites, AttachedAt (lapSymbols (tableSymbols F)) xu.1 xu.2) ∧
      (∃ rc ∈ rs, ∃ e, rc.result.outcome = .exhausted e ∧ rc.result.path.length = fuel) ∧
      (∀ rc ∈ rs, ∀ v ∈ rc.result.path, OnCompanion (lapSymbols (tableSymbols F)) v.state ∧
        v.tile = tiling (lapSymbols (tableSymbols F)) v.state.cell) := by
  obtain ⟨hp, rfl, rfl, hb⟩ := tableFossilPipeline_fossilsIncomplete_components F fuel r₁ F₁ r₂ sites rs h
  obtain ⟨hd₁, hσ₁, hd₂⟩ := tablePipeline_complete_spec F fuel r₁ F₁ r₂ hp
  obtain ⟨_, _, _, hr₂, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ hp
  subst hr₂
  refine ⟨hd₁, hσ₁, hd₂, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩ hxu
    rw [← hσ₁]
    exact tableSites_sound F₁ fuel hc₂ x u hxu
  · obtain ⟨rc, hrc, hne⟩ := tableReceiptsClosed_exists_open _ hb
    exact ⟨rc, hrc, tableSiteReceipts_open F₁ _ fuel rc hrc hne⟩
  · intro rc hrc v hv
    rw [← hσ₁]
    exact tableSiteReceipts_sound F₁ fuel fuel hc₂ rc hrc v hv

/-- **Agreement with the companion construction** of item 3, applied to the computed lap table: on a complete
two-curve pipeline the fossil pipeline completes with given sites and receipts iff the companion construction of
F₁ completes with the captured second origin trace and those sites and receipts. -/
theorem tableFossilPipeline_companions (F : SymbolTable) (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable)
    (r₂ : ReplayResult) (hp : tablePipeline F fuel = .complete r₁ F₁ r₂) (sites : List (Cell × Side))
    (rs : List TableSiteReceipt) :
    tableCompanions F₁ fuel = .complete r₂ sites rs ↔
      tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs (tablePiList r₁ r₂ rs) := by
  obtain ⟨_, _, _, hr₂, hc₂⟩ := tablePipeline_complete_components F fuel r₁ F₁ r₂ hp
  subst hr₂
  constructor
  · intro h
    obtain ⟨_, _, rfl, rfl, hall⟩ := tableCompanions_complete_components F₁ fuel _ sites rs h
    exact tableFossilPipeline_eq_complete F fuel r₁ F₁ _ hp hall
  · intro h
    obtain ⟨_, rfl, rfl, hall, _⟩ := tableFossilPipeline_complete_components F fuel r₁ F₁ _ sites rs _ h
    exact tableCompanions_eq_complete F₁ fuel hc₂ hall

/-! ### Termination, stability, extensionality -/

/-- **Sufficient public fuel exists** — non-circular: the reviewed pipeline's sufficient fuel N₁ (both origin periods
derived inside its proof) gives a complete run, STABLE at every larger fuel, so the second curve and its site list
are FIXED; a common period bound over that fixed finite family of components in the lap table's tiling closes every
fossil receipt. -/
theorem tableFossilPipeline_exists_fuel (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi := by
  obtain ⟨N₁, hN₁⟩ := tablePipeline_exists_fuel F
  obtain ⟨r₁, F₁, r₂, hp₁⟩ := hN₁ N₁ (Nat.le_refl N₁)
  obtain ⟨M, hM⟩ := tableSitePeriods_bound F₁ (tableSites F₁ r₂)
  refine ⟨max N₁ M, fun fuel hf => ?_⟩
  have hp : tablePipeline F fuel = .complete r₁ F₁ r₂ :=
    tablePipeline_stable F hp₁ (Nat.le_trans (Nat.le_max_left _ _) hf)
  have hall : tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) = true :=
    tableSiteReceipts_closed_of_bound F₁ _ hM (Nat.le_trans (Nat.le_max_right _ _) hf)
  exact ⟨_, _, _, _, _, _, tableFossilPipeline_eq_complete F fuel r₁ F₁ r₂ hp hall⟩

/-- **Stability**: a complete run is reproduced verbatim at any larger fuel. -/
theorem tableFossilPipeline_stable (F : SymbolTable) {fuel fuel' : Nat} {r₁ : ReplayResult} {F₁ : SymbolTable}
    {r₂ : ReplayResult} {sites : List (Cell × Side)} {rs : List TableSiteReceipt} {pi : List Cell}
    (h : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) (hle : fuel ≤ fuel') :
    tableFossilPipeline F fuel' = .complete r₁ F₁ r₂ sites rs pi := by
  obtain ⟨hp, rfl, rfl, hall, rfl⟩ := tableFossilPipeline_complete_components F fuel r₁ F₁ r₂ sites rs pi h
  have hp' := tablePipeline_stable F hp hle
  have hrs := tableSiteReceipts_stable F₁ (tableSites F₁ r₂) hall hle
  have hall' : tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel') = true := by
    rw [hrs]
    exact hall
  rw [tableFossilPipeline_eq_complete F fuel' r₁ F₁ r₂ hp' hall', hrs]

/-- **Eventual stability** of the fossil pipeline. -/
theorem tableFossilPipeline_eventually_stable (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel → tableFossilPipeline F fuel = tableFossilPipeline F N ∧
      ∃ r₁ F₁ r₂ sites rs pi, tableFossilPipeline F N = .complete r₁ F₁ r₂ sites rs pi := by
  obtain ⟨N, hN⟩ := tableFossilPipeline_exists_fuel F
  obtain ⟨r₁, F₁, r₂, sites, rs, pi, h⟩ := hN N (Nat.le_refl N)
  exact ⟨N, fun fuel hf => ⟨(tableFossilPipeline_stable F h hf).trans h.symm, r₁, F₁, r₂, sites, rs, pi, h⟩⟩

/-- **Equivalence of two fossil outcomes**: the same constructor, equal recorded results, equal DECODED next tables
(the tables themselves may be indexed differently), equal sites, receipts and Π lists. -/
def FossilEquiv : TableFossilOutcome → TableFossilOutcome → Prop
  | .firstIncomplete r₁, .firstIncomplete r₁' => r₁ = r₁'
  | .secondIncomplete r₁ F₁ r₂, .secondIncomplete r₁' F₁' r₂' =>
    r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols F₁' ∧ r₂ = r₂'
  | .fossilsIncomplete r₁ F₁ r₂ s rs, .fossilsIncomplete r₁' F₁' r₂' s' rs' =>
    r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols F₁' ∧ r₂ = r₂' ∧ s = s' ∧ rs = rs'
  | .complete r₁ F₁ r₂ s rs pi, .complete r₁' F₁' r₂' s' rs' pi' =>
    r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols F₁' ∧ r₂ = r₂' ∧ s = s' ∧ rs = rs' ∧ pi = pi'
  | _, _ => False

/-- **Extensionality on decoded fields**: finite representations decoding to the same symbol field give equivalent
fossil outcomes (decoded next tables compared, never the differently indexed tables). -/
theorem tableFossilPipeline_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (fuel : Nat) :
    FossilEquiv (tableFossilPipeline F fuel) (tableFossilPipeline G fuel) := by
  have hpe := tablePipeline_ext F G h fuel
  cases hF : tablePipeline F fuel with
  | firstIncomplete r₁ =>
    cases hG : tablePipeline G fuel with
    | firstIncomplete r₁' =>
      rw [hF, hG] at hpe
      rw [tableFossilPipeline_eq_firstIncomplete F fuel r₁ hF, tableFossilPipeline_eq_firstIncomplete G fuel r₁' hG]
      exact hpe
    | secondIncomplete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
    | complete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
  | secondIncomplete r₁ F₁ r₂ =>
    cases hG : tablePipeline G fuel with
    | firstIncomplete r₁' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
    | secondIncomplete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      rw [tableFossilPipeline_eq_secondIncomplete F fuel r₁ F₁ r₂ hF,
        tableFossilPipeline_eq_secondIncomplete G fuel r₁' G₁ r₂' hG]
      exact hpe
    | complete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
  | complete r₁ F₁ r₂ =>
    cases hG : tablePipeline G fuel with
    | firstIncomplete r₁' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
    | secondIncomplete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      exact (hpe : False).elim
    | complete r₁' G₁ r₂' =>
      rw [hF, hG] at hpe
      obtain ⟨e1, e2, e3⟩ := (hpe : r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols G₁ ∧ r₂ = r₂')
      have hdec : ∀ x, tableSymbols F₁ x = tableSymbols G₁ x := fun x => congrFun e2 x
      have hs : tableSites F₁ r₂ = tableSites G₁ r₂' := by
        rw [← e3]
        exact tableSites_ext F₁ G₁ hdec r₂
      have hrs : tableSiteReceipts F₁ (tableSites F₁ r₂) fuel = tableSiteReceipts G₁ (tableSites G₁ r₂') fuel := by
        rw [hs]
        exact tableSiteReceipts_ext F₁ G₁ hdec _ fuel
      cases hb : tableReceiptsClosed (tableSiteReceipts F₁ (tableSites F₁ r₂) fuel) with
      | true =>
        have hb' : tableReceiptsClosed (tableSiteReceipts G₁ (tableSites G₁ r₂') fuel) = true := by
          rw [← hrs]
          exact hb
        rw [tableFossilPipeline_eq_complete F fuel r₁ F₁ r₂ hF hb,
          tableFossilPipeline_eq_complete G fuel r₁' G₁ r₂' hG hb']
        exact ⟨e1, e2, e3, hs, hrs, by rw [hrs, e1, e3]⟩
      | false =>
        have hb' : tableReceiptsClosed (tableSiteReceipts G₁ (tableSites G₁ r₂') fuel) = false := by
          rw [← hrs]
          exact hb
        rw [tableFossilPipeline_eq_fossilsIncomplete F fuel r₁ F₁ r₂ hF hb,
          tableFossilPipeline_eq_fossilsIncomplete G fuel r₁' G₁ r₂' hG hb']
        exact ⟨e1, e2, e3, hs, hrs⟩

/-- **A complete run transfers to a decode-equal table**: the same traces, sites, receipts and Π list, and a next
table with the same decoded field. -/
theorem tableFossilPipeline_ext_complete (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x)
    (fuel : Nat) (r₁ : ReplayResult) (F₁ : SymbolTable) (r₂ : ReplayResult) (sites : List (Cell × Side))
    (rs : List TableSiteReceipt) (pi : List Cell) (hF : tableFossilPipeline F fuel = .complete r₁ F₁ r₂ sites rs pi) :
    ∃ G₁, tableFossilPipeline G fuel = .complete r₁ G₁ r₂ sites rs pi ∧ tableSymbols G₁ = tableSymbols F₁ := by
  have he := tableFossilPipeline_ext F G h fuel
  rw [hF] at he
  cases hG : tableFossilPipeline G fuel with
  | firstIncomplete r₁' =>
    rw [hG] at he
    exact (he : False).elim
  | secondIncomplete r₁' G₁ r₂' =>
    rw [hG] at he
    exact (he : False).elim
  | fossilsIncomplete r₁' G₁ r₂' sites' rs' =>
    rw [hG] at he
    exact (he : False).elim
  | complete r₁' G₁ r₂' sites' rs' pi' =>
    rw [hG] at he
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
      (he : r₁ = r₁' ∧ tableSymbols F₁ = tableSymbols G₁ ∧ r₂ = r₂' ∧ sites = sites' ∧ rs = rs' ∧ pi = pi')
    exact ⟨G₁, by rw [e1, e3, e4, e5, e6], e2.symm⟩

end TurmiteLean.Parity
