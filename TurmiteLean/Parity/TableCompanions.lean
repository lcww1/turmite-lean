import TurmiteLean.Parity.TableCompanionCollection

/-!
# Effective companion tracing, items 3 and 4: the public companion construction

Items 3 and 4 of the m6-companion-tracing commission. The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

`tableCompanions F fuel` is driven by finite symbol data and the public fuel only; no semantic period, component
presentation, certificate, return index or correctness proof is an operational input.

**Fuel convention.** The ONE public `fuel` is the budget of the origin trace AND of every companion trace, verbatim,
consistently with the reviewed `tablePipeline`; no budget is derived and no stage consumes a hidden budget.

**Branches, and which traces execute.**
* `originIncomplete`: the origin trace did not close; no site is generated and no companion trace runs (executed: the
  origin trace only); the partial origin trace is retained (`tableCompanions_originIncomplete_spec`).
* `incomplete`: the origin trace closed, the sites were generated, every representative was traced, and some receipt
  is exhausted (executed: the origin trace and one trace per site); the sites and ALL receipts, closed and exhausted,
  each with its partial path, are retained, sound and uncertified (`tableCompanions_incomplete_spec`); a partial union
  is never presented as complete.
* `complete`: the origin trace and EVERY receipt closed (executed: the origin trace and one trace per site); the
  collections are exactly the companion arcs and cells (`tableCompanions_complete_spec`). The empty site list
  completes, and then there is no companion (`tableCompanions_of_sites_nil`).

Only a closed origin trace generates sites; only closure of every receipt certifies completeness.

**Termination, stability, extensionality** (item 4). Sufficient public fuel exists for every table
(`tableCompanions_exists_fuel`), non-circularly: the origin period is derived inside the proof, beyond it the origin
trace is stable and the site list is one FIXED finite list, and a common period bound over that fixed family of
components closes every receipt (component finiteness and periods derived inside the proofs; no bound is taken over
a fuel-dependent incomplete list). A complete run is stable (`tableCompanions_stable`,
`tableCompanions_eventually_stable`). Decode-equal tables give the SAME outcome, hence the same sites, receipts and
collections (`tableCompanions_ext`, `tableCompanions_ext_complete`).

The result concerns FROZEN geometry. Physical lap realisation is not inferred for arbitrary tables: the reviewed
`one_lap_realisation` needs `FiniteOrigin σ` and `H1 σ`, which an arbitrary table need not satisfy; it is not claimed
here.
-/

namespace TurmiteLean.Parity

/-! ## Items 3 and 4: the public companion construction -/

/-- **The outcome of the companion construction.** -/
inductive TableCompanionOutcome where
  /-- The origin trace did not close within the fuel: NO site is generated and NO companion trace runs; the partial
  origin trace is retained. (Executed: the origin trace only.) -/
  | originIncomplete (trace : ReplayResult)
  /-- The origin trace closed, the sites were generated and every representative was traced with the same fuel, but
  some receipt is exhausted: the closed origin trace, the sites and ALL receipts — closed and exhausted, each with
  its partial path — are retained; no completeness is certified. (Executed: the origin trace and one trace per
  site.) -/
  | incomplete (trace : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)
  /-- The origin trace closed and every receipt closed. (Executed: the origin trace and one trace per site.) -/
  | complete (trace : ReplayResult) (sites : List (Cell × Side)) (receipts : List TableSiteReceipt)

/-- **The companion construction.** FUEL CONVENTION: the ONE public `fuel` is the budget of the origin trace AND of
each companion trace, verbatim (as in the reviewed `tablePipeline`); no budget is derived and no stage consumes a
hidden one. Only a CLOSED origin trace generates sites; only closure of EVERY receipt certifies completion; the
empty site list completes (`tableReceiptsClosed [] = true`). The `.missing` arm is unreachable
(`tableTraceFrom_not_missing`). -/
def tableCompanions (F : SymbolTable) (fuel : Nat) : TableCompanionOutcome :=
  match (tableOriginTrace F fuel).outcome with
  | .closed =>
    match tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with
    | true => .complete (tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel))
        (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel)
    | false => .incomplete (tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel))
        (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel)
  | .exhausted _ => .originIncomplete (tableOriginTrace F fuel)
  | .missing _ => .originIncomplete (tableOriginTrace F fuel)

theorem tableCompanions_eq_complete (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) = true) :
    tableCompanions F fuel = .complete (tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel))
      (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) := by
  delta tableCompanions
  rw [hc]
  dsimp only
  rw [hall]

theorem tableCompanions_eq_incomplete (F : SymbolTable) (fuel : Nat)
    (hc : (tableOriginTrace F fuel).outcome = .closed)
    (hnot : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) = false) :
    tableCompanions F fuel = .incomplete (tableOriginTrace F fuel) (tableSites F (tableOriginTrace F fuel))
      (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) := by
  delta tableCompanions
  rw [hc]
  dsimp only
  rw [hnot]

theorem tableCompanions_eq_originIncomplete (F : SymbolTable) (fuel : Nat) (e : LatticeHalfEdge)
    (he : (tableOriginTrace F fuel).outcome = .exhausted e) :
    tableCompanions F fuel = .originIncomplete (tableOriginTrace F fuel) := by
  delta tableCompanions
  rw [he]

/-- The construction completes exactly when the origin trace closes and every receipt closes. -/
theorem tableCompanions_complete_iff (F : SymbolTable) (fuel : Nat) :
    (∃ r sites rs, tableCompanions F fuel = .complete r sites rs) ↔
      ((tableOriginTrace F fuel).outcome = .closed ∧
        tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) = true) := by
  constructor
  · rintro ⟨r, sites, rs, h⟩
    rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
    · cases hb : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with
      | true => exact ⟨hc, rfl⟩
      | false =>
        rw [tableCompanions_eq_incomplete F fuel hc hb] at h
        cases h
    · rw [tableCompanions_eq_originIncomplete F fuel e he] at h
      cases h
  · rintro ⟨hc, hall⟩
    exact ⟨_, _, _, tableCompanions_eq_complete F fuel hc hall⟩

/-- The components of a complete run. -/
theorem tableCompanions_complete_components (F : SymbolTable) (fuel : Nat) (r : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (h : tableCompanions F fuel = .complete r sites rs) :
    (tableOriginTrace F fuel).outcome = .closed ∧ r = tableOriginTrace F fuel ∧ sites = tableSites F r ∧
      rs = tableSiteReceipts F sites fuel ∧ tableReceiptsClosed rs = true := by
  obtain ⟨hc, hall⟩ := (tableCompanions_complete_iff F fuel).mp ⟨r, sites, rs, h⟩
  rw [tableCompanions_eq_complete F fuel hc hall] at h
  cases h
  exact ⟨hc, rfl, rfl, rfl, hall⟩

/-- **A complete run**: the origin trace describes Γ of the decoded field; the sites are sound (each an attachment
site), complete up to the tile mate and one per cell; every receipt is closed and describes its site's component;
the arc and cell collections are exactly the companion arcs and cells. -/
theorem tableCompanions_complete_spec (F : SymbolTable) (fuel : Nat) (r : ReplayResult) (sites : List (Cell × Side))
    (rs : List TableSiteReceipt) (h : tableCompanions F fuel = .complete r sites rs) :
    DescribesOrigin (tableSymbols F) r ∧ sites = tableSites F r ∧ rs = tableSiteReceipts F sites fuel ∧
      (∀ xu ∈ sites, AttachedAt (tableSymbols F) xu.1 xu.2) ∧
      (∀ x u', AttachedAt (tableSymbols F) x u' →
        ∃ u, (x, u) ∈ sites ∧ (u' = u ∨ u' = (tiling (tableSymbols F) x).mate u)) ∧
      (sites.map Prod.fst).Nodup ∧
      (∀ rc ∈ rs, rc.result.outcome = .closed ∧
        DescribesComponent (tableSymbols F) ⟨rc.site.1, rc.site.2⟩ rc.result) ∧
      (∀ a, a ∈ tableCompanionArcs rs ↔ arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a) ∧
      (∀ x, x ∈ tableCompanionCells rs ↔ CompanionCell (tableSymbols F) x) := by
  obtain ⟨hc, rfl, rfl, rfl, hall⟩ := tableCompanions_complete_components F fuel r sites rs h
  refine ⟨tableOriginTrace_describes F fuel hc, rfl, rfl, ?_, tableSites_complete F fuel hc,
    tableSites_cells_nodup F _, ?_, tableCompanionArcs_iff F fuel fuel hc hall,
    tableCompanionCells_iff F fuel fuel hc hall⟩
  · rintro ⟨x, u⟩ hxu
    exact tableSites_sound F fuel hc x u hxu
  · intro rc hrc
    have hcl := (tableReceiptsClosed_iff _).mp hall rc hrc
    exact ⟨hcl, tableSiteReceipts_describes F _ fuel rc hrc hcl⟩

/-- **An incomplete run retains sound, uncertified evidence**: the closed origin trace, the sound sites, ALL
receipts — some exhausted, with exactly `fuel` recorded visits — every recorded visit on an attached companion, and
every collected arc a companion arc. It is not presented as complete. -/
theorem tableCompanions_incomplete_spec (F : SymbolTable) (fuel : Nat) (r : ReplayResult)
    (sites : List (Cell × Side)) (rs : List TableSiteReceipt) (h : tableCompanions F fuel = .incomplete r sites rs) :
    DescribesOrigin (tableSymbols F) r ∧ sites = tableSites F r ∧ rs = tableSiteReceipts F sites fuel ∧
      (∀ xu ∈ sites, AttachedAt (tableSymbols F) xu.1 xu.2) ∧
      (∃ rc ∈ rs, ∃ e, rc.result.outcome = .exhausted e ∧ rc.result.path.length = fuel) ∧
      (∀ rc ∈ rs, ∀ v ∈ rc.result.path,
        OnCompanion (tableSymbols F) v.state ∧ v.tile = tiling (tableSymbols F) v.state.cell) ∧
      (∀ a ∈ tableCompanionArcs rs, arcsOf (tiling (tableSymbols F)) (OnCompanion (tableSymbols F)) a) := by
  rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
  · cases hb : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with
    | true =>
      rw [tableCompanions_eq_complete F fuel hc hb] at h
      cases h
    | false =>
      rw [tableCompanions_eq_incomplete F fuel hc hb] at h
      cases h
      refine ⟨tableOriginTrace_describes F fuel hc, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · rintro ⟨x, u⟩ hxu
        exact tableSites_sound F fuel hc x u hxu
      · obtain ⟨rc, hrc, hne⟩ := tableReceiptsClosed_exists_open _ hb
        exact ⟨rc, hrc, tableSiteReceipts_open F _ fuel rc hrc hne⟩
      · intro rc hrc v hv
        exact tableSiteReceipts_sound F fuel fuel hc rc hrc v hv
      · intro a ha
        exact tableCompanionArcs_sound F fuel fuel hc a ha
  · rw [tableCompanions_eq_originIncomplete F fuel e he] at h
    cases h

/-- **An incomplete origin trace**: no site is generated; the exhausted origin trace is retained with its terminal
state and exactly the first `fuel` itinerary states. -/
theorem tableCompanions_originIncomplete_spec (F : SymbolTable) (fuel : Nat) (r : ReplayResult)
    (h : tableCompanions F fuel = .originIncomplete r) :
    r = tableOriginTrace F fuel ∧ ∃ e, r.outcome = .exhausted e ∧ e = itinerary (tableSymbols F) fuel ∧
      r.path.length = fuel ∧
      r.path.reverse = (List.range fuel).map (fun k => tableVisit F (itinerary (tableSymbols F) k)) := by
  rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
  · cases hb : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with
    | true =>
      rw [tableCompanions_eq_complete F fuel hc hb] at h
      cases h
    | false =>
      rw [tableCompanions_eq_incomplete F fuel hc hb] at h
      cases h
  · rw [tableCompanions_eq_originIncomplete F fuel e he] at h
    cases h
    obtain ⟨h1, h2⟩ := tableOriginTrace_exhausted_spec F fuel e he
    exact ⟨rfl, e, he, h1, h2, tableOriginTrace_exhausted_path F fuel e he⟩

/-- **The empty site list completes correctly**, and then there is no attached companion at all. -/
theorem tableCompanions_of_sites_nil (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (hs : tableSites F (tableOriginTrace F fuel) = []) :
    tableCompanions F fuel = .complete (tableOriginTrace F fuel) [] [] ∧ ∀ p, ¬ OnCompanion (tableSymbols F) p := by
  have hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) = true := by
    rw [hs]
    exact tableReceiptsClosed_nil
  refine ⟨?_, ?_⟩
  · rw [tableCompanions_eq_complete F fuel hc hall, hs]
    rfl
  · intro p hp
    obtain ⟨xu, hxu, _⟩ := (tableSites_onCompanion_iff F fuel hc p).mp hp
    rw [hs] at hxu
    cases hxu

/-- **Sufficient public fuel exists** — the non-circular argument: the origin period is derived inside the proof
(`exists_lap` on the representation's finite origin component); beyond it the origin trace is STABLE, so the site
list is one FIXED finite list; a common period bound over that fixed family of components (each component finite by
the representation's finite rotor support) closes every receipt. No bound is taken over a fuel-dependent list. -/
theorem tableCompanions_exists_fuel (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ r sites rs, tableCompanions F fuel = .complete r sites rs := by
  obtain ⟨lap⟩ := exists_lap (tableSymbols_finiteOrigin F)
  have hc₀ : (tableOriginTrace F lap.length).outcome = .closed :=
    tableOriginTrace_closed_of_lap F rfl lap (Nat.le_refl _)
  obtain ⟨M, hM⟩ := tableSitePeriods_bound F (tableSites F (tableOriginTrace F lap.length))
  refine ⟨max lap.length M, fun fuel hf => ?_⟩
  have hs : tableOriginTrace F fuel = tableOriginTrace F lap.length :=
    tableOriginTrace_stable F hc₀ (Nat.le_trans (Nat.le_max_left _ _) hf)
  have hc : (tableOriginTrace F fuel).outcome = .closed := by
    rw [hs]
    exact hc₀
  have hall : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) = true := by
    rw [hs]
    exact tableSiteReceipts_closed_of_bound F _ hM (Nat.le_trans (Nat.le_max_right _ _) hf)
  exact ⟨_, _, _, tableCompanions_eq_complete F fuel hc hall⟩

/-- **Stability**: a complete run is reproduced verbatim at any larger fuel. -/
theorem tableCompanions_stable (F : SymbolTable) {fuel fuel' : Nat} {r : ReplayResult} {sites : List (Cell × Side)}
    {rs : List TableSiteReceipt} (h : tableCompanions F fuel = .complete r sites rs) (hle : fuel ≤ fuel') :
    tableCompanions F fuel' = .complete r sites rs := by
  obtain ⟨hc, rfl, rfl, rfl, hall⟩ := tableCompanions_complete_components F fuel r sites rs h
  have hs : tableOriginTrace F fuel' = tableOriginTrace F fuel := tableOriginTrace_stable F hc hle
  have hc' : (tableOriginTrace F fuel').outcome = .closed := by
    rw [hs]
    exact hc
  have hrs := tableSiteReceipts_stable F (tableSites F (tableOriginTrace F fuel)) hall hle
  have hall' : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel')) fuel') = true := by
    rw [hs, hrs]
    exact hall
  rw [tableCompanions_eq_complete F fuel' hc' hall', hs, hrs]

/-- **Eventual stability** of the companion construction. -/
theorem tableCompanions_eventually_stable (F : SymbolTable) :
    ∃ N, ∀ fuel, N ≤ fuel →
      tableCompanions F fuel = tableCompanions F N ∧ ∃ r sites rs, tableCompanions F N = .complete r sites rs := by
  obtain ⟨N, hN⟩ := tableCompanions_exists_fuel F
  obtain ⟨r, sites, rs, h⟩ := hN N (Nat.le_refl N)
  exact ⟨N, fun fuel hf => ⟨(tableCompanions_stable F h hf).trans h.symm, r, sites, rs, h⟩⟩

/-- **Extensionality on decoded fields**: tables decoding to the same field give the SAME outcome — the same origin
trace, the same sites and the same receipts (no table occurs in the outcome). -/
theorem tableCompanions_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (fuel : Nat) :
    tableCompanions F fuel = tableCompanions G fuel := by
  have h₁ : tableOriginTrace F fuel = tableOriginTrace G fuel := tableTrace_ext F G h axisEdge fuel
  have hs : tableSites F (tableOriginTrace F fuel) = tableSites G (tableOriginTrace G fuel) := by
    rw [h₁]
    exact tableSites_ext F G h _
  have hrs : tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel =
      tableSiteReceipts G (tableSites G (tableOriginTrace G fuel)) fuel := by
    rw [hs]
    exact tableSiteReceipts_ext F G h _ fuel
  rcases tableOriginTrace_outcome F fuel with hc | ⟨e, he⟩
  · have hc' : (tableOriginTrace G fuel).outcome = .closed := by
      rw [← h₁]
      exact hc
    cases hb : tableReceiptsClosed (tableSiteReceipts F (tableSites F (tableOriginTrace F fuel)) fuel) with
    | true =>
      have hb' : tableReceiptsClosed (tableSiteReceipts G (tableSites G (tableOriginTrace G fuel)) fuel) = true := by
        rw [← hrs]
        exact hb
      rw [tableCompanions_eq_complete F fuel hc hb, tableCompanions_eq_complete G fuel hc' hb', hrs, hs, h₁]
    | false =>
      have hb' : tableReceiptsClosed (tableSiteReceipts G (tableSites G (tableOriginTrace G fuel)) fuel) = false := by
        rw [← hrs]
        exact hb
      rw [tableCompanions_eq_incomplete F fuel hc hb, tableCompanions_eq_incomplete G fuel hc' hb', hrs, hs, h₁]
  · have he' : (tableOriginTrace G fuel).outcome = .exhausted e := by
      rw [← h₁]
      exact he
    rw [tableCompanions_eq_originIncomplete F fuel e he, tableCompanions_eq_originIncomplete G fuel e he', h₁]

/-- **A complete run transfers to a decode-equal table**, with the same sites, receipts and collections, which are
exactly the companion arcs and cells of the common decoded field. -/
theorem tableCompanions_ext_complete (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (fuel : Nat)
    (r : ReplayResult) (sites : List (Cell × Side)) (rs : List TableSiteReceipt)
    (hF : tableCompanions F fuel = .complete r sites rs) :
    tableCompanions G fuel = .complete r sites rs ∧
      (∀ a, a ∈ tableCompanionArcs rs ↔ arcsOf (tiling (tableSymbols G)) (OnCompanion (tableSymbols G)) a) ∧
      (∀ x, x ∈ tableCompanionCells rs ↔ CompanionCell (tableSymbols G) x) := by
  have hG : tableCompanions G fuel = .complete r sites rs := (tableCompanions_ext F G h fuel).symm.trans hF
  obtain ⟨_, _, _, _, _, _, _, harcs, hcells⟩ := tableCompanions_complete_spec G fuel r sites rs hG
  exact ⟨hG, harcs, hcells⟩

end TurmiteLean.Parity
