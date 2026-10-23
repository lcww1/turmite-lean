import TurmiteLean.Parity.FossilFold

/-!
# Component and aggregate coverage of the node-(9) traces at an actual return

At an actual return of a block-aligned start realising the record, with a presentation of the old domain and a
correct restricted T_i rotor oracle, the T_{i+3} lookup over the bundle of the reviewed execution is the actual
T_{i+3} tiling (`lookupTiling3_eq`). The hypotheses are kept SEPARATE throughout:

* **local T_{i+3} geometry correctness** — `RealisesArcs`, `BlockAligned`, `PresentsOld`, `RotorOracleCorrect`
  for the bundle `gamma3Bundle R D (foldSites R o (siteListOf R D) b)` (no completion of the node-(5) fold is
  needed for the lookup itself: the captured table is right wherever it is defined, and the record and the
  oracle are right elsewhere);
* **soundness of the selected sites** — `SitesSound σ₀ (i + 3) sites`: every listed site is a lap-(i+3) site
  with an entry representative;
* **completeness of the upstream site list** — `SitesComplete σ₀ (i + 3) sites`: every lap-(i+3) site is
  listed, with its other arc's side the representative or its T_{i+3} tile mate;
* **completion of the new fossil traces** — `AllClosed` of the node-(9) fold.

Proved: a completed (closed) trace from an entry start records exactly one directed period of the start's
T_{i+3} component, with the actual tiles, complete entry and tile-arc coverage and no premature repetition
(`traceFossil_complete`, `traceFossil_closed_period`, `traceFossil_closed_length`, `traceFossil_closed_mem`,
`traceFossil_closed_arcs`, `traceFossil_closed_nodup`); under site soundness every recorded arc of every
receipt — exhausted receipts included — lies on a lap-(i+3) companion (`receipt3_path_sound`,
`receipt3_arcs_sound`, `allArcs3_sound`, `completedArcs3_sound`: the only guarantee of a partial output);
under site soundness, site completeness and `AllClosed`, the aggregate is EXACTLY
`arcsOf (tiling (lapIter (i+3) σ₀)) (OnCompanion (lapIter (i+3) σ₀))` — the lap-(i+3) fossils Φ_{i+2} — in both
directions, coverage from arbitrary site half-edges through their canonical entry representative included
(`completedArcs3_complete`, `completedArcs3_iff`, `dedup_completedArcs3_iff`); several sites on one fossil give
receipts with one arc set (`receipts3_same_component`); adequate supplied budgets yield completion
(`foldFossils_complete_of_budgets`) and sufficient budgets EXIST for the finite site family
(`exists_sufficient_budgets3`: from the finiteness of every component at a return — an existence statement,
not a selection rule, and no bound from the stored material); and the walker-state restatements through
`W_returnTime` (`completedArcs3_iff_walker`, `allArcs3_sound_walker`). The instantiation at the pipeline's
own canonical sites is in `Node9Pipeline.lean`.

No oddness, reflection invariance, visitedness correctness or residual-label correctness enters any local
geometry lemma; they are inherited only where the site hypotheses are DISCHARGED from the node-(8) results.
-/

namespace TurmiteLean.Parity
open Classical

/-- Soundness of a site list for lap j: every listed site is a lap-j site with an entry representative. -/
def SitesSound (σ₀ : SymbolField) (j : Nat) (sites : List (Cell × Side)) : Prop :=
  ∀ x u, (x, u) ∈ sites → SiteAt σ₀ j x u ∧ TruchetOrientation.isEntry (⟨x, u⟩ : LatticeHalfEdge) = true

/-- Completeness of a site list for lap j: every lap-j site is listed, any side of its other arc being the
listed representative or its T_j tile mate. -/
def SitesComplete (σ₀ : SymbolField) (j : Nat) (sites : List (Cell × Side)) : Prop :=
  ∀ x u', SiteAt σ₀ j x u' → ∃ u, (x, u) ∈ sites ∧ (u' = u ∨ u' = (tiling (lapIter j σ₀) x).mate u)

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-! ## One completed trace -/

/-- **Completion under an adequate budget**: from an entry start, with fuel at least a minimal positive period
of the start's T_{i+3} component, the trace closes and records exactly that period. -/
theorem traceFossil_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) e₀) (fuel : Nat) (hf : L.length ≤ fuel) :
    traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel =
      ⟨.closed, (visitPrefix3 R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ L.length).reverse,
        transcriptPrefix3 R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ L.length⟩ := by
  rw [traceFossil_of_entry R D _ o e₀ he fuel]
  have hT := lookupTiling3_eq hR hb hD o ho b
  rw [traverse3From_complete R D _ o e₀ (L.transport hT.symm) fuel (by rw [L.transport_length]; exact hf),
    L.transport_length]

/-- **A closed trace records exactly one directed period**: the first return defines a minimal positive period
of the actual T_{i+3} tiling, and the recorded path is the reverse of the visits of that period. -/
theorem traceFossil_closed_period (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (fuel : Nat) (h : (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).outcome = .closed) :
    ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) e₀,
      (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path =
        (visitPrefix3 R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ L.length).reverse := by
  rw [traceFossil_of_entry R D _ o e₀ he fuel] at h ⊢
  obtain ⟨m, hm0, _, hper, hmin, hpath, _⟩ := traverse3From_closed_spec R D _ o e₀ fuel e₀ [] h
  have hT := lookupTiling3_eq hR hb hD o ho b
  rw [hT] at hper hmin
  refine ⟨⟨m, hm0, hper, fun k hk hk' => hmin k hk'.1 hk hk'.2⟩, ?_⟩
  rw [hpath, List.append_nil]

theorem traceFossil_closed_length (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (fuel : Nat) (h : (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).outcome = .closed)
    (L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) e₀) :
    (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path.length = L.length := by
  obtain ⟨L', hpath⟩ := traceFossil_closed_period hR hb hD o ho b e₀ he fuel h
  rw [hpath, List.length_reverse, visitPrefix3_length]
  exact Nat.le_antisymm (L'.length_le L.length L.positive L.period) (L.length_le L'.length L'.positive L'.period)

/-- **Complete entry coverage with the actual tiles**: the recorded visits of a closed trace are exactly the
entry half-edges of the start's T_{i+3} component, each with the actual T_{i+3} tile at its cell. -/
theorem traceFossil_closed_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (fuel : Nat) (h : (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).outcome = .closed)
    (v : Visit) :
    v ∈ (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path ↔
      (TruchetOrientation.isEntry v.state = true ∧ (tiling (lapIter (i + 3) σ₀)).CurveConnected e₀ v.state ∧
        v.tile = tiling (lapIter (i + 3) σ₀) v.state.cell) := by
  obtain ⟨L, hpath⟩ := traceFossil_closed_period hR hb hD o ho b e₀ he fuel h
  have hT := lookupTiling3_eq hR hb hD o ho b
  rw [hpath, List.mem_reverse, visitPrefix3_mem]
  constructor
  · rintro ⟨n, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show TruchetOrientation.isEntry ((lookupTiling3 R D _ o).curveGraph.power n e₀) = true
      rw [TruchetOrientation.power_entry]
      exact he
    · show (tiling (lapIter (i + 3) σ₀)).CurveConnected e₀ ((lookupTiling3 R D _ o).curveGraph.power n e₀)
      rw [hT]
      exact (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_power e₀ n
    · show lookupTiling3 R D _ o ((lookupTiling3 R D _ o).curveGraph.power n e₀).cell =
        tiling (lapIter (i + 3) σ₀) ((lookupTiling3 R D _ o).curveGraph.power n e₀).cell
      rw [hT]
  · rintro ⟨hent, hconn, htile⟩
    obtain ⟨n, hn, hne⟩ := (L.entry_iff he v.state hent).mp hconn
    refine ⟨n, hn, ?_⟩
    show v = ⟨(lookupTiling3 R D _ o).curveGraph.power n e₀, lookupTiling3 R D _ o ((lookupTiling3 R D _ o).curveGraph.power n e₀).cell⟩
    rw [hT, hne, ← htile]

/-- **Complete tile-arc coverage**: the recorded arcs of a closed trace are exactly the registered arcs of the
start's T_{i+3} component. -/
theorem traceFossil_closed_arcs (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (fuel : Nat) (h : (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).outcome = .closed)
    (a : StoredArc) :
    a ∈ (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path.map Visit.arc ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) ((tiling (lapIter (i + 3) σ₀)).CurveConnected e₀) a := by
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hconn, htile⟩ := (traceFossil_closed_mem hR hb hD o ho b e₀ he fuel h v).mp hv
    refine ⟨v.state.side, hconn, ?_⟩
    show v.tile.corner v.state.side = (tiling (lapIter (i + 3) σ₀) v.state.cell).corner v.state.side
    rw [htile]
  · rintro ⟨s, hs, hc⟩
    obtain ⟨L, _⟩ := traceFossil_closed_period hR hb hD o ho b e₀ he fuel h
    obtain ⟨n, _, hq | hq⟩ := L.halfEdge_covered he ⟨a.cell, s⟩ hs
    · refine ⟨⟨(tiling (lapIter (i + 3) σ₀)).curveGraph.power n e₀,
        tiling (lapIter (i + 3) σ₀) ((tiling (lapIter (i + 3) σ₀)).curveGraph.power n e₀).cell⟩, ?_, ?_⟩
      · exact (traceFossil_closed_mem hR hb hD o ho b e₀ he fuel h _).mpr
          ⟨by rw [TruchetOrientation.power_entry]; exact he,
            (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_power e₀ n, rfl⟩
      · rw [hq]
        show (⟨a.cell, (tiling (lapIter (i + 3) σ₀) a.cell).corner s⟩ : StoredArc) = a
        rw [← hc]
    · refine ⟨⟨(tiling (lapIter (i + 3) σ₀)).curveGraph.power n e₀,
        tiling (lapIter (i + 3) σ₀) ((tiling (lapIter (i + 3) σ₀)).curveGraph.power n e₀).cell⟩, ?_, ?_⟩
      · exact (traceFossil_closed_mem hR hb hD o ho b e₀ he fuel h _).mpr
          ⟨by rw [TruchetOrientation.power_entry]; exact he,
            (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_power e₀ n, rfl⟩
      · rw [hq]
        show (⟨a.cell, (tiling (lapIter (i + 3) σ₀) a.cell).corner ((tiling (lapIter (i + 3) σ₀) a.cell).mate s)⟩ :
          StoredArc) = a
        rw [Tile.partner_same_corner, ← hc]

/-- **No premature repetition**: the recorded states of a closed trace are pairwise distinct. -/
theorem traceFossil_closed_nodup (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (e₀ : LatticeHalfEdge) (he : TruchetOrientation.isEntry e₀ = true)
    (fuel : Nat) (h : (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).outcome = .closed) :
    ((traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path.map Visit.state).Nodup ∧
      (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path.Nodup := by
  obtain ⟨L, hpath⟩ := traceFossil_closed_period hR hb hD o ho b e₀ he fuel h
  have hT := lookupTiling3_eq hR hb hD o ho b
  have hstates : ((traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path.map Visit.state).Nodup := by
    rw [hpath, List.map_reverse]
    show List.Pairwise (fun a b => a ≠ b) ((visitPrefix3 R D _ o e₀ L.length).map Visit.state).reverse
    rw [List.pairwise_reverse]
    unfold visitPrefix3
    rw [List.map_map]
    have hcomp : (Visit.state ∘ visitOf3 R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o) = id :=
      funext (fun _ => rfl)
    rw [hcomp, List.map_id, statesPrefix_eq_map, List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb' hab
    rw [List.getElem_range, List.getElem_range]
    intro heq
    rw [hT] at heq
    have := L.injective b a (by rw [List.length_range] at hb'; exact hb')
      (by rw [List.length_range] at ha; exact ha) heq
    omega
  refine ⟨hstates, ?_⟩
  have h' : List.Pairwise (fun a b : Visit => a.state ≠ b.state)
      (traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o e₀ fuel).path :=
    List.pairwise_map.mp hstates
  show List.Pairwise (fun a b : Visit => a ≠ b) _
  exact List.Pairwise.imp (fun hne heq => hne (congrArg Visit.state heq)) h'

/-! ## The receipts of the node-(9) fold under site soundness -/

/-- Every recorded visit of every receipt lies on a lap-(i+3) companion, with the actual tile. -/
theorem receipt3_path_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (rc : SiteReceipt)
    (hrc : rc ∈ foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)
    (v : Visit) (hv : v ∈ rc.result.path) :
    OnCompanion (lapIter (i + 3) σ₀) v.state ∧ v.tile = tiling (lapIter (i + 3) σ₀) v.state.cell := by
  obtain ⟨hstart, hres, hsite⟩ := foldFossils_mem R D _ o sites b9 rc hrc
  obtain ⟨hatt, hent⟩ := hs rc.site.1 rc.site.2 hsite
  rw [hres, hstart, traceFossil_of_entry R D _ o _ hent] at hv
  rcases traverse3From_mem R D _ o _ _ _ [] v hv with h0 | ⟨n, _, rfl⟩
  · cases h0
  · have hT := lookupTiling3_eq hR hb hD o ho b
    refine ⟨⟨rc.site.1, rc.site.2, hatt, ?_⟩, ?_⟩
    · show (tiling (lapIter (i + 3) σ₀)).CurveConnected ⟨rc.site.1, rc.site.2⟩
        ((lookupTiling3 R D _ o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩)
      rw [hT]
      exact (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_power _ n
    · show lookupTiling3 R D _ o ((lookupTiling3 R D _ o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩).cell =
        tiling (lapIter (i + 3) σ₀) ((lookupTiling3 R D _ o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩).cell
      rw [hT]

/-- **Soundness of every recorded fossil arc** (closed or exhausted receipts alike). -/
theorem receipt3_arcs_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (rc : SiteReceipt)
    (hrc : rc ∈ foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)
    (a : StoredArc) (ha : a ∈ rc.arcs) :
    arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a := by
  obtain ⟨v, hv, rfl⟩ := (SiteReceipt.mem_arcs rc a).mp ha
  obtain ⟨hon, htile⟩ := receipt3_path_sound hR hb hD o ho b sites hs b9 rc hrc v hv
  refine ⟨v.state.side, hon, ?_⟩
  show v.tile.corner v.state.side = (tiling (lapIter (i + 3) σ₀) v.state.cell).corner v.state.side
  rw [htile]

theorem allArcs3_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (a : StoredArc)
    (ha : a ∈ allArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a := by
  obtain ⟨rc, hrc, ha'⟩ := (mem_allArcs _ a).mp ha
  exact receipt3_arcs_sound hR hb hD o ho b sites hs b9 rc hrc a ha'

theorem completedArcs3_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (a : StoredArc)
    (ha : a ∈ completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a :=
  allArcs3_sound hR hb hD o ho b sites hs b9 a (completedArcs_subset_allArcs _ a ha)

/-! ## Aggregate completeness under site completeness and `AllClosed` -/

/-- **Aggregate completeness**: with a complete site list and every trace closed, every registered arc of every
lap-(i+3) companion is recorded by the closed receipt of one of the companion's sites — coverage from an
arbitrary site half-edge passes through its listed entry representative (the representative or its tile mate). -/
theorem completedArcs3_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (hc : SitesComplete σ₀ (i + 3) sites) (b9 : Fin sites.length → Nat)
    (hall : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (a : StoredArc) (ha : arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a) :
    a ∈ completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) := by
  obtain ⟨s, ⟨x, u, hatt, hconn⟩, hca⟩ := ha
  obtain ⟨u', hu'mem, hu⟩ := hc x u hatt
  obtain ⟨rc, hrc, hrs⟩ := foldFossils_site_covered R D _ o sites b9 (x, u') hu'mem
  obtain ⟨hstart, hres, _⟩ := foldFossils_mem R D _ o sites b9 rc hrc
  have hcl := hall rc hrc
  obtain ⟨_, hent⟩ := hs x u' hu'mem
  have hstart' : rc.start = ⟨x, u'⟩ := by
    rw [hstart, hrs]
  rw [hstart'] at hres
  have hconn' : (tiling (lapIter (i + 3) σ₀)).CurveConnected ⟨x, u'⟩ ⟨a.cell, s⟩ := by
    rcases hu with rfl | rfl
    · exact hconn
    · exact (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_trans
        (AlternatingGraph.Connected.refl (G := (tiling (lapIter (i + 3) σ₀)).curveGraph) ⟨x, u'⟩).repairing hconn
  rw [mem_completedArcs]
  refine ⟨rc, hrc, hcl, ?_⟩
  show a ∈ rc.result.path.map Visit.arc
  rw [hres] at hcl ⊢
  exact (traceFossil_closed_arcs hR hb hD o ho b ⟨x, u'⟩ hent rc.fuel hcl a).mpr ⟨s, hconn', hca⟩

/-- **The aggregate is exactly Φ_{i+2}**, the registered arcs of the lap-(i+3) companions, when the site list
is sound and complete and every trace closes. -/
theorem completedArcs3_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (hc : SitesComplete σ₀ (i + 3) sites) (b9 : Fin sites.length → Nat)
    (hall : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (a : StoredArc) :
    a ∈ completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a :=
  ⟨completedArcs3_sound hR hb hD o ho b sites hs b9 a, completedArcs3_complete hR hb hD o ho b sites hs hc b9 hall a⟩

/-- Through deduplication: the same set, with no repeated entry. -/
theorem dedup_completedArcs3_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (hc : SitesComplete σ₀ (i + 3) sites) (b9 : Fin sites.length → Nat)
    (hall : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (a : StoredArc) :
    a ∈ dedupArcs (completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a := by
  rw [mem_dedupArcs]
  exact completedArcs3_iff hR hb hD o ho b sites hs hc b9 hall a

/-- **Several sites on one fossil**: two closed receipts whose starts lie on one T_{i+3} component record the
same arc set — a repeated component does not invalidate the aggregate. -/
theorem receipts3_same_component (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (rc rc' : SiteReceipt)
    (hrc : rc ∈ foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)
    (hrc' : rc' ∈ foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)
    (hcl : rc.result.outcome = .closed) (hcl' : rc'.result.outcome = .closed)
    (hsame : (tiling (lapIter (i + 3) σ₀)).CurveConnected rc.start rc'.start) (a : StoredArc) :
    a ∈ rc.arcs ↔ a ∈ rc'.arcs := by
  obtain ⟨hstart, hres, hsite⟩ := foldFossils_mem R D _ o sites b9 rc hrc
  obtain ⟨hstart', hres', hsite'⟩ := foldFossils_mem R D _ o sites b9 rc' hrc'
  obtain ⟨_, hent⟩ := hs rc.site.1 rc.site.2 hsite
  obtain ⟨_, hent'⟩ := hs rc'.site.1 rc'.site.2 hsite'
  rw [← hstart] at hent
  rw [← hstart'] at hent'
  show a ∈ rc.result.path.map Visit.arc ↔ a ∈ rc'.result.path.map Visit.arc
  rw [hres] at hcl ⊢
  rw [hres'] at hcl' ⊢
  rw [traceFossil_closed_arcs hR hb hD o ho b rc.start hent rc.fuel hcl a,
    traceFossil_closed_arcs hR hb hD o ho b rc'.start hent' rc'.fuel hcl' a]
  constructor
  · rintro ⟨s, hs', hca⟩
    exact ⟨s, (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_trans
      ((tiling (lapIter (i + 3) σ₀)).curveGraph.connected_symm hsame) hs', hca⟩
  · rintro ⟨s, hs', hca⟩
    exact ⟨s, (tiling (lapIter (i + 3) σ₀)).curveGraph.connected_trans hsame hs', hca⟩

/-! ## Budgets -/

/-- **Adequate supplied budgets yield completion**: a budget at least a minimal period of each site's T_{i+3}
component closes every site trace. -/
theorem foldFossils_complete_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hbud : ∀ (k : Nat) (hk : k < sites.length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) ⟨(sites[k]'hk).1, (sites[k]'hk).2⟩, L.length ≤ b9 ⟨k, hk⟩) :
    AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) := by
  intro rc hrc
  obtain ⟨k, hk', hrk⟩ := List.mem_iff_getElem.mp hrc
  have hk : k < sites.length := by
    rw [foldFossils_length] at hk'
    exact hk'
  have hrc' : rc = ⟨sites[k], b9 ⟨k, hk⟩, ⟨(sites[k]).1, (sites[k]).2⟩,
      traceFossil R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o ⟨(sites[k]).1, (sites[k]).2⟩ (b9 ⟨k, hk⟩)⟩ :=
    hrk.symm.trans (foldFossils_getElem R D _ o sites b9 k hk)
  obtain ⟨L, hL⟩ := hbud k hk
  have hmem : sites[k] ∈ sites := List.getElem_mem hk
  obtain ⟨_, hent⟩ := hs (sites[k]).1 (sites[k]).2 hmem
  rw [hrc']
  show (traceFossil R D _ o _ (b9 ⟨k, hk⟩)).outcome = .closed
  rw [traceFossil_complete hR hb hD o ho b _ hent L (b9 ⟨k, hk⟩) hL]

/-- **Sufficient budgets exist** for the finite site family: every component is finite at a return, so each
site's T_{i+3} component has a minimal period. An existence statement, not a selection rule; no bound is
derived from the stored material. -/
theorem exists_sufficient_budgets3 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) :
    ∃ b9 : Fin sites.length → Nat, AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) := by
  refine ⟨fun k => (Classical.choice (exists_curvePeriod_at_return σ₀ hb (i + 3)
    ⟨(sites[k.1]'k.2).1, (sites[k.1]'k.2).2⟩)).length, ?_⟩
  apply foldFossils_complete_of_budgets hR hb hD o ho b sites hs
  intro k hk
  exact ⟨Classical.choice (exists_curvePeriod_at_return σ₀ hb (i + 3) _), Nat.le_refl _⟩

/-! ## Against the actual walker state at T_{i+3} -/

theorem completedArcs3_iff_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (hc : SitesComplete σ₀ (i + 3) sites) (b9 : Fin sites.length → Nat)
    (hall : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (a : StoredArc) :
    a ∈ completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact completedArcs3_iff hR hb hD o ho b sites hs hc b9 hall a

theorem allArcs3_sound_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat) (a : StoredArc)
    (ha : a ∈ allArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) :
    arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
      (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact allArcs3_sound hR hb hD o ho b sites hs b9 a ha

end Actual

end TurmiteLean.Parity
