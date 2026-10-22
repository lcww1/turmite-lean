import TurmiteLean.Parity.CompanionFold

/-!
# Component and aggregate coverage of the node-(5) traces at an actual return

At an actual return of a block-aligned start realising the record, with a presentation of the old domain and
a CORRECT T_i rotor oracle (`RotorOracleCorrect σ₀ hb i R o`), the companion tracer's lookup tiling is the
actual T_{i+2} tiling (`lookupTiling2_eq`), and:

* a completed (closed) trace from an entry start records **exactly one directed period** of the start's
  T_{i+2} component — a minimal positive period of the actual tiling is built from the first return
  (`traceCompanion_closed_period`, `traceCompanion_closed_length`), the recorded visits are exactly the entry
  half-edges of the component with the actual tiles (`traceCompanion_closed_mem`: complete entry coverage),
  the recorded arcs are exactly the registered arcs of the component (`traceCompanion_closed_arcs`: complete
  tile-arc coverage), and the recorded states are pairwise distinct (`traceCompanion_closed_nodup`: no
  premature repetition); with a budget at least that period the trace closes (`traceCompanion_complete`);
* every recorded companion arc of every receipt of the node-(5) fold — exhausted receipts included — is a
  registered arc of a lap-(i+2) attached companion, `arcsOf (tiling σ₂) (OnCompanion σ₂)` (`receipt_arcs_sound`,
  `allArcs_sound`, `completedArcs_sound`: the soundness guarantee of partial outputs, and the only one);
* when every site trace completes (`AllClosed`), the aggregate `completedArcs` is EXACTLY the registered
  arcs of all lap-(i+2) attached companions (`completedArcs_complete`, `completedArcs_iff`) — through the
  reviewed site soundness and completeness (`sites_sound`, `sites_complete`); several sites on one companion
  give receipts with the same arc set (`receipts_same_component`), so they do not invalidate the aggregate;
* **budgets**: adequate supplied budgets yield completion (`foldSites_complete_of_budgets`: a budget at least
  a minimal period of each site's component), and sufficient budgets EXIST for the finite site family
  (`exists_sufficient_budgets`, from the finiteness of every component at a return) — an existence theorem,
  not a selection rule, and no bound on companion lengths is derived from the stored prefix;
* **determinism across returns** (`completedArcs_ext_returns`): the first execution's aggregate, under
  agreement of a second return's correct oracle on the first execution's recorded answers (the relevant
  fresh geometry), is that second return's companion arc set — the stored record alone is NOT claimed to
  determine node (5): the agreement premise carries the fresh geometry;
* the same statements against the actual walker state at T_{i+2} through `W_returnTime`
  (`completedArcs_iff_walker`, `allArcs_sound_walker`);
* a **confinement corollary** preparing the next origin-curve reconstruction (`gamma3_cells_covered`): every
  cell of Γ_{i+3} carries a reconstructed Γ_{i+2} arc or a reconstructed companion arc.

Assumptions: `RealisesArcs`, `BlockAligned` (the propagated H1 facts inherited through the site
construction — `sites_sound`/`sites_complete` rest on `recoverParity2_correct` — finiteness, and the return
bridge), `PresentsOld`, `RotorOracleCorrect`. No odd return and no reflection invariance anywhere.
-/

namespace TurmiteLean.Parity
open Classical

/-- Transport of a curve period along an equality of tilings. -/
def CurvePeriod.transport {T T' : Configuration} {e₀ : LatticeHalfEdge} (h : T = T') (L : CurvePeriod T e₀) :
    CurvePeriod T' e₀ := h ▸ L

theorem CurvePeriod.transport_length {T T' : Configuration} {e₀ : LatticeHalfEdge} (h : T = T')
    (L : CurvePeriod T e₀) : (L.transport h).length = L.length := by
  subst h
  rfl

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-! ## One completed trace -/

/-- **Completion under an adequate budget**: from an entry start, with fuel at least a minimal positive
period of the start's T_{i+2} component, the trace closes and records exactly that period. -/
theorem traceCompanion_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) e₀) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    traceCompanion R o e₀ fuel =
      ⟨.closed, (visitPrefix R o e₀ L.length).reverse, transcriptPrefix R o e₀ L.length⟩ := by
  rw [traceCompanion_of_entry R o e₀ he fuel]
  have hT := lookupTiling2_eq hR hb o ho
  rw [traverse2From_complete R o e₀ (L.transport hT.symm) fuel (by rw [L.transport_length]; exact hf),
    L.transport_length]

/-- **A closed trace records exactly one directed period**: the first return defines a minimal positive
period of the actual T_{i+2} tiling, and the recorded path is the reverse of the visits of that period. -/
theorem traceCompanion_closed_period (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (fuel : Nat)
    (h : (traceCompanion R o e₀ fuel).outcome = .closed) :
    ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) e₀,
      (traceCompanion R o e₀ fuel).path = (visitPrefix R o e₀ L.length).reverse := by
  rw [traceCompanion_of_entry R o e₀ he fuel] at h ⊢
  obtain ⟨m, hm0, _, hper, hmin, hpath, _⟩ := traverse2From_closed_spec R o e₀ fuel e₀ [] h
  have hT := lookupTiling2_eq hR hb o ho
  rw [hT] at hper hmin
  refine ⟨⟨m, hm0, hper, fun k hk hk' => hmin k hk'.1 hk hk'.2⟩, ?_⟩
  rw [hpath, List.append_nil]

theorem traceCompanion_closed_length (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (fuel : Nat)
    (h : (traceCompanion R o e₀ fuel).outcome = .closed) (L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) e₀) :
    (traceCompanion R o e₀ fuel).path.length = L.length := by
  obtain ⟨L', hpath⟩ := traceCompanion_closed_period hR hb o ho e₀ he fuel h
  rw [hpath, List.length_reverse, visitPrefix_length]
  exact Nat.le_antisymm (L'.length_le L.length L.positive L.period) (L.length_le L'.length L'.positive L'.period)

/-- **Complete entry coverage with the actual tiles**: the recorded visits of a closed trace are exactly the
entry half-edges of the start's component, each with the actual T_{i+2} tile at its cell. -/
theorem traceCompanion_closed_mem (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (fuel : Nat)
    (h : (traceCompanion R o e₀ fuel).outcome = .closed) (v : Visit) :
    v ∈ (traceCompanion R o e₀ fuel).path ↔
      (TruchetOrientation.isEntry v.state = true ∧ (tiling (lapIter (i + 2) σ₀)).CurveConnected e₀ v.state ∧
        v.tile = tiling (lapIter (i + 2) σ₀) v.state.cell) := by
  obtain ⟨L, hpath⟩ := traceCompanion_closed_period hR hb o ho e₀ he fuel h
  have hT := lookupTiling2_eq hR hb o ho
  rw [hpath, List.mem_reverse, visitPrefix_mem]
  constructor
  · rintro ⟨n, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show TruchetOrientation.isEntry ((lookupTiling2 R o).curveGraph.power n e₀) = true
      rw [TruchetOrientation.power_entry]
      exact he
    · show (tiling (lapIter (i + 2) σ₀)).CurveConnected e₀ ((lookupTiling2 R o).curveGraph.power n e₀)
      rw [hT]
      exact (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_power e₀ n
    · show lookupTiling2 R o ((lookupTiling2 R o).curveGraph.power n e₀).cell =
        tiling (lapIter (i + 2) σ₀) ((lookupTiling2 R o).curveGraph.power n e₀).cell
      rw [hT]
  · rintro ⟨hent, hconn, htile⟩
    obtain ⟨n, hn, hne⟩ := (L.entry_iff he v.state hent).mp hconn
    refine ⟨n, hn, ?_⟩
    show v = ⟨(lookupTiling2 R o).curveGraph.power n e₀, lookupTiling2 R o ((lookupTiling2 R o).curveGraph.power n e₀).cell⟩
    rw [hT, hne, ← htile]

/-- **Complete tile-arc coverage**: the recorded arcs of a closed trace are exactly the registered arcs of the
start's component. -/
theorem traceCompanion_closed_arcs (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (fuel : Nat)
    (h : (traceCompanion R o e₀ fuel).outcome = .closed) (a : StoredArc) :
    a ∈ (traceCompanion R o e₀ fuel).path.map Visit.arc ↔
      arcsOf (tiling (lapIter (i + 2) σ₀)) ((tiling (lapIter (i + 2) σ₀)).CurveConnected e₀) a := by
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨_, hconn, htile⟩ := (traceCompanion_closed_mem hR hb o ho e₀ he fuel h v).mp hv
    refine ⟨v.state.side, hconn, ?_⟩
    show v.tile.corner v.state.side = (tiling (lapIter (i + 2) σ₀) v.state.cell).corner v.state.side
    rw [htile]
  · rintro ⟨s, hs, hc⟩
    obtain ⟨L, _⟩ := traceCompanion_closed_period hR hb o ho e₀ he fuel h
    obtain ⟨n, _, hq | hq⟩ := L.halfEdge_covered he ⟨a.cell, s⟩ hs
    · refine ⟨⟨(tiling (lapIter (i + 2) σ₀)).curveGraph.power n e₀,
        tiling (lapIter (i + 2) σ₀) ((tiling (lapIter (i + 2) σ₀)).curveGraph.power n e₀).cell⟩, ?_, ?_⟩
      · exact (traceCompanion_closed_mem hR hb o ho e₀ he fuel h _).mpr
          ⟨by rw [TruchetOrientation.power_entry]; exact he,
            (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_power e₀ n, rfl⟩
      · rw [hq]
        show (⟨a.cell, (tiling (lapIter (i + 2) σ₀) a.cell).corner s⟩ : StoredArc) = a
        rw [← hc]
    · refine ⟨⟨(tiling (lapIter (i + 2) σ₀)).curveGraph.power n e₀,
        tiling (lapIter (i + 2) σ₀) ((tiling (lapIter (i + 2) σ₀)).curveGraph.power n e₀).cell⟩, ?_, ?_⟩
      · exact (traceCompanion_closed_mem hR hb o ho e₀ he fuel h _).mpr
          ⟨by rw [TruchetOrientation.power_entry]; exact he,
            (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_power e₀ n, rfl⟩
      · rw [hq]
        show (⟨a.cell, (tiling (lapIter (i + 2) σ₀) a.cell).corner ((tiling (lapIter (i + 2) σ₀) a.cell).mate s)⟩ :
          StoredArc) = a
        rw [Tile.partner_same_corner, ← hc]

/-- **No premature repetition**: the recorded states of a closed trace are pairwise distinct. -/
theorem traceCompanion_closed_nodup (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e₀ : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e₀ = true) (fuel : Nat)
    (h : (traceCompanion R o e₀ fuel).outcome = .closed) :
    ((traceCompanion R o e₀ fuel).path.map Visit.state).Nodup ∧ (traceCompanion R o e₀ fuel).path.Nodup := by
  obtain ⟨L, hpath⟩ := traceCompanion_closed_period hR hb o ho e₀ he fuel h
  have hT := lookupTiling2_eq hR hb o ho
  have hstates : ((traceCompanion R o e₀ fuel).path.map Visit.state).Nodup := by
    rw [hpath, List.map_reverse]
    show List.Pairwise (fun a b => a ≠ b) ((visitPrefix R o e₀ L.length).map Visit.state).reverse
    rw [List.pairwise_reverse]
    unfold visitPrefix
    rw [List.map_map]
    have hcomp : (Visit.state ∘ visitOf R o) = id := funext (fun _ => rfl)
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
  have h' : List.Pairwise (fun a b : Visit => a.state ≠ b.state) (traceCompanion R o e₀ fuel).path :=
    List.pairwise_map.mp hstates
  show List.Pairwise (fun a b : Visit => a ≠ b) (traceCompanion R o e₀ fuel).path
  exact List.Pairwise.imp (fun hne heq => hne (congrArg Visit.state heq)) h'

/-! ## The receipts of the node-(5) fold -/

/-- Every recorded visit of every receipt lies on a lap-(i+2) attached companion, with the actual tile. -/
theorem receipt_path_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (rc : SiteReceipt) (hrc : rc ∈ foldSites R o (siteListOf R D) b)
    (v : Visit) (hv : v ∈ rc.result.path) :
    OnCompanion (lapIter (i + 2) σ₀) v.state ∧ v.tile = tiling (lapIter (i + 2) σ₀) v.state.cell := by
  obtain ⟨hstart, hres, hsite⟩ := foldSites_mem R o _ b rc hrc
  obtain ⟨hatt, hent⟩ := sites_sound hR hb hD rc.site.1 rc.site.2 hsite
  rw [hres, hstart, traceCompanion_of_entry R o _ hent] at hv
  rcases traverse2From_mem R o _ _ _ [] v hv with h0 | ⟨n, _, rfl⟩
  · cases h0
  · have hT := lookupTiling2_eq hR hb o ho
    refine ⟨⟨rc.site.1, rc.site.2, hatt, ?_⟩, ?_⟩
    · show (tiling (lapIter (i + 2) σ₀)).CurveConnected ⟨rc.site.1, rc.site.2⟩
        ((lookupTiling2 R o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩)
      rw [hT]
      exact (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_power _ n
    · show lookupTiling2 R o ((lookupTiling2 R o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩).cell =
        tiling (lapIter (i + 2) σ₀) ((lookupTiling2 R o).curveGraph.power n ⟨rc.site.1, rc.site.2⟩).cell
      rw [hT]

/-- **Soundness of every recorded companion arc** (closed or exhausted receipts alike). -/
theorem receipt_arcs_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (rc : SiteReceipt) (hrc : rc ∈ foldSites R o (siteListOf R D) b)
    (a : StoredArc) (ha : a ∈ rc.arcs) :
    arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a := by
  obtain ⟨v, hv, rfl⟩ := (SiteReceipt.mem_arcs rc a).mp ha
  obtain ⟨hon, htile⟩ := receipt_path_sound hR hb hD o ho b rc hrc v hv
  refine ⟨v.state.side, hon, ?_⟩
  show v.tile.corner v.state.side = (tiling (lapIter (i + 2) σ₀) v.state.cell).corner v.state.side
  rw [htile]

theorem allArcs_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (a : StoredArc) (ha : a ∈ allArcs (foldSites R o (siteListOf R D) b)) :
    arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a := by
  obtain ⟨rc, hrc, ha'⟩ := (mem_allArcs _ a).mp ha
  exact receipt_arcs_sound hR hb hD o ho b rc hrc a ha'

theorem completedArcs_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (a : StoredArc)
    (ha : a ∈ completedArcs (foldSites R o (siteListOf R D) b)) :
    arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a :=
  allArcs_sound hR hb hD o ho b a (completedArcs_subset_allArcs _ a ha)

/-- **Aggregate completeness under `AllClosed`**: every registered arc of every lap-(i+2) attached companion
is recorded by the closed receipt of one of the companion's sites. -/
theorem completedArcs_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc)
    (ha : arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a) :
    a ∈ completedArcs (foldSites R o (siteListOf R D) b) := by
  obtain ⟨s, ⟨x, u, hatt, hconn⟩, hc⟩ := ha
  obtain ⟨u', hu'mem, hu⟩ := sites_complete hR hb hD x u hatt
  obtain ⟨rc, hrc, hrs⟩ := foldSites_site_covered R o _ b (x, u') hu'mem
  obtain ⟨hstart, hres, _⟩ := foldSites_mem R o _ b rc hrc
  have hcl := hall rc hrc
  obtain ⟨_, hent⟩ := sites_sound hR hb hD x u' hu'mem
  have hstart' : rc.start = ⟨x, u'⟩ := by
    rw [hstart, hrs]
  rw [hstart'] at hres
  have hconn' : (tiling (lapIter (i + 2) σ₀)).CurveConnected ⟨x, u'⟩ ⟨a.cell, s⟩ := by
    rcases hu with rfl | rfl
    · exact hconn
    · exact (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_trans
        (AlternatingGraph.Connected.refl (G := (tiling (lapIter (i + 2) σ₀)).curveGraph) ⟨x, u'⟩).repairing hconn
  rw [mem_completedArcs]
  refine ⟨rc, hrc, hcl, ?_⟩
  show a ∈ rc.result.path.map Visit.arc
  rw [hres] at hcl ⊢
  exact (traceCompanion_closed_arcs hR hb o ho ⟨x, u'⟩ hent rc.fuel hcl a).mpr ⟨s, hconn', hc⟩

/-- **The aggregate is exactly the companion arc set** when every site trace completes. -/
theorem completedArcs_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    a ∈ completedArcs (foldSites R o (siteListOf R D) b) ↔
      arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a :=
  ⟨completedArcs_sound hR hb hD o ho b a, completedArcs_complete hR hb hD o ho b hall a⟩

/-- Through deduplication: the same set, with no repeated entry. -/
theorem dedup_completedArcs_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    a ∈ dedupArcs (completedArcs (foldSites R o (siteListOf R D) b)) ↔
      arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a := by
  rw [mem_dedupArcs]
  exact completedArcs_iff hR hb hD o ho b hall a

/-- **Several sites on one companion**: two closed receipts whose starts lie on one component record the same
arc set — a repeated component does not invalidate the aggregate. -/
theorem receipts_same_component (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (rc rc' : SiteReceipt) (hrc : rc ∈ foldSites R o (siteListOf R D) b)
    (hrc' : rc' ∈ foldSites R o (siteListOf R D) b) (hcl : rc.result.outcome = .closed)
    (hcl' : rc'.result.outcome = .closed)
    (hsame : (tiling (lapIter (i + 2) σ₀)).CurveConnected rc.start rc'.start) (a : StoredArc) :
    a ∈ rc.arcs ↔ a ∈ rc'.arcs := by
  obtain ⟨hstart, hres, hsite⟩ := foldSites_mem R o _ b rc hrc
  obtain ⟨hstart', hres', hsite'⟩ := foldSites_mem R o _ b rc' hrc'
  obtain ⟨_, hent⟩ := sites_sound hR hb hD rc.site.1 rc.site.2 hsite
  obtain ⟨_, hent'⟩ := sites_sound hR hb hD rc'.site.1 rc'.site.2 hsite'
  rw [← hstart] at hent
  rw [← hstart'] at hent'
  show a ∈ rc.result.path.map Visit.arc ↔ a ∈ rc'.result.path.map Visit.arc
  rw [hres] at hcl ⊢
  rw [hres'] at hcl' ⊢
  rw [traceCompanion_closed_arcs hR hb o ho rc.start hent rc.fuel hcl a,
    traceCompanion_closed_arcs hR hb o ho rc'.start hent' rc'.fuel hcl' a]
  constructor
  · rintro ⟨s, hs, hc⟩
    exact ⟨s, (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_trans
      ((tiling (lapIter (i + 2) σ₀)).curveGraph.connected_symm hsame) hs, hc⟩
  · rintro ⟨s, hs, hc⟩
    exact ⟨s, (tiling (lapIter (i + 2) σ₀)).curveGraph.connected_trans hsame hs, hc⟩

/-! ## Budgets -/

/-- **Adequate supplied budgets yield completion**: a budget at least a minimal period of each site's
component closes every site trace. -/
theorem foldSites_complete_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat)
    (hbud : ∀ (k : Nat) (hk : k < (siteListOf R D).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) ⟨((siteListOf R D)[k]'hk).1, ((siteListOf R D)[k]'hk).2⟩,
        L.length ≤ b ⟨k, hk⟩) :
    AllClosed (foldSites R o (siteListOf R D) b) := by
  intro rc hrc
  obtain ⟨k, hk', hrk⟩ := List.mem_iff_getElem.mp hrc
  have hk : k < (siteListOf R D).length := by
    rw [foldSites_length] at hk'
    exact hk'
  have hrc' : rc = ⟨(siteListOf R D)[k], b ⟨k, hk⟩, ⟨((siteListOf R D)[k]).1, ((siteListOf R D)[k]).2⟩,
      traceCompanion R o ⟨((siteListOf R D)[k]).1, ((siteListOf R D)[k]).2⟩ (b ⟨k, hk⟩)⟩ :=
    hrk.symm.trans (foldSites_getElem R o (siteListOf R D) b k hk)
  obtain ⟨L, hL⟩ := hbud k hk
  have hmem : (siteListOf R D)[k] ∈ siteListOf R D := List.getElem_mem hk
  obtain ⟨_, hent⟩ := sites_sound hR hb hD ((siteListOf R D)[k]).1 ((siteListOf R D)[k]).2 hmem
  rw [hrc']
  show (traceCompanion R o _ (b ⟨k, hk⟩)).outcome = .closed
  rw [traceCompanion_complete hR hb o ho _ hent L (b ⟨k, hk⟩) hL]

/-- **Sufficient budgets exist** for the finite site family: every component is finite at a return, so each
site's component has a minimal period. An existence statement, not a selection rule. -/
theorem exists_sufficient_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) :
    ∃ b : Fin (siteListOf R D).length → Nat, AllClosed (foldSites R o (siteListOf R D) b) := by
  refine ⟨fun k => (Classical.choice (exists_curvePeriod_at_return σ₀ hb (i + 2)
    ⟨((siteListOf R D)[k.1]'k.2).1, ((siteListOf R D)[k.1]'k.2).2⟩)).length, ?_⟩
  apply foldSites_complete_of_budgets hR hb hD o ho
  intro k hk
  exact ⟨Classical.choice (exists_curvePeriod_at_return σ₀ hb (i + 2) _), Nat.le_refl _⟩

/-! ## Against the actual walker state at T_{i+2} -/

theorem completedArcs_iff_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    a ∈ completedArcs (foldSites R o (siteListOf R D) b) ↔
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  exact completedArcs_iff hR hb hD o ho b hall a

theorem allArcs_sound_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (a : StoredArc) (ha : a ∈ allArcs (foldSites R o (siteListOf R D) b)) :
    arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols)
      (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  exact allArcs_sound hR hb hD o ho b a ha

/-! ## Across actual returns: the agreed fresh geometry carries node (5) -/

/-- Two actual returns realising the record, with correct oracles that AGREE on the first execution's
recorded answers: the first execution's aggregate is the second return's companion arc set. The stored
record alone is not claimed to determine node (5); the agreement premise carries the fresh geometry. -/
theorem completedArcs_ext_returns {σ₀' : SymbolField} {i' : Nat} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (hR' : RealisesArcs R σ₀' i') (hb' : BlockAligned σ₀') (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho' : RotorOracleCorrect σ₀' hb' i' R o') (b : Fin (siteListOf R D).length → Nat)
    (hagree : ∀ q ∈ SiteReceipt.combined (foldSites R o (siteListOf R D) b), q.AgreesRotor R o')
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (a : StoredArc) :
    (a ∈ completedArcs (foldSites R o (siteListOf R D) b) ↔
      arcsOf (tiling (lapIter (i + 2) σ₀)) (OnCompanion (lapIter (i + 2) σ₀)) a) ∧
    (a ∈ completedArcs (foldSites R o (siteListOf R D) b) ↔
      arcsOf (tiling (lapIter (i' + 2) σ₀')) (OnCompanion (lapIter (i' + 2) σ₀')) a) := by
  have hdet := foldSites_det R o o' (siteListOf R D) b hagree
  refine ⟨completedArcs_iff hR hb hD o ho b hall a, ?_⟩
  rw [← hdet]
  rw [← hdet] at hall
  exact completedArcs_iff hR' hb' hD o' ho' b hall a

/-! ## A confinement corollary for the next origin curve -/

/-- Every cell of Γ_{i+3} carries a reconstructed Γ_{i+2} arc or a reconstructed companion arc — the
presentation data of the next origin-curve reconstruction (not performed here). -/
theorem gamma3_cells_covered (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell)
    (hx : GammaCell (lapIter (i + 3) σ₀) x) :
    (∃ a ∈ reconstructedArcs R (reconstructGamma R D).path, a.cell = x) ∨
      ∃ a ∈ completedArcs (foldSites R o (siteListOf R D) b), a.cell = x := by
  have hx' : GammaCells σ₀ (i + 2 + 1) x := hx
  rcases gammaCells_succ_subset σ₀ (i + 2) x hx' with h | h
  · obtain ⟨s, hs⟩ := h
    left
    refine ⟨⟨x, (tiling (lapIter (i + 2) σ₀) x).corner s⟩, ?_, rfl⟩
    exact (arcs_iff hR hb hD _).mpr ⟨s, hs, rfl⟩
  · obtain ⟨s, hs⟩ := h
    right
    refine ⟨⟨x, (tiling (lapIter (i + 2) σ₀) x).corner s⟩, ?_, rfl⟩
    exact completedArcs_complete hR hb hD o ho b hall _ ⟨s, hs, rfl⟩

end Actual

end TurmiteLean.Parity
