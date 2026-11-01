import TurmiteLean.Parity.RequestLocalisation
import TurmiteLean.Parity.Node7Schedule
import TurmiteLean.Parity.Node11Schedule
import TurmiteLean.Parity.SemanticState

/-!
# Request localisation IV: the stage-level lift and the semantic blank instance

Corollaries of `RequestLocalisation.lean` kept in their own module, so that the localisation modules import only
what they use. Nothing new is executed: the stage items, the schedule and the folds are the reviewed ones.

**Stage level.** For an item list carrying the generated node-(7) contexts (`CarriesNode7`), under the reviewed
premises of `node7_items_valid`, every scheduled request originates from a generated node-(7) context
(`rc.ctx ∈ node7Contexts …`, `rc.ctx.kind = .node7`) whose cell is a `Node7Domain` cell; the context is valid, the
components of its start and of the request's entry are certified, and no side r of the decision cell with
`rc.ctx.OtherArc σ₀ i r` (off the start's arc; validity provides a role side of this kind) lies on the request's
component (`node7_request_localisation`). Likewise for node (11), with `CarriesNode11` and `node11_items_valid`
(`node11_request_localisation`). `node7Domain_of_valid` and `node11Domain_of_valid` read the domain off a valid
context of the given kind.

**The semantic blank instance.** With the semantic projection `observeArcs blank i` (`observeArcs_realises`) and
the actual restricted oracles `actualRotorOracle` and `actualVisOracle` of `SemanticState.lean` (witnesses that read
actual history; correct by `actualRotorOracle_correct`, `actualVisOracle_correct`), the blank-start theorems hold with
the emitted-request premise as their only hypothesis (`blank_semantic_request_certificate`,
`blank_semantic_request_walker`, `blank_semantic_request_visited`). They restrict any request so emitted on the
blank trajectory; they do not assert that one is emitted.
-/

namespace TurmiteLean.Parity

/-! ## The decision domain of a valid context -/

/-- A valid context of node-(7) kind has a `Node7Domain` cell (its `Domain` clause, read at the kind). -/
theorem node7Domain_of_valid {σ₀ : SymbolField} {i : Nat} (ctx : DecisionContext) (hk : ctx.kind = .node7)
    (hv : ValidContext σ₀ i ctx) : Node7Domain σ₀ i ctx.cell := by
  obtain ⟨hd, _⟩ := hv
  cases ctx with
  | mk k cell other =>
    have hk' : k = .node7 := hk
    subst hk'
    exact hd

/-- A valid context of node-(11) kind has a `Node11Domain` cell (its `Domain` clause, read at the kind). -/
theorem node11Domain_of_valid {σ₀ : SymbolField} {i : Nat} (ctx : DecisionContext) (hk : ctx.kind = .node11)
    (hv : ValidContext σ₀ i ctx) : Node11Domain σ₀ i ctx.cell := by
  obtain ⟨hd, _⟩ := hv
  cases ctx with
  | mk k cell other =>
    have hk' : k = .node11 := hk
    subst hk'
    exact hd

/-! ## The stage-level lift -/

section Stages
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Node (7).** For items carrying the generated node-(7) contexts, under the reviewed premises of
`node7_items_valid` (a realising record presented by `D`, block alignment, a correct rotor oracle, closed site
traces): every scheduled request originates from a receipt of the empty-cache fold whose context is a generated
node-(7) context, of kind node (7), at a `Node7Domain` cell and valid; the components of its start and of the
request's entry are certified; and no side r of the decision cell with `rc.ctx.OtherArc σ₀ i r` lies on the
request's component. -/
theorem node7_request_localisation (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (items : List (DecisionContext × Nat)) (hitems : CarriesNode7 R D o b items)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ rc ∈ (foldDXFromEmpty R o ov dummyAnswer items).1, ∃ v, rc.result.input = some (req, v) ∧
      rc.ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ∧
      rc.ctx.kind = .node7 ∧ Node7Domain σ₀ i rc.ctx.cell ∧ ValidContext σ₀ i rc.ctx ∧
      ComponentCertificate σ₀ i rc.ctx.start ∧ ComponentCertificate σ₀ i req.entry ∧
      ∀ r, rc.ctx.OtherArc σ₀ i r → ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨rc.ctx.cell, r⟩ := by
  obtain ⟨rc, hrc, v, hin, hitem, _, _, _, _, _, hC1, hC2, _, _⟩ :=
    scheduleD_request_origin hR hb o ho ov items dummyAnswer req hreq
  have hmem : rc.ctx ∈
      node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) := by
    rw [← hitems]
    exact List.mem_map.mpr ⟨(rc.ctx, rc.fuel), hitem, rfl⟩
  have hk : rc.ctx.kind = .node7 := node7Contexts_kind _ _ _ rc.ctx hmem
  have hv : ValidContext σ₀ i rc.ctx := node7_items_valid hR hb hD o ho b hall items hitems (rc.ctx, rc.fuel) hitem
  refine ⟨rc, hrc, v, hin, hmem, hk, node7Domain_of_valid rc.ctx hk hv, hv, hC1, hC2, fun r hor => ?_⟩
  rw [receiptDX_exec R o ov dummyAnswer items CurveCache.empty rc hrc] at hin
  exact traceDX_input_no_role_arc hR hb o ho ov dummyAnswer rc.ctx hv rc.cacheBefore rc.fuel req v hin r hor

/-- **Node (11).** The same for items carrying the generated node-(11) contexts, under the reviewed premises of
`node11_items_valid` (additionally sound and complete fossil sites and closed fossil traces): the originating
context is a generated node-(11) context at a `Node11Domain` cell, valid, with certified components, and no side
r of the decision cell with `rc.ctx.OtherArc σ₀ i r` lies on the request's component. -/
theorem node11_request_localisation (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9))
    (items : List (DecisionContext × Nat))
    (hitems : CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) items)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ rc ∈ (foldDXFromEmpty R o ov dummyAnswer items).1, ∃ v, rc.result.input = some (req, v) ∧
      rc.ctx ∈ node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ∧
      rc.ctx.kind = .node11 ∧ Node11Domain σ₀ i rc.ctx.cell ∧ ValidContext σ₀ i rc.ctx ∧
      ComponentCertificate σ₀ i rc.ctx.start ∧ ComponentCertificate σ₀ i req.entry ∧
      ∀ r, rc.ctx.OtherArc σ₀ i r → ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨rc.ctx.cell, r⟩ := by
  obtain ⟨rc, hrc, v, hin, hitem, _, _, _, _, _, hC1, hC2, _, _⟩ :=
    scheduleD_request_origin hR hb o ho ov items dummyAnswer req hreq
  have hmem : rc.ctx ∈ node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) := by
    rw [← hitems]
    exact List.mem_map.mpr ⟨(rc.ctx, rc.fuel), hitem, rfl⟩
  have hk : rc.ctx.kind = .node11 := node11Contexts_kind _ _ _ _ rc.ctx hmem
  have hv : ValidContext σ₀ i rc.ctx :=
    node11_items_valid hR hb hD o ho b hall sites hs hc b9 hall9 items hitems (rc.ctx, rc.fuel) hitem
  refine ⟨rc, hrc, v, hin, hmem, hk, node11Domain_of_valid rc.ctx hk hv, hv, hC1, hC2, fun r hor => ?_⟩
  rw [receiptDX_exec R o ov dummyAnswer items CurveCache.empty rc hrc] at hin
  exact traceDX_input_no_role_arc hR hb o ho ov dummyAnswer rc.ctx hv rc.cacheBefore rc.fuel req v hin r hor

end Stages

/-! ## The semantic blank instance -/

/-- **The blank trajectory with the semantic stored state and the actual rotor oracle**: an emitted request's
components are certified — the only hypothesis is the emitted request. (`blank_traceDX_input_certificate` with
R := `observeArcs blank i`, `observeArcs_realises` and `actualRotorOracle_correct`.) -/
theorem blank_semantic_request_certificate (i : Nat)
    (ov : {u : Cell // ¬ (observeArcs blank i).erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i)) ov a
      ctx c fuel).input = some (req, v)) :
    ComponentCertificate blank i ctx.start ∧ ComponentCertificate blank i req.entry :=
  blank_traceDX_input_certificate (observeArcs_realises blank i) _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) ov a ctx c fuel req v hin

/-- **The same on the actual blank walker** at the absolute return times of i, i+1, i+2, i+3
(`blank_traceDX_input_walker` with the semantic record and the actual rotor oracle). -/
theorem blank_semantic_request_walker (i : Nat)
    (ov : {u : Cell // ¬ (observeArcs blank i).erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i)) ov a
      ctx c fuel).input = some (req, v)) : ∀ k, k ≤ 3 →
      (∀ q, (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols).CurveConnected
          req.entry q ↔
        (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
          req.entry q) ∧
      ¬ OnGamma (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols req.entry ∧
      ¬ MeetsLine (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols)
        req.entry ∧
      ∀ (w : Cell) (s : Side),
        (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
          req.entry ⟨w, s⟩ →
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols w =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols w ∧
        tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols w =
          tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols w ∧
        (∀ s' : Side, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
        (∀ s' : Side, historyParity blank blank_blockAligned (i + k) ⟨w, s'⟩ =
          historyParity blank blank_blockAligned i ⟨w, s'⟩) ∧
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).visited w =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited w :=
  blank_traceDX_input_walker (observeArcs_realises blank i) _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) ov a ctx c fuel req v hin

/-- **Actual visitedness on the blank trajectory**, with the semantic record and BOTH actual oracles: every cell of
an emitted request's component is visited by the actual blank walker at the return times of i, i+1, i+2, i+3
(`blank_traceDX_input_walker_visited` with `actualVisOracle_correct`). -/
theorem blank_semantic_request_visited (i : Nat) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i))
      (actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel).input = some (req, v))
    (w : Cell) (s : Side)
    (hw : (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
      req.entry ⟨w, s⟩) :
    ∀ k, k ≤ 3 → (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).visited w = true :=
  blank_traceDX_input_walker_visited (observeArcs_realises blank i) _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) _
    (actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel req v hin w s hw

end TurmiteLean.Parity
