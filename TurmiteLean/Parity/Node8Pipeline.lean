import TurmiteLean.Parity.Node8Exchange

/-!
# Node (8) on the actual node-(7) result: branches, correspondence, soundness, completeness, footprints

* `node8 : Node7Result → Node8Output` consumes the node-(7) result. A failed preparation propagates
  (`failed prep`); a processed result whose preparation is not ready is a malformed input (`malformed src`);
  a processed ready result yields the finite data `exchangeData r par`, flagged `complete` when the readiness
  check holds and `incomplete` otherwise. The source result — captured geometry, receipts, cache and events —
  is retained on every branch (`node8_src`); node (8) adds no event (`node8_events`): it is a pure
  transformation of captured data.
* **The consumed result**: `node7Run_processed_shape` identifies the parity carried by any processed `node7Run`
  output with `assembledParity3` of the replay and the fold actually produced; at an actual return the
  pipeline's run is processed with the pipeline's own replay and parity (`node7Run_actual`).
* **Soundness without budgets** (realisation, block alignment with its propagated H1 facts, presentation,
  correct rotor and visitedness oracles, completed companion fold, odd return, reflection invariance,
  representative-label correctness): every resolved exchange decision is correct (`exchangeDecision_sound_true`,
  `exchangeDecision_sound_false`, `exchangeCells_sound`) and every returned site is a lap-(i+3) site whose
  representative is an entry half-edge off Γ_{i+3} on the other arc (`canonicalSites_sound`).
* **Completeness under adequate trace budgets** (the precise premise of the node-(7) completeness): the
  readiness check succeeds (`readiness8_actual`), the exchange collection is exactly `Exchanged (lapIter (i+3)
  σ₀)` on every cell, outside Γ_{i+3} included (`exchangeCells_iff_actual`), the canonical sites are sound and
  complete for `SiteAt σ₀ (i+3)` with uniqueness by cell (`canonicalSites_complete`,
  `canonicalSites_unique_cell`), and the pipeline returns `complete` (`node8_complete_actual`). Nothing assumes
  the exchange-set equality, site coverage or parity completeness: all are derived from node (7).
* The walker-return restatements through `W_returnTime` (`exchangeCells_iff_walker`,
  `canonicalSites_sound_walker`).
* **Footprints**: both accounting phases are kept explicit — `node7PrepFootprint` (schedule preparation, dummy
  inputs) and `node7Executed` (node (6) plus the completed fold); `node7TotalFootprint` is their explicit
  concatenation with its bound (`node7TotalFootprint_length`); `node7Executed_length` alone is NOT a total bound.
  Node (8) retains all captured accounting (`node7Executed_eq_node8`) and adds nothing. **Determinism**
  (`node8_det`) follows from the reviewed node-(7) determinism with its preparation premise and explicit
  index/vector transport.
-/

namespace TurmiteLean.Parity
open Classical

/-- The events of a node-(7) result: the completed fold's, none on a failure. -/
def Node7Result.events : Node7Result → List Event
  | .failed _ => []
  | .processed _ fold _ => fold.2.2

/-- The node-(8) output. -/
inductive Node8Output where
  | failed (prep : Node7Prep)
  | malformed (src : Node7Result)
  | incomplete (src : Node7Result) (data : ExchangeData)
  | complete (src : Node7Result) (data : ExchangeData)

/-- The source result retained by every branch. -/
def Node8Output.src : Node8Output → Node7Result
  | .failed prep => .failed prep
  | .malformed src => src
  | .incomplete src _ => src
  | .complete src _ => src

def Node8Output.events (out : Node8Output) : List Event := out.src.events

/-- **Node (8)**: a pure transformation of the node-(7) result. -/
def node8 : Node7Result → Node8Output
  | .failed prep => .failed prep
  | .processed prep fold par =>
    match prep with
    | .ready l rs r ctxs =>
      if readiness8 r par then .complete (.processed (.ready l rs r ctxs) fold par) (exchangeData r par)
      else .incomplete (.processed (.ready l rs r ctxs) fold par) (exchangeData r par)
    | .prefixIncomplete out => .malformed (.processed (.prefixIncomplete out) fold par)
    | .companionIncomplete rs => .malformed (.processed (.companionIncomplete rs) fold par)
    | .replayIncomplete l rs r => .malformed (.processed (.replayIncomplete l rs r) fold par)

theorem node8_failed (prep : Node7Prep) : node8 (.failed prep) = .failed prep := rfl

theorem node8_ready_complete (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) (ctxs : List DecisionContext)
    (fold : List ReceiptDX × CurveCache × List Event) (par : Cell → Option Parity) (h : readiness8 r par = true) :
    node8 (.processed (.ready l rs r ctxs) fold par) = .complete (.processed (.ready l rs r ctxs) fold par) (exchangeData r par) := by
  simp only [node8, h, ↓reduceIte]

theorem node8_ready_incomplete (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) (ctxs : List DecisionContext)
    (fold : List ReceiptDX × CurveCache × List Event) (par : Cell → Option Parity) (h : readiness8 r par = false) :
    node8 (.processed (.ready l rs r ctxs) fold par) = .incomplete (.processed (.ready l rs r ctxs) fold par) (exchangeData r par) := by
  simp only [node8, h, Bool.false_eq_true, ↓reduceIte]

/-- **The source is retained on every branch.** -/
theorem node8_src : ∀ res : Node7Result, (node8 res).src = res
  | .failed _ => rfl
  | .processed prep fold par => by
    cases prep with
    | ready l rs r ctxs =>
      cases h : readiness8 r par
      · rw [node8_ready_incomplete l rs r ctxs fold par h]
        rfl
      · rw [node8_ready_complete l rs r ctxs fold par h]
        rfl
    | prefixIncomplete out => rfl
    | companionIncomplete rs => rfl
    | replayIncomplete l rs r => rfl

/-- **Node (8) adds no event**: its events are the source's. -/
theorem node8_events (res : Node7Result) : (node8 res).events = res.events := by
  unfold Node8Output.events
  rw [node8_src]

/-- A complete output comes only from a processed ready result whose readiness check holds. -/
theorem node8_complete_iff (res : Node7Result) (src : Node7Result) (data : ExchangeData) :
    node8 res = .complete src data ↔
      ∃ l rs r ctxs fold par, res = .processed (.ready l rs r ctxs) fold par ∧ src = res ∧ readiness8 r par = true ∧
        data = exchangeData r par := by
  constructor
  · intro h
    cases res with
    | failed prep => cases h
    | processed prep fold par =>
      cases prep with
      | ready l rs r ctxs =>
        cases hr : readiness8 r par
        · rw [node8_ready_incomplete l rs r ctxs fold par hr] at h
          cases h
        · rw [node8_ready_complete l rs r ctxs fold par hr] at h
          cases h
          exact ⟨l, rs, r, ctxs, fold, par, rfl, rfl, hr, rfl⟩
      | prefixIncomplete out => cases h
      | companionIncomplete rs => cases h
      | replayIncomplete l rs r => cases h
  · rintro ⟨l, rs, r, ctxs, fold, par, rfl, rfl, hr, rfl⟩
    exact node8_ready_complete l rs r ctxs fold par hr

/-! ## The consumed node-(7) result -/

section Consumed
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)

/-- **The parity carried by a processed run** is `assembledParity3` of the replay of its (ready) preparation and
of the fold actually produced. -/
theorem node7Run_processed_shape (prep : Node7Prep) (fold : List ReceiptDX × CurveCache × List Event)
    (par : Cell → Option Parity) (h : node7Run R D o b ov b7 w = .processed prep fold par) :
    ∃ l rs r ctxs, prep = .ready l rs r ctxs ∧ node7Prepare R D o b = .ready l rs r ctxs ∧
      fold = compressedFold R o ov (node7Items R D o b b7) w ∧
      par = assembledParity3 R (reconstructGamma R D).path r fold.1 := by
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    rw [node7Run_ready R D o b ov b7 w l rs r ctxs hp] at h
    cases h
    exact ⟨l, rs, r, ctxs, rfl, rfl, rfl, rfl⟩
  | prefixIncomplete out =>
    rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at h
    cases h
  | companionIncomplete rs =>
    rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at h
    cases h
  | replayIncomplete l rs r =>
    rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at h
    cases h

/-- A failed run propagates through node (8) without further work. -/
theorem node8_of_failed_run (h : (node7Prepare R D o b).isReady = false) :
    node8 (node7Run R D o b ov b7 w) = .failed (node7Prepare R D o b) := by
  rw [node7Run_failed R D o b ov b7 w h]
  rfl

/-- **Node (8) retains all captured accounting**: the node-(7) executed transcript is the node-(6) part followed
by the events node (8) carries. -/
theorem node7Executed_eq_node8 :
    node7Executed R D o b ov b7 w = (node6Q R D o b).2.map Event.query ++ (node8 (node7Run R D o b ov b7 w)).events := by
  rw [node8_events]
  unfold node7Executed Node7Result.events
  cases node7Run R D o b ov b7 w <;> rfl

/-- Both accounting phases, explicitly: the schedule preparation's footprint (dummy inputs) and the executed
transcript (node (6) plus the completed fold, whose inputs are the external residual answers). -/
noncomputable def node7TotalFootprint : List Event :=
  node7PrepFootprint R D o b ov b7 ++ node7Executed R D o b ov b7 w

/-- The total bound includes the preparation explicitly; `node7Executed_length` alone is not a total bound. -/
theorem node7TotalFootprint_length :
    (node7TotalFootprint R D o b ov b7 w).length ≤
      eventBudgetX (node7Items R D o b b7) + (budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7)) := by
  unfold node7TotalFootprint
  rw [List.length_append]
  have h1 : (node7PrepFootprint R D o b ov b7).length ≤ eventBudgetX (node7Items R D o b b7) :=
    foldDX_events_length R o ov dummyAnswer (node7Items R D o b b7) CurveCache.empty
  have h2 := node7Executed_length R D o b ov b7 w
  omega

/-- The preparation part's inputs are bookkeeping values (0); they are never residual answers. -/
theorem node7TotalFootprint_prep_inputs (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ node7PrepFootprint R D o b ov b7) : v = 0 :=
  node7PrepFootprint_inputs R D o b ov b7 req v h

end Consumed

/-! ## Determinism from the reviewed node-(7) determinism -/

theorem node8_det (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))) :
    node8 (node7Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)) = node8 (node7Run R D o b ov b7 w) := by
  rw [(node7_det R D o o' b ov ov' h b7 hprep w hfold).1]

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- The pipeline's replay and parity at an actual return. -/
theorem node8_actual_shape (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) :
    node8 (node7Run R D o b ov b7 w) =
      (if readiness8 (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
            (compressedFold R o ov (node7Items R D o b b7) w).1) then
        Node8Output.complete (node7Run R D o b ov b7 w)
          (exchangeData (replayGamma3 R D (foldSites R o (siteListOf R D) b))
            (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
              (compressedFold R o ov (node7Items R D o b b7) w).1))
       else Node8Output.incomplete (node7Run R D o b ov b7 w)
          (exchangeData (replayGamma3 R D (foldSites R o (siteListOf R D) b))
            (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
              (compressedFold R o ov (node7Items R D o b b7) w).1))) := by
  rw [node7Run_actual hR hb hD o ho b hall ov b7 w, node7Prepare_actual hR hb hD o ho b hall]
  cases h : readiness8 (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)
  · rw [node8_ready_incomplete _ _ _ _ _ _ h]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [node8_ready_complete _ _ _ _ _ _ h]
    simp only [↓reduceIte]

/-! ### Soundness without budgets -/

/-- A resolved "exchanged" decision is correct. -/
theorem exchangeDecision_sound_true (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell)
    (h : exchangeDecision (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) x = some true) :
    Exchanged (lapIter (i + 3) σ₀) x := by
  have hc := passCount3_eq hR hb hD o ho b hall x
  rcases (exchangeDecision_true_iff _ _ x).mp h with h2 | ⟨h1, hp⟩
  · exact (exchanged_iff _ x).mpr (Or.inr (by rw [← hc]; exact h2))
  · have hv : visitCount (lapIter (i + 3) σ₀) x = 1 := by rw [← hc]; exact h1
    have hpar := node7Run_parity_correct hR hb hi hρ hD o ho ov hov b hall b7 w hw x 1 hp
    exact (exchanged_single_iff _ x hv).mpr hpar.symm

/-- A resolved "not exchanged" decision is correct. -/
theorem exchangeDecision_sound_false (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell)
    (h : exchangeDecision (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) x = some false) :
    ¬ Exchanged (lapIter (i + 3) σ₀) x := by
  have hc := passCount3_eq hR hb hD o ho b hall x
  rcases (exchangeDecision_false_iff _ _ x).mp h with h0 | ⟨h1, p, hp, hp1⟩
  · exact not_exchanged_of_zero _ x (by rw [← hc]; exact h0)
  · have hv : visitCount (lapIter (i + 3) σ₀) x = 1 := by rw [← hc]; exact h1
    have hpar := node7Run_parity_correct hR hb hi hρ hD o ho ov hov b hall b7 w hw x p hp
    intro hex
    exact hp1 (hpar.trans ((exchanged_single_iff _ x hv).mp hex))

theorem exchangeCells_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell)
    (h : x ∈ exchangeCells (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)) :
    Exchanged (lapIter (i + 3) σ₀) x :=
  exchangeDecision_sound_true hR hb hi hρ hD o ho ov hov b hall b7 w hw x ((mem_exchangeCells _ _ x).mp h).2

/-- **Every returned site is a lap-(i+3) site** whose representative is an entry half-edge off Γ_{i+3}, on the
other arc of the cell's T_{i+3} tile (the tile BEFORE lap i+3). -/
theorem canonicalSites_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell) (u : Side)
    (h : (x, u) ∈ canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)) :
    SiteAt σ₀ (i + 3) x u ∧ TruchetOrientation.isEntry (⟨x, u⟩ : LatticeHalfEdge) = true ∧
      ∃ s : Side, OnGamma (lapIter (i + 3) σ₀) ⟨x, s⟩ ∧ u ≠ s ∧ u ≠ (tiling (lapIter (i + 3) σ₀) x).mate s := by
  obtain ⟨st, hst, hstx, h1, hpar, hu⟩ := (mem_canonicalSites _ _ x u).mp h
  obtain ⟨hent, hon⟩ := (replayStates_mem_actual hR hb hD o ho b hall st).mp hst
  have hc := passCount3_eq hR hb hD o ho b hall x
  have hv : visitCount (lapIter (i + 3) σ₀) x = 1 := by rw [← hc]; exact h1
  have hpar' := node7Run_parity_correct hR hb hi hρ hD o ho ov hov b hall b7 w hw x 1 hpar
  have hex : Exchanged (lapIter (i + 3) σ₀) x := (exchanged_single_iff _ x hv).mpr hpar'.symm
  have hon' : OnGamma (lapIter (i + 3) σ₀) ⟨x, st.side⟩ := by
    rw [← hstx]
    exact hon
  have hent' : entryB (oddColour x) st.side = true := by
    rw [← hstx, ← isEntry_eq']
    exact hent
  have hoff : ¬ OnGamma (lapIter (i + 3) σ₀) ⟨x, u⟩ := by
    rw [hu]
    exact other_entry_off_single _ x st.side hv hon' hent'
  obtain ⟨hne1, hne2⟩ := otherEntry_off_arc x st.side hent' (tiling (lapIter (i + 3) σ₀))
  refine ⟨⟨hv, hex, hoff⟩, ?_, st.side, hon', ?_, ?_⟩
  · rw [hu, isEntry_eq']
    exact otherEntry_entry x st.side
  · rw [hu]
    exact hne1
  · rw [hu]
    exact hne2

/-! ### Completeness under adequate budgets -/

/-- **The finite readiness check succeeds** at an actual return under adequate budgets. -/
theorem readiness8_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    readiness8 (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) = true := by
  rw [readiness8_iff]
  intro x hx
  have hc := passCount3_eq hR hb hD o ho b hall x
  refine ⟨by rw [hc]; exact visitCount_le_two _ x, fun h1 => ?_⟩
  have hg : GammaCell (lapIter (i + 3) σ₀) x := (gammaCell_iff _ x).mpr (by rw [← hc]; omega)
  obtain ⟨p, hp, _⟩ := node7Run_parity_complete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x hg
  exact ⟨p, hp⟩

/-- **The exchange collection is exactly F_{i+3}** on every cell, outside Γ_{i+3} included. -/
theorem exchangeCells_iff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (x : Cell) :
    x ∈ exchangeCells (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) ↔ Exchanged (lapIter (i + 3) σ₀) x := by
  constructor
  · exact exchangeCells_sound hR hb hi hρ hD o ho ov hov b hall b7 w hw x
  · intro hex
    have hc := passCount3_eq hR hb hD o ho b hall x
    rw [mem_exchangeCells_iff]
    rcases (exchanged_iff _ x).mp hex with ⟨h1, hp⟩ | h2
    · right
      refine ⟨by rw [hc]; exact h1, ?_⟩
      have hg : GammaCell (lapIter (i + 3) σ₀) x := (gammaCell_iff _ x).mpr (by omega)
      obtain ⟨p, hpp, hpe⟩ := node7Run_parity_complete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x hg
      rw [hpp, hpe, hp]
    · left
      rw [hc]
      exact h2

/-- **The canonical sites are complete** for the lap-(i+3) sites: every site is listed, any side of its
other arc being the representative or its T_{i+3} tile mate. -/
theorem canonicalSites_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (x : Cell) (u' : Side) (h : SiteAt σ₀ (i + 3) x u') :
    ∃ u, (x, u) ∈ canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) ∧
      (u' = u ∨ u' = (tiling (lapIter (i + 3) σ₀) x).mate u) := by
  obtain ⟨h1, hex, hoff⟩ := h
  have hc := passCount3_eq hR hb hD o ho b hall x
  obtain ⟨p, hp_on, hp_pair⟩ : ∃ p, OnGamma (lapIter (i + 3) σ₀) ⟨x, p⟩ ∧
      (p = (entryPair (oddColour x)).1 ∨ p = (entryPair (oddColour x)).2) := by
    rcases (visitCount_one_iff _ x).mp h1 with ⟨hh, _⟩ | ⟨_, hh⟩
    · exact ⟨_, hh, Or.inl rfl⟩
    · exact ⟨_, hh, Or.inr rfl⟩
  have hpent : entryB (oddColour x) p = true := (entry_iff_pair _ p).mpr hp_pair
  have hmem : (⟨x, p⟩ : LatticeHalfEdge) ∈ replayStates (replayGamma3 R D (foldSites R o (siteListOf R D) b)) :=
    (replayStates_mem_actual hR hb hD o ho b hall _).mpr ⟨by rw [isEntry_eq']; exact hpent, hp_on⟩
  have hg : GammaCell (lapIter (i + 3) σ₀) x := (gammaCell_iff _ x).mpr (by omega)
  obtain ⟨q, hq, hqe⟩ := node7Run_parity_complete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x hg
  have hq1 : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov (node7Items R D o b b7) w).1 x = some 1 := by
    rw [hq, hqe, (exchanged_single_iff _ x h1).mp hex]
  refine ⟨otherEntry x p, (mem_canonicalSites _ _ x _).mpr ⟨⟨x, p⟩, hmem, rfl, by rw [hc]; exact h1, hq1, rfl⟩, ?_⟩
  have hu'e : entryB (oddColour x) (arcEntry (oddColour x) (tiling (lapIter (i + 3) σ₀) x) u') = true :=
    arcEntry_entry _ _ _
  have hu'off : ¬ OnGamma (lapIter (i + 3) σ₀) ⟨x, arcEntry (oddColour x) (tiling (lapIter (i + 3) σ₀) x) u'⟩ :=
    fun hh => hoff ((onGamma_arcEntry _ x u').mp hh)
  have hae : arcEntry (oddColour x) (tiling (lapIter (i + 3) σ₀) x) u' = otherEntry x p := by
    rcases otherEntry_pair x p hpent with ⟨hs, ho'⟩ | ⟨hs, ho'⟩
    · rw [ho']
      rcases (entry_iff_pair _ _).mp hu'e with h' | h'
      · exfalso
        apply hu'off
        rw [h', ← hs]
        exact hp_on
      · exact h'
    · rw [ho']
      rcases (entry_iff_pair _ _).mp hu'e with h' | h'
      · exact h'
      · exfalso
        apply hu'off
        rw [h', ← hs]
        exact hp_on
  rcases arcEntry_mem (oddColour x) (tiling (lapIter (i + 3) σ₀) x) u' with h' | h'
  · left
    rw [← hae, h']
  · right
    rw [← hae, h', Tile.mate_involutive]

/-- **The pipeline returns `complete`** at an actual return under adequate budgets, with the pipeline's own data. -/
theorem node8_complete_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    node8 (node7Run R D o b ov b7 w) = .complete (node7Run R D o b ov b7 w)
      (exchangeData (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (compressedFold R o ov (node7Items R D o b b7) w).1)) := by
  rw [node8_actual_shape hR hb hD o ho b hall ov b7 w]
  have h := readiness8_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  simp only [h, ↓reduceIte]

/-! ### At the actual walker return -/

theorem exchangeCells_iff_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (x : Cell) :
    x ∈ exchangeCells (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) ↔
      Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols x := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact exchangeCells_iff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x

theorem canonicalSites_sound_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell) (u : Side)
    (h : (x, u) ∈ canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)) :
    AttachedAt (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols x u := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact (canonicalSites_sound hR hb hi hρ hD o ho ov hov b hall b7 w hw x u h).1

end Actual

end TurmiteLean.Parity
