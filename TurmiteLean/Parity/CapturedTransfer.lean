import TurmiteLean.Parity.CapturedProjections
import TurmiteLean.Parity.IterationCompletion

/-!
# The reviewed guarantees of the finite iteration, transferred to the captured runner

Every corollary below is stated about the CAPTURED runner's own projections (`runCaptured` and the projections of
`CapturedIteration.lean` and `CapturedProjections.lean`) and is derived from the reviewed theorems of
`PacketIteration.lean` … `IterationCompletion.lean` through the proved correspondence (`erase_runCaptured`,
`CapturedTrace.account_erase`, `CapturedTrace.observe_erase`, `CapturedTrace.views_toStageView`,
`CapturedTrace.reached_eq_erase`, `CapturedTrace.handoffs_erase`, `CapturedTrace.records_erase`, …). Each premise
of a reviewed theorem is DERIVED from the corresponding premise about the captured runner — no equality or
transport premise is assumed. The semantic predicates `StageSoundAt`, `StageCompleteAt` and `HandoffAtReturn` are
the reviewed ones, unchanged; σ₀ is the original trajectory and the indices are absolute.

* **Lawful access and answer provenance** (`CapturedTrace.account_agrees_self`, `CapturedTrace.segment_agrees_self`,
  `runCaptured_account_lawful`, `runCaptured_account_agrees_self`).
* **The nested-call evaluator** (`CapturedTrace.segment_eq_eval`, `CapturedTrace.account_queries_eq_eval`, read
  with the stored footprints; `runCaptured_account_queries_eq_eval_reviewed`, the reviewed statement).
* **Footprint determinism from agreement on the first execution's captured account** (`runCaptured_det` and its
  corollaries — account, executed stages, stored outcomes' oracle-free data, failure, counts, produced records and
  presentations, unconsumed suffix, view data, segments; `runCaptured_stage_det_chain`).
* **Independently decoded input transport** (`runCaptured_stage_det_inputs` in the reviewed chain coordinates;
  `runCaptured_stored_det_inputs` for the stored decoded inputs, as dependent pairs with their hand-offs).
* **Observable data versus retained closures** (`runCaptured_det_closures`: equal observations, different final
  hand-offs).
* **Successful-prefix actual-history soundness** (`runCaptured_sound`, `runCaptured_final_sound`,
  `runCaptured_sound_prefix`, `runCaptured_logical_timestamps`, `runCaptured_segment_timestamps`,
  `runCaptured_account_timestamps`).
* **Conditional completion at T_{i+2n}** (`runCaptured_complete`, `runCaptured_complete_receipts`,
  `runCaptured_complete_stages`, `runCaptured_complete_nil`).

Not claimed: anything about the reviewed predicates beyond the reviewed theorems; equality of retained closures;
executable extraction, machine-level evaluation counts or runtime costs; packet existence; automatic budgets;
infinite iteration; joint caches or vectors; residual elimination; Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The captured runner's projections are the reviewed runner's -/

section RunEq
variable (pks : List InputPacket) (h : Handoff)

theorem runCaptured_account_eq : (runCaptured h pks).account = (runPackets h pks).account := by
  rw [CapturedTrace.account_erase, erase_runCaptured]

theorem runCaptured_observe_eq : (runCaptured h pks).observe = (runPackets h pks).observe := by
  rw [CapturedTrace.observe_erase, erase_runCaptured]

theorem runCaptured_executed_eq : (runCaptured h pks).executed = (runPackets h pks).executed := by
  rw [CapturedTrace.executed_erase, erase_runCaptured]

theorem runCaptured_reached_eq : (runCaptured h pks).reached = (runPackets h pks).reached := by
  rw [CapturedTrace.reached_eq_erase, erase_runCaptured]

theorem runCaptured_handoffs_eq : (runCaptured h pks).handoffs = (runPackets h pks).handoffs := by
  rw [CapturedTrace.handoffs_erase, erase_runCaptured]

theorem runCaptured_records_eq : (runCaptured h pks).records = (runPackets h pks).records := by
  rw [CapturedTrace.records_erase, erase_runCaptured]

theorem runCaptured_final_eq : (runCaptured h pks).final = (runPackets h pks).final := by
  rw [CapturedTrace.final_erase, erase_runCaptured]

theorem runCaptured_segments_eq : (runCaptured h pks).segments = (runPackets h pks).segments := by
  rw [CapturedTrace.segments_erase, erase_runCaptured]

/-- An agreement premise on the captured account IS the agreement premise on the reviewed account. -/
theorem runCaptured_premise {P : Query → Prop} (hu : ∀ q, Event.query q ∈ (runCaptured h pks).account → P q) :
    ∀ q, Event.query q ∈ (runPackets h pks).account → P q :=
  fun q hq => hu q (by rw [runCaptured_account_eq]; exact hq)

end RunEq

/-! ## Lawful original-domain access and answer provenance -/

/-- **Answer provenance**: every question of the captured account carries the starting hand-off's own oracle
answer (transferred from `PacketTrace.account_agrees_self`). -/
theorem CapturedTrace.account_agrees_self {h : Handoff} (t : CapturedTrace h) :
    ∀ q, Event.query q ∈ t.account → q.AgreesWith h.state h.rotor h.vis := by
  rw [t.account_erase]
  exact t.erase.account_agrees_self

/-- Every recorded answer of every captured segment is the starting hand-off's own oracle answer. -/
theorem CapturedTrace.segment_agrees_self {h : Handoff} (t : CapturedTrace h) (seg : List Event)
    (hseg : seg ∈ t.segments) : ∀ q, Event.query q ∈ seg → q.AgreesWith h.state h.rotor h.vis :=
  fun q hq => t.account_agrees_self q (t.mem_account_of_segment seg hseg _ hq)

section Initial
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pks : List InputPacket)

/-- **Lawful access in the ORIGINAL domains** for the captured account. -/
theorem runCaptured_account_lawful : ∀ ev ∈ (runCaptured (Handoff.initial R D o ov) pks).account, ev.Lawful R :=
  (runCaptured (Handoff.initial R D o ov) pks).account_lawful

/-- **Every question of the captured account carries the original oracles' own answer.** -/
theorem runCaptured_account_agrees_self :
    ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o ov :=
  (runCaptured (Handoff.initial R D o ov) pks).account_agrees_self

end Initial

/-! ## The nested-call evaluator -/

/-- The stored footprint of a stage at a chain's terminal hand-off agrees with the chain's terminal oracles. -/
theorem stored_footprint_agrees_chain (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (H : Handoff)
    (pk : InputPacket) (out : StageOutcome H.state H.presentation (StageInputs H.state H.presentation H.rotor H.vis))
    (hout : H.stage pk = out) (e : H = chainHandoff R₀ o₀ ov₀ Rs D) :
    ∀ q, Event.query q ∈ out.footprint → q.AgreesWith (chainRecord R₀ Rs) (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) := by
  subst hout
  subst e
  exact stageRun_footprint_agrees_self _ _ _ _ pk

/-- **The nested-call evaluator, per captured segment**: the questions of a captured segment are the transcript of
the reviewed `chainEvalRequests` on the requests of the STORED footprint's logical questions (the reviewed
`chainUnderlyingEvents_eq_eval`; its provenance premise derived from the stored provenance and the view's place). -/
theorem CapturedTrace.segment_eq_eval {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state)
    (hv : v ∈ t.views) :
    eventQueries (chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful) =
      (chainEvalRequests h.state h.rotor h.vis v.chain (requestsOfQueries (chainRecord h.state v.chain)
        (eventQueries v.outcome.footprint) (eventQueries_lawful _ _ v.lawful))).2 :=
  chainUnderlyingEvents_eq_eval h.state h.rotor h.vis v.chain _ _
    (stored_footprint_agrees_chain h.state h.rotor h.vis v.chain v.start.presentation v.start v.packet v.outcome
      v.provenance (t.views_spec v hv).2.2.1)

/-- **The captured account's questions are the concatenation, stage by stage, of the nested-call evaluator's
transcripts on the stored footprints.** -/
theorem CapturedTrace.account_queries_eq_eval {h : Handoff} (t : CapturedTrace h) :
    eventQueries t.account = (t.views.map (fun v =>
      (chainEvalRequests h.state h.rotor h.vis v.chain (requestsOfQueries (chainRecord h.state v.chain)
        (eventQueries v.outcome.footprint) (eventQueries_lawful _ _ v.lawful))).2)).flatten := by
  rw [t.account_eq_flatten_segments, eventQueries_flatten]
  unfold CapturedTrace.segments
  rw [List.map_map]
  exact congrArg List.flatten (List.map_congr_left (fun v hv => t.segment_eq_eval v hv))

/-- The reviewed form of the evaluator correspondence for the captured runner. -/
theorem runCaptured_account_queries_eq_eval_reviewed (pks : List InputPacket) (h : Handoff) :
    eventQueries (runCaptured h pks).account = ((runPackets h pks).views.map (fun v =>
      (chainEvalRequests h.state h.rotor h.vis v.chain (requestsOfQueries (chainRecord h.state v.chain)
        (eventQueries (stageRun (chainRecord h.state v.chain) v.start.presentation (chainRotor h.state h.rotor v.chain)
          (chainVis h.state h.vis v.chain) v.packet).footprint)
        (eventQueries_lawful _ _ (stageRun_footprint_lawful _ _ _ _ v.packet)))).2)).flatten := by
  rw [runCaptured_account_eq]
  exact (runPackets h pks).account_queries_eq_eval

/-! ## Footprint determinism -/

/-- **Footprint determinism of the captured runner.** For the same original record, presentation and finite
packet list, a second ORIGINAL oracle pair agreeing with every question of the FIRST execution's CAPTURED account
gives the same captured observation. The premise of the reviewed `runPackets_det` is derived through
`runCaptured_premise`; the conclusion is transferred through `CapturedTrace.observe_erase`. -/
theorem runCaptured_det (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂) :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).observe = (runCaptured (Handoff.initial R D o ov) pks).observe := by
  rw [runCaptured_observe_eq, runCaptured_observe_eq]
  exact runPackets_det pks R D o o₂ ov ov₂ (runCaptured_premise pks _ hu)

section DetCorollaries
variable (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
  (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
include hu

/-- **Equal captured accounts.** -/
theorem runCaptured_det_account :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).account = (runCaptured (Handoff.initial R D o ov) pks).account :=
  congrArg PacketObservation.account (runCaptured_det pks R D o o₂ ov ov₂ hu)

/-- Equal executed stages: every stored outcome forgotten, and every produced record and presentation. -/
theorem runCaptured_det_executed :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).executed = (runCaptured (Handoff.initial R D o ov) pks).executed :=
  congrArg PacketObservation.stages (runCaptured_det pks R D o o₂ ov ov₂ hu)

/-- **The stored outcomes have equal oracle-free data**, stage by stage, failures included. -/
theorem runCaptured_det_receipts :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).receipts.map StageReceipt.observed =
      (runCaptured (Handoff.initial R D o ov) pks).receipts.map StageReceipt.observed := by
  rw [CapturedTrace.receipts_observed, CapturedTrace.receipts_observed, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

/-- Equal failed stages: the same oracle-free failed outcome at the same record and presentation, or none. -/
theorem runCaptured_det_failure :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).failure.map StageReceipt.observed =
      (runCaptured (Handoff.initial R D o ov) pks).failure.map StageReceipt.observed := by
  rw [CapturedTrace.failure_observed, CapturedTrace.failure_observed, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

theorem runCaptured_det_advances :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).advances = (runCaptured (Handoff.initial R D o ov) pks).advances := by
  rw [← CapturedTrace.executed_advances, ← CapturedTrace.executed_advances, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

theorem runCaptured_det_attempted :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).attempted = (runCaptured (Handoff.initial R D o ov) pks).attempted := by
  rw [← CapturedTrace.executed_attempted, ← CapturedTrace.executed_attempted, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

theorem runCaptured_det_stopped :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).stopped = (runCaptured (Handoff.initial R D o ov) pks).stopped := by
  rw [← CapturedTrace.executed_stopped, ← CapturedTrace.executed_stopped, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

/-- **Equal produced records and presentations**, in order. -/
theorem runCaptured_det_produced :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).produced = (runCaptured (Handoff.initial R D o ov) pks).produced := by
  rw [← CapturedTrace.executed_produced, ← CapturedTrace.executed_produced, runCaptured_det_executed pks R D o o₂ ov ov₂ hu]
  rfl

/-- **Equal produced record chains.** -/
theorem runCaptured_det_records :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).records = (runCaptured (Handoff.initial R D o ov) pks).records := by
  rw [runCaptured_records_eq, runCaptured_records_eq]
  exact runPackets_det_records pks R D o o₂ ov ov₂ (runCaptured_premise pks _ hu)

/-- Equal unconsumed suffixes (the unused-tail metadata). -/
theorem runCaptured_det_unconsumed :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).unconsumed =
      (runCaptured (Handoff.initial R D o ov) pks).unconsumed := by
  rw [runCaptured_unconsumed_eq_drop, runCaptured_unconsumed_eq_drop, runCaptured_det_attempted pks R D o o₂ ov ov₂ hu]

end DetCorollaries

/-- The view data of a captured trace are the view data of the erased trace. -/
theorem CapturedTrace.views_data {h : Handoff} (t : CapturedTrace h) :
    t.views.map (fun v => v.toStageView.data) = t.erase.views.map StageView.data := by
  rw [← t.views_toStageView, List.map_map]
  rfl

/-- **Equal view data**: the two captured executions ran their stages at the same indices, on the same chains of
preceding records, at the same presentations and on the same packets. -/
theorem runCaptured_det_views (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂) :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).views.map (fun v => v.toStageView.data) =
      (runCaptured (Handoff.initial R D o ov) pks).views.map (fun v => v.toStageView.data) := by
  rw [CapturedTrace.views_data, CapturedTrace.views_data, erase_runCaptured, erase_runCaptured]
  exact runPackets_det_views pks R D o o₂ ov ov₂ (runCaptured_premise pks _ hu)

/-- **Equal captured segments**: the stored footprints of the second execution, translated to ITS original oracles,
are the first execution's translated stored footprints, stage by stage. -/
theorem runCaptured_det_segments (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂) :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).segments = (runCaptured (Handoff.initial R D o ov) pks).segments := by
  have hu' := runCaptured_premise pks _ hu
  rw [runCaptured_segments_eq, runCaptured_segments_eq]
  have e₂ : (runPackets (Handoff.initial R D o₂ ov₂) pks).segments =
      ((runPackets (Handoff.initial R D o₂ ov₂) pks).views.map StageView.data).map
        (fun d => chainStageSegment R o₂ ov₂ d.2.1 d.2.2.1 d.2.2.2) := by
    unfold PacketTrace.segments
    rw [List.map_map]
    rfl
  rw [e₂, runPackets_det_views pks R D o o₂ ov ov₂ hu', List.map_map]
  unfold PacketTrace.segments
  exact List.map_congr_left (fun v hv => (runPackets_stage_det_chain pks R D o o₂ ov ov₂ hu' v hv).2.2.2)

/-- Two stored outcomes at the terminal hand-offs of the same chain over two root oracle pairs have equal
oracle-free data when the reviewed stages there have equal forgotten outcomes. -/
theorem stored_observed_eq_of_chain (R₀ : StoredArcState) (o₀ o₂ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ ov₂ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (pk : InputPacket)
    (r₁ r₂ : StageReceipt) (hp₁ : r₁.packet = pk) (hp₂ : r₂.packet = pk) (e₁ : r₁.start = chainHandoff R₀ o₀ ov₀ Rs D)
    (e₂ : r₂.start = chainHandoff R₀ o₂ ov₂ Rs D)
    (hf : ((chainHandoff R₀ o₂ ov₂ Rs D).stage pk).forget = ((chainHandoff R₀ o₀ ov₀ Rs D).stage pk).forget) :
    r₂.observed = r₁.observed := by
  cases r₁ with
  | mk start₁ packet₁ outcome₁ prov₁ =>
    cases r₂ with
    | mk start₂ packet₂ outcome₂ prov₂ =>
      simp only at hp₁ hp₂ e₁ e₂
      subst hp₁
      subst hp₂
      subst prov₁
      subst prov₂
      subst e₁
      subst e₂
      exact congrArg (fun s => (⟨(chainRecord R₀ Rs, D), s⟩ :
        (p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit)) hf

/-- **The k-th stored stage through the k-link chain** (the reviewed `runPackets_stage_det_chain`, transferred).
For every captured view of the first execution, the second execution has the view at the same index, chain and
packet, at the terminal hand-off of the SAME chain over ITS OWN original oracles; the two stored outcomes have
equal oracle-free data, and the two translated stored footprints are equal. -/
theorem runCaptured_stage_det_chain (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (v : CapturedView R) (hv : v ∈ (runCaptured (Handoff.initial R D o ov) pks).views) :
    v.start = chainHandoff R o ov v.chain v.start.presentation ∧
      ∃ v₂ ∈ (runCaptured (Handoff.initial R D o₂ ov₂) pks).views, v₂.index = v.index ∧ v₂.chain = v.chain ∧
        v₂.packet = v.packet ∧ v₂.start = chainHandoff R o₂ ov₂ v.chain v.start.presentation ∧
        v₂.receipt.observed = v.receipt.observed ∧
        chainUnderlyingEvents R o₂ ov₂ v₂.chain v₂.outcome.footprint v₂.lawful =
          chainUnderlyingEvents R o ov v.chain v.outcome.footprint v.lawful := by
  have hu' := runCaptured_premise pks _ hu
  have hv' : v.toStageView ∈ (runPackets (Handoff.initial R D o ov) pks).views := by
    rw [← erase_runCaptured, ← CapturedTrace.views_toStageView]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨hst, ⟨w₂, hw₂, hi, hc, hp, hs₂⟩, hf, hseg⟩ := runPackets_stage_det_chain pks R D o o₂ ov ov₂ hu' _ hv'
  have hw₂' : w₂ ∈ (runCaptured (Handoff.initial R D o₂ ov₂) pks).views.map CapturedView.toStageView := by
    rw [CapturedTrace.views_toStageView, erase_runCaptured]
    exact hw₂
  obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hw₂'
  have hc' : v₂.chain = v.chain := hc
  have hp' : v₂.packet = v.packet := hp
  have hs₂' : v₂.start = chainHandoff R o₂ ov₂ v.chain v.start.presentation := hs₂
  refine ⟨hst, v₂, hv₂, hi, hc', hp', hs₂', ?_, ?_⟩
  · exact stored_observed_eq_of_chain R o o₂ ov ov₂ v.chain v.start.presentation v.packet v.receipt v₂.receipt rfl hp'
      hst hs₂' hf
  · have hpres : v₂.start.presentation = v.start.presentation := by
      rw [hs₂']
      rfl
    have e₂ : chainUnderlyingEvents R o₂ ov₂ v₂.chain v₂.outcome.footprint v₂.lawful =
        chainStageSegment R o₂ ov₂ v₂.chain v₂.start.presentation v₂.packet :=
      (runCaptured (Handoff.initial R D o₂ ov₂) pks).segment_eq_chainStageSegment v₂ hv₂
    have e₁ : chainUnderlyingEvents R o ov v.chain v.outcome.footprint v.lawful =
        chainStageSegment R o ov v.chain v.start.presentation v.packet :=
      (runCaptured (Handoff.initial R D o ov) pks).segment_eq_chainStageSegment v hv
    rw [e₂, e₁, hc', hpres, hp']
    exact hseg

/-! ## Independently decoded input transport -/

/-- **Input transport at every depth, derived** (the reviewed `runPackets_stage_det_inputs`, transferred): when the
first captured execution's k-th stage — at the k-link chain of its preceding records — decodes `s`, the second
execution's k-th stage at the same chain over its own original oracles, on the same packet, decodes exactly the
reviewed transport of `s`; and the second execution's captured view of that stage sits at that hand-off. -/
theorem runCaptured_stage_det_inputs (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (v : CapturedView R) (hv : v ∈ (runCaptured (Handoff.initial R D o ov) pks).views)
    (s : StageInputs (chainRecord R v.chain) v.start.presentation (chainRotor R o v.chain) (chainVis R ov v.chain))
    (hs : ((chainHandoff R o ov v.chain v.start.presentation).stage v.packet).decoded = some s) :
    v.start = chainHandoff R o ov v.chain v.start.presentation ∧
      (∃ v₂ ∈ (runCaptured (Handoff.initial R D o₂ ov₂) pks).views, v₂.index = v.index ∧ v₂.chain = v.chain ∧
        v₂.packet = v.packet ∧ v₂.start = chainHandoff R o₂ ov₂ v.chain v.start.presentation) ∧
      ∃ hu' : (∀ q, Event.query q ∈ s.chronological →
          q.AgreesWith (chainRecord R v.chain) (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain)),
        ((chainHandoff R o₂ ov₂ v.chain v.start.presentation).stage v.packet).decoded =
          some (s.transportAlong (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain) hu') := by
  obtain ⟨hst, v₂, hv₂, hi, hc, hp, hs₂, _, _⟩ := runCaptured_stage_det_chain pks R D o o₂ ov ov₂ hu v hv
  have hv' : v.toStageView ∈ (runPackets (Handoff.initial R D o ov) pks).views := by
    rw [← erase_runCaptured, ← CapturedTrace.views_toStageView]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  exact ⟨hst, ⟨v₂, hv₂, hi, hc, hp, hs₂⟩,
    runPackets_stage_det_inputs pks R D o o₂ ov ov₂ (runCaptured_premise pks _ hu) _ hv' s hs⟩

/-- The decoded inputs stored at a hand-off, as a dependent pair with the hand-off, are the reviewed stage's at any
equal hand-off. -/
theorem stored_decoded_eq (H : Handoff) (pk : InputPacket)
    (out : StageOutcome H.state H.presentation (StageInputs H.state H.presentation H.rotor H.vis))
    (hout : H.stage pk = out) (H' : Handoff) (e : H = H') :
    (⟨H, out.decoded⟩ : (X : Handoff) × Option (StageInputs X.state X.presentation X.rotor X.vis)) =
      ⟨H', (H'.stage pk).decoded⟩ := by
  subst hout
  subst e
  rfl

/-- **Input transport for the STORED decoded inputs**: if the first captured execution's stored outcome at view `v`
decodes `s` — stated as an equation of dependent pairs (hand-off, decoded inputs), the hand-off being the
terminal hand-off of the view's chain — then the second captured execution's stored outcome at the view with the
same index, chain and packet decodes exactly the reviewed transport of `s`, at the terminal hand-off of the same
chain over its own original oracles. -/
theorem runCaptured_stored_det_inputs (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (v : CapturedView R) (hv : v ∈ (runCaptured (Handoff.initial R D o ov) pks).views)
    (s : StageInputs (chainRecord R v.chain) v.start.presentation (chainRotor R o v.chain) (chainVis R ov v.chain))
    (hs : (⟨v.start, v.outcome.decoded⟩ : (X : Handoff) × Option (StageInputs X.state X.presentation X.rotor X.vis)) =
      ⟨chainHandoff R o ov v.chain v.start.presentation, some s⟩) :
    ∃ v₂ ∈ (runCaptured (Handoff.initial R D o₂ ov₂) pks).views, v₂.index = v.index ∧ v₂.chain = v.chain ∧
      v₂.packet = v.packet ∧
      ∃ hu' : (∀ q, Event.query q ∈ s.chronological →
          q.AgreesWith (chainRecord R v.chain) (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain)),
        (⟨v₂.start, v₂.outcome.decoded⟩ : (X : Handoff) × Option (StageInputs X.state X.presentation X.rotor X.vis)) =
          ⟨chainHandoff R o₂ ov₂ v.chain v.start.presentation,
            some (s.transportAlong (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain) hu')⟩ := by
  have hst := ((runCaptured (Handoff.initial R D o ov) pks).views_spec v hv).2.2.1
  have h1 := (stored_decoded_eq v.start v.packet v.outcome v.provenance _ hst).symm.trans hs
  have hdec : ((chainHandoff R o ov v.chain v.start.presentation).stage v.packet).decoded = some s :=
    eq_of_heq (Sigma.mk.inj h1).2
  obtain ⟨_, ⟨v₂, hv₂, hi, hc, hp, hs₂⟩, hu', htr⟩ :=
    runCaptured_stage_det_inputs pks R D o o₂ ov ov₂ hu v hv s hdec
  refine ⟨v₂, hv₂, hi, hc, hp, hu', ?_⟩
  rw [stored_decoded_eq v₂.start v₂.packet v₂.outcome v₂.provenance _ hs₂, hp, htr]
  rfl

/-! ## What equal observations do not say: the retained closures -/

/-- **Equal observations, different retained closures** (the reviewed `runPackets_det_closures`, transferred): if
the two original rotor oracles differ at a cell outside the material of the original record and of every record
the first captured execution produced, the two captured executions have equal observations while their final
hand-offs are different. Equality of observable data is not equality of retained oracle closures. -/
theorem runCaptured_det_closures (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runCaptured (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (x : Cell) (hx : ∀ S ∈ R :: (runCaptured (Handoff.initial R D o ov) pks).records, ¬ S.Material x)
    (hne : o₂ ⟨x, hx R List.mem_cons_self⟩ ≠ o ⟨x, hx R List.mem_cons_self⟩) :
    (runCaptured (Handoff.initial R D o₂ ov₂) pks).observe = (runCaptured (Handoff.initial R D o ov) pks).observe ∧
      (runCaptured (Handoff.initial R D o₂ ov₂) pks).final ≠ (runCaptured (Handoff.initial R D o ov) pks).final := by
  have hx' : ∀ S ∈ R :: (runPackets (Handoff.initial R D o ov) pks).records, ¬ S.Material x := by
    rw [← runCaptured_records_eq]
    exact hx
  refine ⟨runCaptured_det pks R D o o₂ ov ov₂ hu, ?_⟩
  rw [runCaptured_final_eq, runCaptured_final_eq]
  exact (runPackets_det_closures pks R D o o₂ ov ov₂ (runCaptured_premise pks _ hu) x hx' hne).2

/-! ## Successful-prefix actual-history soundness -/

section Main
variable {R₀ : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- The per-stage soundness premise at the captured run's reached hand-offs IS the premise at the reviewed run's. -/
theorem runCaptured_stages_premise (h : Handoff) (pks : List InputPacket)
    {P : Nat → Handoff → InputPacket → Prop}
    (hst : ∀ k (hk : k < pks.length) (h' : Handoff), (runCaptured h pks).reached k = some h' → P k h' (pks[k]'hk)) :
    ∀ k (hk : k < pks.length) (h' : Handoff), (runPackets h pks).reached k = some h' → P k h' (pks[k]'hk) := by
  rw [← runCaptured_reached_eq]
  exact hst

/-- **Conditional actual-history soundness of every successful prefix of the captured runner.** From
`RealisesArcs R₀ σ₀ i`, `BlockAligned σ₀`, odd i, `ReflInvariant σ₀`, `PresentsOld R₀ D` and correct original
restricted oracles, with the reviewed `StageSoundAt` premise at every hand-off the CAPTURED run reaches (the k-th at
the absolute index i + 2k): every reached hand-off is at T_{i+2k}; every produced hand-off, the k-th carrying
R_{k+1}, is at T_{i+2(k+1)}; every produced record realises its return; every produced prefix of the record chain
satisfies `ChainRealises σ₀ i R₀`; the final hand-off is at T_{i+2·advances}. -/
theorem runCaptured_sound (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (∀ k (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
        HandoffAtReturn σ₀ hb (i + 2 * k) h) ∧
      (∀ k (hk : k < (runCaptured (Handoff.initial R₀ D o ov) pks).handoffs.length),
        HandoffAtReturn σ₀ hb (i + 2 * (k + 1)) ((runCaptured (Handoff.initial R₀ D o ov) pks).handoffs[k])) ∧
      (∀ k (hk : k < (runCaptured (Handoff.initial R₀ D o ov) pks).records.length),
        RealisesArcs ((runCaptured (Handoff.initial R₀ D o ov) pks).records[k]) σ₀ (i + 2 * (k + 1))) ∧
      (∀ k ≤ (runCaptured (Handoff.initial R₀ D o ov) pks).advances,
        ChainRealises σ₀ i R₀ ((runCaptured (Handoff.initial R₀ D o ov) pks).records.take k)) ∧
      HandoffAtReturn σ₀ hb (i + 2 * (runCaptured (Handoff.initial R₀ D o ov) pks).advances)
        (runCaptured (Handoff.initial R₀ D o ov) pks).final := by
  have hst := runCaptured_stages_premise _ pks hstages
  rw [runCaptured_reached_eq, runCaptured_handoffs_eq, runCaptured_records_eq, CapturedTrace.advances_erase,
    runCaptured_final_eq, erase_runCaptured]
  exact runPackets_sound hR hb hi hρ hD o ho ov hov pks hst

/-- The final hand-off of the captured run is at T_{i+2·advances}, whether or not the run stopped. -/
theorem runCaptured_final_sound (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) pks).final.state σ₀
        (i + 2 * (runCaptured (Handoff.initial R₀ D o ov) pks).advances) ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).final.state =
        chainRecord R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records := by
  have hst := runCaptured_stages_premise _ pks hstages
  rw [runCaptured_records_eq, CapturedTrace.advances_erase, runCaptured_final_eq, erase_runCaptured]
  exact runPackets_final_sound hR hb hi hρ hD o ho ov hov pks hst

/-- **A later failed stage does not invalidate an earlier successful prefix** of the captured runner. -/
theorem runCaptured_sound_prefix (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (l₁ l₂ : List InputPacket)
    (hstages : ∀ k (hk : k < l₁.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) l₁).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (l₁[k]'hk)) :
    ∀ k (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) l₁).reached k = some h →
      (runCaptured (Handoff.initial R₀ D o ov) (l₁ ++ l₂)).reached k = some h ∧ HandoffAtReturn σ₀ hb (i + 2 * k) h :=
  fun k h he => ⟨runCaptured_reached_prefix l₁ l₂ _ k h he,
    (runCaptured_sound hR hb hi hρ hD o ho ov hov l₁ hstages).1 k h he⟩

/-- **Logical questions of the k-th stored stage carry T_{i+2k} answers**: every question of the stored footprint of
the captured view at index k is lawful at its hand-off and answered with the T_{i+2k} value. -/
theorem runCaptured_logical_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ v ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).views, ∀ q, Event.query q ∈ v.outcome.footprint →
      (∃ x r, q = .rotor x r ∧ ¬ v.start.state.Material x ∧ r = rotorOf (lapIter (i + 2 * v.index) σ₀ x)) ∨
      (∃ u w, q = .vis u w ∧ ¬ v.start.state.erase.NDom u ∧
        w = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * v.index))).visited u) := by
  intro v hv q hq
  obtain ⟨hreach, _⟩ := runCaptured_sound hR hb hi hρ hD o ho ov hov pks hstages
  obtain ⟨_, _, _, ho', hov'⟩ := hreach v.index v.start
    ((runCaptured (Handoff.initial R₀ D o ov) pks).views_spec v hv).1
  rw [← v.provenance] at hq
  exact stageRun_query_timestamps hb v.start.rotor ho' v.start.vis hov' v.packet q hq

/-- The chain of a captured view has its index as length. -/
theorem CapturedTrace.view_chain_length {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state)
    (hv : v ∈ t.views) : v.chain.length = v.index :=
  t.erase.view_chain_length v.toStageView (by
    rw [← t.views_toStageView]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩)

/-- **Translated questions of every captured segment, reconciled through every level they traversed** (the reviewed
`runPackets_segment_timestamps`, transferred to the stored footprints). -/
theorem runCaptured_segment_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ v ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).views,
      ∀ q', Event.query q' ∈ chainUnderlyingEvents R₀ o ov v.chain v.outcome.footprint v.lawful →
        (∃ x r, q' = .rotor x r ∧ (∀ j ≤ v.chain.length, ¬ (chainLevel R₀ v.chain j).Material x) ∧
          ∀ j ≤ v.chain.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
        (∃ u w, q' = .vis u w ∧
          (∀ j < v.chain.length, ¬ (chainLevel R₀ v.chain j).erase.NDom u ∧ ¬ ForcedVisited (chainLevel R₀ v.chain j) u) ∧
          ¬ (chainRecord R₀ v.chain).erase.NDom u ∧
          ∀ j ≤ v.chain.length, w = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u) := by
  intro v hv q' hq'
  have e : chainUnderlyingEvents R₀ o ov v.chain v.outcome.footprint v.lawful =
      chainStageSegment R₀ o ov v.chain v.start.presentation v.packet :=
    (runCaptured (Handoff.initial R₀ D o ov) pks).segment_eq_chainStageSegment v hv
  have hq'' : Event.query q' ∈ chainStageSegment R₀ o ov v.chain v.start.presentation v.packet := by
    rw [← e]
    exact hq'
  have hv' : v.toStageView ∈ (runPackets (Handoff.initial R₀ D o ov) pks).views := by
    rw [← erase_runCaptured, ← CapturedTrace.views_toStageView]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  exact runPackets_segment_timestamps hR hb hi hρ hD o ho ov hov pks
    (runCaptured_stages_premise _ pks hstages) v.toStageView hv' q' hq''

/-- **Every question of the captured account** lies in the captured segment of one stored stage, whose chain has
that stage's index as length, and carries the reconciliation through the levels it traversed. -/
theorem runCaptured_account_timestamps (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hstages : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageSoundAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ q', Event.query q' ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).account →
      ∃ v ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).views,
        Event.query q' ∈ chainUnderlyingEvents R₀ o ov v.chain v.outcome.footprint v.lawful ∧ v.chain.length = v.index ∧
        ((∃ x r, q' = .rotor x r ∧ (∀ j ≤ v.chain.length, ¬ (chainLevel R₀ v.chain j).Material x) ∧
            ∀ j ≤ v.chain.length, r = rotorOf (lapIter (i + 2 * j) σ₀ x)) ∨
          (∃ u w, q' = .vis u w ∧
            (∀ j < v.chain.length, ¬ (chainLevel R₀ v.chain j).erase.NDom u ∧
              ¬ ForcedVisited (chainLevel R₀ v.chain j) u) ∧
            ¬ (chainRecord R₀ v.chain).erase.NDom u ∧
            ∀ j ≤ v.chain.length, w = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2 * j))).visited u)) := by
  intro q' hq'
  rw [(runCaptured (Handoff.initial R₀ D o ov) pks).account_eq_flatten_segments] at hq'
  obtain ⟨seg, hseg, hmem⟩ := List.mem_flatten.mp hq'
  unfold CapturedTrace.segments at hseg
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hseg
  exact ⟨v, hv, hmem, (runCaptured (Handoff.initial R₀ D o ov) pks).view_chain_length v hv,
    runCaptured_segment_timestamps hR hb hi hρ hD o ho ov hov pks hstages v hv q' hmem⟩

/-! ## Conditional completion at T_{i+2n} -/

/-- **Conditional completion of n stages of the captured runner.** From the base hypotheses at T_i, with the reviewed
`StageCompleteAt` required at every hand-off the CAPTURED run reaches (the k-th at index i + 2k): a list of n
packets gives n successful advances and n attempts, nothing unconsumed, n produced records, a final record at the
terminal of the produced chain realising T_{i+2n} with its presentation and oracles correct there, and the whole
produced chain realising its returns. -/
theorem runCaptured_complete (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured (Handoff.initial R₀ D o ov) pks).stopped = false ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).advances = pks.length ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).attempted = pks.length ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).unconsumed = [] ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).records.length = pks.length ∧
      RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) pks).final.state σ₀ (i + 2 * pks.length) ∧
      HandoffAtReturn σ₀ hb (i + 2 * pks.length) (runCaptured (Handoff.initial R₀ D o ov) pks).final ∧
      (runCaptured (Handoff.initial R₀ D o ov) pks).final.state =
        chainRecord R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) pks).records := by
  have hc := runCaptured_stages_premise _ pks hcond
  rw [CapturedTrace.stopped_erase, CapturedTrace.advances_erase, CapturedTrace.attempted_erase,
    CapturedTrace.unconsumed_erase, runCaptured_records_eq, runCaptured_final_eq, erase_runCaptured]
  exact runPackets_complete hR hb hi hρ hD o ho ov hov pks hc

/-- **Under the sufficient conditions every stored outcome is a completed and assembled stage**, one per packet. -/
theorem runCaptured_complete_receipts (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    (runCaptured (Handoff.initial R₀ D o ov) pks).receipts.length = pks.length ∧
      ∀ r ∈ (runCaptured (Handoff.initial R₀ D o ov) pks).receipts,
        ∃ (s : StageInputs r.start.state r.start.presentation r.start.rotor r.start.vis) (c : Capture11)
          (res src : Node11Result) (P : TargetPayload) (hok : targetAvailable r.start.state r.start.presentation P = true),
          r.outcome = .completed s c res (.assembled src P hok) := by
  obtain ⟨hst, _, hatt, _⟩ := runCaptured_complete hR hb hi hρ hD o ho ov hov pks hcond
  refine ⟨(CapturedTrace.receipts_length _).trans hatt, fun r hr => ?_⟩
  obtain ⟨h', hh⟩ := (runCaptured (Handoff.initial R₀ D o ov) pks).receipts_of_not_stopped hst r hr
  obtain ⟨s, c, res, src, P, hok, he, _⟩ := (StageOutcome.handoffResult_some_iff _ _ r.outcome h').mp hh
  exact ⟨s, c, res, src, P, hok, he⟩

/-- **Every stage of a completed captured run realises its own index + 2.** -/
theorem runCaptured_complete_stages (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R₀ o) (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) (pks : List InputPacket)
    (hcond : ∀ k (hk : k < pks.length) (h : Handoff), (runCaptured (Handoff.initial R₀ D o ov) pks).reached k = some h →
      StageCompleteAt σ₀ hb (i + 2 * k) h (pks[k]'hk)) :
    ∀ k (hk : k < (runCaptured (Handoff.initial R₀ D o ov) pks).handoffs.length),
      HandoffAtReturn σ₀ hb (i + 2 * k + 2) ((runCaptured (Handoff.initial R₀ D o ov) pks).handoffs[k]) := by
  have hc := runCaptured_stages_premise _ pks hcond
  rw [runCaptured_handoffs_eq]
  exact runPackets_complete_stages hR hb hi hρ hD o ho ov hov pks hc

/-- **n = 0** for the captured runner: zero advances, the original record realising T_i at the terminal of the empty
chain. -/
theorem runCaptured_complete_nil (hR : RealisesArcs R₀ σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hD : PresentsOld R₀ D) (o : {c : Cell // ¬ R₀.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R₀ o)
    (ov : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R₀.erase ov) :
    (runCaptured (Handoff.initial R₀ D o ov) []).stopped = false ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).advances = 0 ∧
      (runCaptured (Handoff.initial R₀ D o ov) []).final = Handoff.initial R₀ D o ov ∧
      RealisesArcs (runCaptured (Handoff.initial R₀ D o ov) []).final.state σ₀ (i + 2 * 0) ∧
      HandoffAtReturn σ₀ hb (i + 2 * 0) (runCaptured (Handoff.initial R₀ D o ov) []).final ∧
      ChainRealises σ₀ i R₀ (runCaptured (Handoff.initial R₀ D o ov) []).records := by
  rw [CapturedTrace.stopped_erase, CapturedTrace.advances_erase, runCaptured_final_eq, runCaptured_records_eq,
    erase_runCaptured]
  exact runPackets_complete_nil hR hb hi hD o ho ov hov

end Main

end TurmiteLean.Parity
