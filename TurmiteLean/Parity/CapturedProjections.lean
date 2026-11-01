import TurmiteLean.Parity.CapturedIteration
import TurmiteLean.Parity.IterationAccounting

/-!
# Observations, accounting and per-stage views of the captured iteration, read from the stored outcomes, and their
correspondence with the reviewed pure-function model

Every value-producing projection of this module reads the outcomes STORED in a `CapturedTrace` (their footprints,
forgotten outcomes and capture fields) and applies the reviewed adapter translation (`underlyingEvents`,
`chainUnderlyingEvents`, `chainUnderlyingSegments`) to the stored logical footprints. None of them evaluates
`stageRun`, `Handoff.stage`, `Handoff.next`, `runPackets`, `chainStageSegment` or a pipeline node: those names occur
only in provenance proofs, in types and in the correspondence theorems (the mechanical audit of the definitions is
in `docs/m6_captured_outcomes_report.md`). One exception is recorded there: `CapturedTrace.stageBound` reads the
stored outcomes, but its per-stage term is the reviewed `StageOutcome.reviewedBound`, whose decoded branch is the
reviewed `StageInputs.bound` formula, and that formula regenerates the stage's domains from the stored decoded
inputs — the bound is not claimed to be free of pipeline evaluation.

* **The account** (`CapturedTrace.accountL`, `CapturedTrace.account`): the stored footprint of a stop; for a step,
  the stored footprint followed by the continuation's account translated by the reviewed `underlyingEvents` through
  the produced hand-off. Lawful at the starting record (`CapturedTrace.account_lawful`, the lawfulness proof
  obtained from the stored provenance by `stored_footprint_lawful`). **Correspondence**:
  `CapturedTrace.account_erase` — it IS the reviewed account of the erased trace.
* **The observation** (`CapturedTrace.executed`, `CapturedTrace.observe`): every stored outcome forgotten, every
  produced record and presentation, and the account (`CapturedTrace.executed_erase`, `CapturedTrace.observe_erase`);
  the forgotten outcomes in order (`ExecutedStages.stageList`, `CapturedTrace.receipts_observed`) and the failed
  stage (`CapturedTrace.failure_observed`).
* **Per-stage views** (`CapturedView`: index, chain of preceding records, hand-off, packet, the STORED outcome, its
  provenance and the lawfulness of its footprint at the chain's terminal record; `CapturedTrace.views`):
  `CapturedTrace.views_toStageView` (they are the reviewed `StageView`s of the erased trace),
  `CapturedTrace.views_receipts`, `CapturedTrace.views_spec`, `CapturedTrace.views_indices`.
* **Logical footprints and translated segments** (`CapturedTrace.footprints`, `CapturedTrace.segments`: each stored
  footprint translated by the reviewed `chainUnderlyingEvents` through the chain of the records produced before it):
  `CapturedTrace.segments_erase` (the reviewed segments of the erased trace), `CapturedTrace.segment_eq_chainStageSegment`,
  `CapturedTrace.segment_eq_chainUnderlying`, `CapturedTrace.account_eq_flatten_segments`.
* **Phase accounts** (`StageOutcome.phases`: the events of each phase the stage actually reached, read from the
  stored captures; `CapturedTrace.phaseSegments`, translated phase by phase): `StageOutcome.phases_flatten`,
  `CapturedView.phases_of_decoded` (a decoded stage's phases are the reviewed seven),
  `CapturedView.segment_phases`, `CapturedTrace.phaseSegments_flatten`, `CapturedTrace.receipts_accounting` (every
  stored outcome, failed ones included, satisfies the reviewed `StageAccounting`).
* **Retention and provenance** of query order, repetitions, input values and questions before failure
  (`CapturedTrace.account_inputs`, `CapturedTrace.account_input_retained`, `CapturedTrace.account_query_retained`,
  `CapturedTrace.account_input_source`, `CapturedTrace.folds_from_empty`, `CapturedTrace.mem_account_of_segment`).
* **Bounds** (`CapturedTrace.footprintTotal`, `CapturedTrace.stageBound`, `CapturedTrace.footprintTotal_erase`,
  `CapturedTrace.stageBound_erase`, `CapturedTrace.account_length_le_stageBound`): the existing limitation is
  kept — a stage that has not decoded its packet contributes its actual footprint length
  (`StageOutcome.reviewedBound_of_undecoded`); no a-priori budget is claimed.
* **The empty list, one packet, two packets, every branch** (`runCaptured_nil_spec`, `runCaptured_single`,
  `runCaptured_two_cases`, `runCaptured_two_account`, `runCaptured_two_handoffs`, `runCaptured_two_state`,
  `runCaptured_two_observe`, `runCaptured_two_first`, `runCaptured_two_receipts_stopped`,
  `runCaptured_two_receipts_continued`), and the unused-tail and graft laws of the account and the observation
  (`CapturedTrace.appendRest_account`, `runCaptured_append_stopped_observe`, `runCaptured_suffix_not_inspected`,
  `CapturedTrace.graft_account`, `runCaptured_account_append`).

Not claimed: executable extraction, machine-level evaluation counts or runtime costs; any change of the reviewed
adapter translation; an a-priori budget bound.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The stored footprint and its provenance -/

/-- **The stored footprint is lawful at its hand-off's record**, by its provenance. -/
theorem stored_footprint_lawful {h : Handoff} {pk : InputPacket}
    {out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)}
    (hout : h.stage pk = out) : ∀ ev ∈ out.footprint, ev.Lawful h.state := by
  subst hout
  exact stageRun_footprint_lawful h.state h.presentation h.rotor h.vis pk

/-- **Every recorded answer of the stored footprint is the hand-off's own oracle answer**, by its provenance. -/
theorem stored_footprint_agrees_self {h : Handoff} {pk : InputPacket}
    {out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)}
    (hout : h.stage pk = out) : ∀ q, Event.query q ∈ out.footprint → q.AgreesWith h.state h.rotor h.vis := by
  subst hout
  exact stageRun_footprint_agrees_self h.state h.presentation h.rotor h.vis pk

/-! ## The composed account, read from the stored outcomes -/

/-- **The composed account of a captured trace, with its lawfulness at the starting record**: nothing for an
exhausted list; the STORED footprint of the failed stage for a stop; for a step, the STORED footprint, then the
continuation's account translated by the reviewed `underlyingEvents` through the produced hand-off's adapters. -/
noncomputable def CapturedTrace.accountL : {h : Handoff} → CapturedTrace h →
    {evs : List Event // ∀ ev ∈ evs, ev.Lawful h.state}
  | _, .nil _ => ⟨[], fun _ hev => by cases hev⟩
  | _, .stop _ _ out hout _ _ => ⟨out.footprint, stored_footprint_lawful hout⟩
  | _, .step h _ out hout h' _ t =>
    ⟨out.footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.accountL.1 t.accountL.2, by
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact stored_footprint_lawful hout ev h1
      · exact underlyingEvents_lawful h.state h.rotor h.vis h'.state _ _ ev h2⟩

/-- **The composed account at the starting record's oracles**, read from the stored outcomes. -/
noncomputable def CapturedTrace.account {h : Handoff} (t : CapturedTrace h) : List Event := t.accountL.1

/-- The account is lawful in the starting record's domains. -/
theorem CapturedTrace.account_lawful {h : Handoff} (t : CapturedTrace h) : ∀ ev ∈ t.account, ev.Lawful h.state :=
  t.accountL.2

section AccountUnfold
variable (h : Handoff) (pk : InputPacket)
  (out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis))
  (hout : h.stage pk = out)

/-- **Zero stages, no event.** -/
theorem CapturedTrace.account_nil : (CapturedTrace.nil h).account = [] := rfl

/-- **A stop: the stored footprint of the failed stage** — every question asked before the failure. -/
theorem CapturedTrace.account_stop (hn : out.handoffResult h.rotor h.vis = none) (rest : List InputPacket) :
    (CapturedTrace.stop h pk out hout hn rest).account = out.footprint := rfl

/-- A step: the stored footprint, then the continuation's account translated through the produced hand-off. -/
theorem CapturedTrace.account_step (h' : Handoff) (hs : out.handoffResult h.rotor h.vis = some h')
    (t : CapturedTrace h') :
    (CapturedTrace.step h pk out hout h' hs t).account =
      out.footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.account t.account_lawful := rfl

end AccountUnfold

/-- **Correspondence of the account**: the account read from the stored outcomes IS the reviewed account of the
erased trace. -/
theorem CapturedTrace.account_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.account = t.erase.account
  | _, .nil _ => rfl
  | _, .stop _ _ _ hout _ _ => by
    subst hout
    rfl
  | _, .step h pk _ hout h' _ t => by
    have ih := t.account_erase
    subst hout
    exact congrArg ((h.stage pk).footprint ++ ·) (underlyingEvents_congr h.state h.rotor h.vis h'.state _ _ ih _ _)

/-! ## The observation, read from the stored outcomes -/

/-- **The executed stages of a captured trace**: every STORED outcome forgotten, every produced record and
presentation kept. -/
def CapturedTrace.executed : {h : Handoff} → CapturedTrace h → ExecutedStages h.state h.presentation
  | _, .nil _ => .exhausted
  | _, .stop _ _ out _ _ _ => .stopped out.forget
  | _, .step _ _ out _ h' _ t => .advanced out.forget h'.state h'.presentation t.executed

/-- **The observation of a captured trace**: its executed stages and its account. -/
noncomputable def CapturedTrace.observe {h : Handoff} (t : CapturedTrace h) : PacketObservation h.state h.presentation :=
  ⟨t.executed, t.account⟩

theorem CapturedTrace.observe_account {h : Handoff} (t : CapturedTrace h) : t.observe.account = t.account := rfl

theorem CapturedTrace.observe_stages {h : Handoff} (t : CapturedTrace h) : t.observe.stages = t.executed := rfl

/-- **Correspondence of the executed stages.** -/
theorem CapturedTrace.executed_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.executed = t.erase.executed
  | _, .nil _ => rfl
  | _, .stop _ _ _ hout _ _ => by
    subst hout
    rfl
  | _, .step h pk _ hout h' _ t => by
    have ih := t.executed_erase
    subst hout
    show ExecutedStages.advanced (h.stage pk).forget h'.state h'.presentation t.executed =
      ExecutedStages.advanced (h.stage pk).forget h'.state h'.presentation t.erase.executed
    rw [ih]

/-- **Correspondence of the observation**: the observation read from the stored outcomes IS the reviewed
observation of the erased trace. -/
theorem CapturedTrace.observe_erase {h : Handoff} (t : CapturedTrace h) : t.observe = t.erase.observe := by
  show PacketObservation.mk t.executed t.account = PacketObservation.mk t.erase.executed t.erase.account
  rw [t.executed_erase, t.account_erase]

/-- The oracle-free outcome of every stage recorded in an observation, with the record and presentation it ran at,
in order. -/
def ExecutedStages.stageList : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D →
    List ((p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit)
  | _, _, .exhausted => []
  | R, D, .stopped s => [⟨(R, D), s⟩]
  | R, D, .advanced s _ _ next => ⟨(R, D), s⟩ :: next.stageList

/-- **The receipts' oracle-free data are the observation's stages**, in order. -/
theorem CapturedTrace.receipts_observed : ∀ {h : Handoff} (t : CapturedTrace h),
    t.receipts.map StageReceipt.observed = t.executed.stageList
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => congrArg (_ :: ·) t.receipts_observed

/-- **The stored outcomes' oracle-free data are the reviewed stage outcomes, forgotten, at the erased trace's executed
stages.** -/
theorem CapturedTrace.receipts_observed_erase {h : Handoff} (t : CapturedTrace h) :
    t.receipts.map StageReceipt.observed =
      t.erase.stages.map (fun s => (⟨s.1.observed, (s.1.stage s.2).forget⟩ :
        (p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit)) := by
  rw [t.receipts_eq_stages, List.map_map]
  rfl

/-- **The failed stage's oracle-free data are the observation's failure.** -/
theorem CapturedTrace.failure_observed : ∀ {h : Handoff} (t : CapturedTrace h),
    t.failure.map StageReceipt.observed = t.executed.failure
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.failure_observed

/-- The first stage's oracle-free data. -/
theorem CapturedTrace.firstReceipt_observed : ∀ {h : Handoff} (t : CapturedTrace h),
    t.firstReceipt.map StageReceipt.observed =
      t.executed.firstStage.map (fun s => (⟨(h.state, h.presentation), s⟩ :
        (p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit))
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ _ => rfl

theorem CapturedTrace.executed_advances {h : Handoff} (t : CapturedTrace h) : t.executed.advances = t.advances := by
  rw [t.executed_erase, t.advances_erase]
  exact t.erase.executed_advances

theorem CapturedTrace.executed_attempted {h : Handoff} (t : CapturedTrace h) : t.executed.attempted = t.attempted := by
  rw [t.executed_erase, t.attempted_erase]
  exact t.erase.executed_attempted

theorem CapturedTrace.executed_produced {h : Handoff} (t : CapturedTrace h) : t.executed.produced = t.produced := by
  rw [t.executed_erase, t.produced_erase]
  exact t.erase.executed_produced

theorem CapturedTrace.executed_stopped {h : Handoff} (t : CapturedTrace h) : t.executed.endsInStop = t.stopped := by
  rw [t.executed_erase, t.stopped_erase]
  exact t.erase.executed_stopped

/-! ## Logical footprints -/

/-- **The logical footprints**, one per attempted stage, in order: the stored footprints. -/
def CapturedTrace.footprints {h : Handoff} (t : CapturedTrace h) : List (List Event) :=
  t.receipts.map (fun r => r.outcome.footprint)

/-- The logical footprints are the reviewed stages' footprints at the erased trace's executed stages. -/
theorem CapturedTrace.footprints_erase {h : Handoff} (t : CapturedTrace h) :
    t.footprints = t.erase.stages.map (fun s => (s.1.stage s.2).footprint) := by
  unfold CapturedTrace.footprints
  rw [t.receipts_eq_stages, List.map_map]
  rfl

theorem CapturedTrace.footprints_length {h : Handoff} (t : CapturedTrace h) : t.footprints.length = t.attempted := by
  unfold CapturedTrace.footprints
  rw [List.length_map, t.receipts_length]

/-! ## Per-stage views carrying the stored outcomes -/

/-- **A view of an attempted stage relative to a root record `R₀`**: its index, the chain of records produced before
it, the hand-off it ran at, its packet, the STORED outcome with its provenance, and the lawfulness of the stored
footprint at the chain's terminal record. -/
structure CapturedView (R₀ : StoredArcState) where
  index : Nat
  chain : List StoredArcState
  start : Handoff
  packet : InputPacket
  outcome : StageOutcome start.state start.presentation (StageInputs start.state start.presentation start.rotor start.vis)
  provenance : start.stage packet = outcome
  lawful : ∀ ev ∈ outcome.footprint, ev.Lawful (chainRecord R₀ chain)

/-- Seen one level further from the root: one more preceding record. -/
def CapturedView.shift (R₀ R' : StoredArcState) (v : CapturedView R') : CapturedView R₀ :=
  ⟨v.index + 1, R' :: v.chain, v.start, v.packet, v.outcome, v.provenance, v.lawful⟩

/-- The reviewed `StageView` of a captured view: the stored outcome and the proofs dropped. -/
def CapturedView.toStageView {R₀ : StoredArcState} (v : CapturedView R₀) : StageView :=
  ⟨v.index, v.chain, v.start, v.packet⟩

/-- The receipt of a captured view. -/
def CapturedView.receipt {R₀ : StoredArcState} (v : CapturedView R₀) : StageReceipt :=
  ⟨v.start, v.packet, v.outcome, v.provenance⟩

/-- **The views of a captured trace**, one per attempted stage, relative to the trace's starting record. -/
def CapturedTrace.views : {h : Handoff} → CapturedTrace h → List (CapturedView h.state)
  | _, .nil _ => []
  | _, .stop h pk out hout _ _ => [⟨0, [], h, pk, out, hout, stored_footprint_lawful hout⟩]
  | _, .step h pk out hout h' _ t =>
    ⟨0, [], h, pk, out, hout, stored_footprint_lawful hout⟩ :: t.views.map (CapturedView.shift h.state h'.state)

section ViewFacts

/-- **The captured views are the reviewed views of the erased trace.** -/
theorem CapturedTrace.views_toStageView : ∀ {h : Handoff} (t : CapturedTrace h),
    t.views.map CapturedView.toStageView = t.erase.views
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step h pk _ _ h' _ t => by
    have ih := t.views_toStageView
    show (⟨0, [], h, pk⟩ : StageView) :: (t.views.map (CapturedView.shift h.state h'.state)).map CapturedView.toStageView =
      ⟨0, [], h, pk⟩ :: t.erase.views.map (StageView.shift h'.state)
    rw [← ih, List.map_map, List.map_map]
    rfl

/-- The views carry the receipts, in order. -/
theorem CapturedTrace.views_receipts : ∀ {h : Handoff} (t : CapturedTrace h),
    t.views.map CapturedView.receipt = t.receipts
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ h' _ t => by
    have ih := t.views_receipts
    show _ :: (t.views.map (CapturedView.shift _ h'.state)).map CapturedView.receipt = _ :: t.receipts
    rw [List.map_map, ← ih]
    rfl

theorem CapturedTrace.views_length {h : Handoff} (t : CapturedTrace h) : t.views.length = t.attempted := by
  rw [← t.receipts_length, ← t.views_receipts, List.length_map]

/-- The view indices are 0, 1, …, in order. -/
theorem CapturedTrace.views_indices : ∀ {h : Handoff} (t : CapturedTrace h),
    t.views.map CapturedView.index = List.range t.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ h' _ t => by
    have ih := t.views_indices
    show 0 :: (t.views.map (CapturedView.shift _ h'.state)).map CapturedView.index = List.range (t.attempted + 1)
    rw [List.range_succ_eq_map, ← ih, List.map_map, List.map_map]
    rfl

/-- **Every captured view is an attempted stage at its place**: the hand-off reached after `index` advances, its
chain the first `index` produced records, that hand-off the terminal hand-off of its chain, `index` below the
number of attempted stages. -/
theorem CapturedTrace.views_spec {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state) (hv : v ∈ t.views) :
    t.reached v.index = some v.start ∧ v.chain = t.records.take v.index ∧
      v.start = chainHandoff h.state h.rotor h.vis v.chain v.start.presentation ∧ v.index < t.attempted := by
  have hv' : v.toStageView ∈ t.erase.views := by
    rw [← t.views_toStageView]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  rw [t.reached_erase, t.records_erase, t.attempted_erase]
  exact t.erase.views_spec v.toStageView hv'

end ViewFacts

/-! ## Translated segments of the stored footprints -/

/-- **The segments of a captured trace**, one per attempted stage, in order: the STORED footprint of the k-th stage
translated by the reviewed `chainUnderlyingEvents` through the k-link chain of the records produced before it. -/
noncomputable def CapturedTrace.segments {h : Handoff} (t : CapturedTrace h) : List (List Event) :=
  t.views.map (fun v => chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful)

/-- The chain translation does not depend on how its (equal) chain is written. -/
theorem chainUnderlyingEvents_chain_congr (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) {Rs Rs' : List StoredArcState} (e : Rs = Rs') (evs : List Event)
    (h : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs)) (h' : ∀ ev ∈ evs, ev.Lawful (chainRecord R₀ Rs')) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs evs h = chainUnderlyingEvents R₀ o₀ ov₀ Rs' evs h' := by
  subst e
  rfl

/-- **A stored outcome at a chain's terminal hand-off**: its translated footprint IS the reviewed
`chainStageSegment` of that chain, presentation and packet. A correspondence statement; the left side reads the
stored footprint, the right side evaluates the reviewed stage. -/
theorem stored_segment_eq_chainStageSegment (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (H : Handoff)
    (pk : InputPacket) (out : StageOutcome H.state H.presentation (StageInputs H.state H.presentation H.rotor H.vis))
    (hout : H.stage pk = out) (e : H = chainHandoff R₀ o₀ ov₀ Rs D)
    (hl : ∀ ev ∈ out.footprint, ev.Lawful (chainRecord R₀ Rs)) :
    chainUnderlyingEvents R₀ o₀ ov₀ Rs out.footprint hl = chainStageSegment R₀ o₀ ov₀ Rs D pk := by
  subst hout
  subst e
  rfl

/-- **Each captured segment is the reviewed segment of its stage.** -/
theorem CapturedTrace.segment_eq_chainStageSegment {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state)
    (hv : v ∈ t.views) :
    chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful =
      chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.packet :=
  stored_segment_eq_chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.start v.packet v.outcome
    v.provenance (t.views_spec v hv).2.2.1 v.lawful

/-- **The k-th captured segment is the k-th stored footprint translated through the first k produced records.** -/
theorem CapturedTrace.segment_eq_chainUnderlying {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state)
    (hv : v ∈ t.views) :
    v.chain = t.records.take v.index ∧
      ∃ hl : ∀ ev ∈ v.outcome.footprint, ev.Lawful (chainRecord h.state (t.records.take v.index)),
        chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful =
          chainUnderlyingEvents h.state h.rotor h.vis (t.records.take v.index) v.outcome.footprint hl := by
  have hc := (t.views_spec v hv).2.1
  exact ⟨hc, fun ev hev => hc ▸ v.lawful ev hev, chainUnderlyingEvents_chain_congr h.state h.rotor h.vis hc _ _ _⟩

/-- **Correspondence of the segments**: the captured segments ARE the reviewed segments of the erased trace. -/
theorem CapturedTrace.segments_erase {h : Handoff} (t : CapturedTrace h) : t.segments = t.erase.segments := by
  unfold CapturedTrace.segments PacketTrace.segments
  rw [← t.views_toStageView, List.map_map]
  exact List.map_congr_left (fun v hv => t.segment_eq_chainStageSegment v hv)

theorem CapturedTrace.segments_length {h : Handoff} (t : CapturedTrace h) : t.segments.length = t.attempted := by
  unfold CapturedTrace.segments
  rw [List.length_map, t.views_length]

/-- **The account is the chronological concatenation of the captured segments.** -/
theorem CapturedTrace.account_eq_flatten_segments {h : Handoff} (t : CapturedTrace h) :
    t.account = t.segments.flatten := by
  rw [t.account_erase, t.segments_erase]
  exact t.erase.account_eq_flatten_segments

/-- A segment's events are events of the account. -/
theorem CapturedTrace.mem_account_of_segment {h : Handoff} (t : CapturedTrace h) (seg : List Event)
    (hseg : seg ∈ t.segments) : ∀ ev ∈ seg, ev ∈ t.account := by
  intro ev hev
  rw [t.account_eq_flatten_segments]
  exact List.mem_flatten.mpr ⟨seg, hseg, hev⟩

/-! ## Phase accounts, read from the stored captures -/

/-- **The phase account of an outcome, read from its stored captures**: the events of each reviewed phase the stage
actually reached, in order — companion geometry, node-(7) preparation, node-(7) fold, fossil geometry,
visitedness, node-(11) preparation, node-(11) fold — cut at the phase that ended it. -/
def StageOutcome.phases {R : StoredArcState} {D : List Cell} {α : Type} : StageOutcome R D α → List (List Event)
  | .mismatch5 _ _ => []
  | .stopped7 c => [c.events]
  | .mismatch7 c _ _ => [c.events]
  | .mismatchW7 c _ _ => [c.c6.events, c.prepEvents7]
  | .stopped8 c => [c.c7.c6.events, c.c7.prepEvents7, c.run7.events]
  | .mismatch9 c _ _ => [c.c7.c6.events, c.c7.prepEvents7, c.run7.events]
  | .stopped11 c => [c.c8.c7.c6.events, c.c8.c7.prepEvents7, c.c8.run7.events, c.run9.transcript.map Event.query,
      c.out10.transcript.map Event.query]
  | .mismatch11 c _ _ => [c.c8.c7.c6.events, c.c8.c7.prepEvents7, c.c8.run7.events,
      c.run9.transcript.map Event.query, c.out10.transcript.map Event.query]
  | .mismatchW11 c _ _ => [c.c10.c8.c7.c6.events, c.c10.c8.c7.prepEvents7, c.c10.c8.run7.events,
      c.c10.run9.transcript.map Event.query, c.c10.out10.transcript.map Event.query, c.prepEvents11]
  | .completed _ c res _ => [c.c10.c8.c7.c6.events, c.c10.c8.c7.prepEvents7, c.c10.c8.run7.events,
      c.c10.run9.transcript.map Event.query, c.c10.out10.transcript.map Event.query, c.prepEvents11, res.events]

section PhaseFacts
variable {R : StoredArcState} {D : List Cell} {α : Type}

/-- **The phases concatenate to the footprint.** -/
theorem StageOutcome.phases_flatten (out : StageOutcome R D α) : out.phases.flatten = out.footprint := by
  cases out <;> simp [StageOutcome.phases, StageOutcome.footprint, Capture7.events, Capture8.events, Capture10.events,
    Capture11.events]

theorem StageOutcome.phases_forget (out : StageOutcome R D α) : out.forget.phases = out.phases := by
  cases out <;> rfl

/-- At most the seven reviewed phases are reached. -/
theorem StageOutcome.phases_length_le (out : StageOutcome R D α) : out.phases.length ≤ 7 := by
  cases out <;> simp [StageOutcome.phases]

theorem StageOutcome.mem_footprint_of_phase (out : StageOutcome R D α) {seg : List Event} (hseg : seg ∈ out.phases)
    {ev : Event} (hev : ev ∈ seg) : ev ∈ out.footprint := by
  rw [← out.phases_flatten]
  exact List.mem_flatten.mpr ⟨seg, hseg, hev⟩

end PhaseFacts

/-- **The phase account of a stored outcome that decoded its packet is the reviewed seven phases** of its decoded
inputs (the stored captures are the reviewed phase results, by the provenance and `stageRun_completed_inv`). -/
theorem stored_phases_of_decoded {h : Handoff} {pk : InputPacket}
    {out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)}
    (hout : h.stage pk = out) (s : StageInputs h.state h.presentation h.rotor h.vis) (hs : out.decoded = some s) :
    out.phases = [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents, s.prep11Events,
      s.fold11Events] := by
  obtain ⟨c, res, asm, rfl⟩ := StageOutcome.decoded_eq_some h.state h.presentation out s hs
  obtain ⟨_, rfl, rfl, _, _, _, _⟩ := stageRun_completed_inv h.state h.presentation h.rotor h.vis pk s c res asm hout
  rfl

/-- The phase account of a captured view whose stored outcome decoded its packet: the reviewed seven phases. -/
theorem CapturedView.phases_of_decoded {R₀ : StoredArcState} (v : CapturedView R₀)
    (s : StageInputs v.start.state v.start.presentation v.start.rotor v.start.vis) (hs : v.outcome.decoded = some s) :
    v.outcome.phases = [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents,
      s.prep11Events, s.fold11Events] :=
  stored_phases_of_decoded v.provenance s hs

/-- **The translated phase accounts of a captured trace**: for each attempted stage, its stored phases translated one
by one through the chain of the records produced before it (stage and phase boundaries kept). -/
noncomputable def CapturedTrace.phaseSegments {h : Handoff} (t : CapturedTrace h) : List (List (List Event)) :=
  t.views.map (fun v => chainUnderlyingSegments h.state h.rotor h.vis v.chain v.outcome.phases
    (fun _ hseg ev hev => v.lawful ev (v.outcome.mem_footprint_of_phase hseg hev)))

/-- **Phase segments concatenate to the segments.** -/
theorem CapturedTrace.phaseSegments_flatten {h : Handoff} (t : CapturedTrace h) :
    t.phaseSegments.map List.flatten = t.segments := by
  unfold CapturedTrace.phaseSegments CapturedTrace.segments
  rw [List.map_map]
  exact List.map_congr_left (fun v _ =>
    (chainUnderlyingEvents_flatten h.state h.rotor h.vis v.chain v.outcome.phases
      (fun ev hev => v.lawful ev (v.outcome.phases_flatten ▸ hev)) _).symm.trans
      (chainUnderlyingEvents_congr h.state h.rotor h.vis v.chain _ _ v.outcome.phases_flatten _ _))

/-- **Phase boundaries inside a decoded stored stage's segment**: the translated stored footprint is the
concatenation, in order, of the translations of the reviewed seven phases. -/
theorem CapturedView.segment_phases {R₀ : StoredArcState} (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (v : CapturedView R₀)
    (s : StageInputs v.start.state v.start.presentation v.start.rotor v.start.vis) (hs : v.outcome.decoded = some s) :
    ∃ hseg : ∀ seg ∈ [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents, s.prep11Events,
        s.fold11Events], ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ v.chain),
      chainUnderlyingEvents R₀ o₀ ov₀ v.chain v.outcome.footprint v.lawful =
        (chainUnderlyingSegments R₀ o₀ ov₀ v.chain [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents,
          s.visitedEvents, s.prep11Events, s.fold11Events] hseg).flatten := by
  have hph := v.phases_of_decoded s hs
  have hseg : ∀ seg ∈ [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents,
      s.prep11Events, s.fold11Events], ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ v.chain) :=
    fun seg hseg ev hev => v.lawful ev (v.outcome.mem_footprint_of_phase (hph ▸ hseg) hev)
  refine ⟨hseg, ?_⟩
  have hfl : v.outcome.footprint = [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents,
      s.prep11Events, s.fold11Events].flatten := by
    rw [← hph, v.outcome.phases_flatten]
  rw [chainUnderlyingEvents_congr R₀ o₀ ov₀ v.chain _ _ hfl v.lawful
    (fun ev hev => by
      obtain ⟨seg, hs', hev'⟩ := List.mem_flatten.mp hev
      exact hseg seg hs' ev hev')]
  exact chainUnderlyingEvents_flatten R₀ o₀ ov₀ v.chain _ _ hseg

/-- **Every stored outcome, failed ones included, satisfies the reviewed `StageAccounting`** at its hand-off and
packet: the phases reached, in order, cut at the phase that ended it. -/
theorem CapturedTrace.receipts_accounting {h : Handoff} (t : CapturedTrace h) : ∀ r ∈ t.receipts,
    StageAccounting r.start.state r.start.presentation r.start.rotor r.start.vis r.packet r.outcome := by
  intro r _
  rw [← r.provenance]
  exact stageRun_accounting r.start.state r.start.presentation r.start.rotor r.start.vis r.packet

/-! ## Retention: order, repetitions, inputs, questions before failure -/

/-- **Input values and positions are preserved**: the parity-input sequence of the account is the concatenation, in
order, of the stored footprints' own input sequences. -/
theorem CapturedTrace.account_inputs {h : Handoff} (t : CapturedTrace h) :
    eventInputs t.account = (t.receipts.map (fun r => eventInputs r.outcome.footprint)).flatten := by
  rw [t.account_erase, t.erase.account_inputs, t.receipts_eq_stages, List.map_map]
  rfl

/-- Every parity input of every stored footprint is retained in the account, unchanged. -/
theorem CapturedTrace.account_input_retained {h : Handoff} (t : CapturedTrace h) (r : StageReceipt)
    (hr : r ∈ t.receipts) (req : ParityRequest) (v : Parity) (hin : Event.input req v ∈ r.outcome.footprint) :
    Event.input req v ∈ t.account := by
  have hs : r.stage ∈ t.erase.stages := by
    rw [← t.stages_erase, ← t.receipts_stages]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [← r.provenance] at hin
  rw [t.account_erase]
  exact t.erase.account_input_retained r.stage hs req v hin

/-- **Every input of the account is one stored stage's own**: a bookkeeping zero of its node-(7) or node-(11)
preparation, or a coordinate of its own decoded node-(7) or node-(11) vector in its own completed fold. -/
theorem CapturedTrace.account_input_source {h : Handoff} (t : CapturedTrace h) (req : ParityRequest) (v : Parity)
    (hin : Event.input req v ∈ t.account) :
    ∃ r ∈ t.receipts, PacketInputSource r.start.state r.start.presentation r.start.rotor r.start.vis r.packet req v := by
  rw [t.account_erase] at hin
  obtain ⟨s, hs, hsrc⟩ := t.erase.account_input_source req v hin
  rw [← t.stages_erase, ← t.receipts_stages] at hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact ⟨r, hr, hsrc⟩

/-- **Each decoded stored stage's preparations and completed folds start from the reviewed empty cache**; no cache
or vector crosses a stage. -/
theorem CapturedTrace.folds_from_empty {h : Handoff} (t : CapturedTrace h) : ∀ r ∈ t.receipts,
    ∀ inp : StageInputs r.start.state r.start.presentation r.start.rotor r.start.vis, r.outcome.decoded = some inp →
      ThreadedDX CurveCache.empty (foldDXFromEmpty r.start.state r.start.rotor r.start.vis dummyAnswer inp.items7).1
          (foldDXFromEmpty r.start.state r.start.rotor r.start.vis dummyAnswer inp.items7).2.1 ∧
        ThreadedDX CurveCache.empty (compressedFold r.start.state r.start.rotor r.start.vis inp.items7 inp.w).1
          (compressedFold r.start.state r.start.rotor r.start.vis inp.items7 inp.w).2.1 ∧
        ThreadedDX CurveCache.empty (foldDXFromEmpty r.start.state r.start.rotor r.start.vis dummyAnswer inp.items11).1
          (foldDXFromEmpty r.start.state r.start.rotor r.start.vis dummyAnswer inp.items11).2.1 ∧
        ThreadedDX CurveCache.empty (compressedFold r.start.state r.start.rotor r.start.vis inp.items11 inp.w11).1
          (compressedFold r.start.state r.start.rotor r.start.vis inp.items11 inp.w11).2.1 := by
  intro r _ inp hinp
  exact stageRun_folds_from_empty r.start.state r.start.presentation r.start.rotor r.start.vis r.packet inp
    ((congrArg StageOutcome.decoded r.provenance).trans hinp)

/-- **Every logical question of every stored stage is retained in translated form**: each question its chain
translation sends to the original oracles is a question of the composed account. -/
theorem CapturedTrace.account_query_retained {h : Handoff} (t : CapturedTrace h) (v : CapturedView h.state)
    (hv : v ∈ t.views) (q : Query) (hq : Event.query q ∈ v.outcome.footprint) :
    ∀ q' ∈ chainUnderlying h.state h.rotor h.vis v.chain [q]
        (fun q'' hq'' => by
          rw [List.mem_singleton.mp hq'']
          exact v.lawful (Event.query q) hq),
      Event.query q' ∈ t.account := by
  intro q' hq'
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hq
  have hl : ∀ ev ∈ l₁ ++ ([Event.query q] ++ l₂), ev.Lawful (chainRecord h.state v.chain) := by
    intro ev hev
    apply v.lawful ev
    rw [hsplit]
    exact hev
  have h1 : ∀ ev ∈ l₁, ev.Lawful (chainRecord h.state v.chain) :=
    fun ev hev => hl ev (List.mem_append_left _ hev)
  have h23 : ∀ ev ∈ [Event.query q] ++ l₂, ev.Lawful (chainRecord h.state v.chain) :=
    fun ev hev => hl ev (List.mem_append_right _ hev)
  have h2 : ∀ ev ∈ [Event.query q], ev.Lawful (chainRecord h.state v.chain) :=
    fun ev hev => h23 ev (List.mem_append_left _ hev)
  have h3 : ∀ ev ∈ l₂, ev.Lawful (chainRecord h.state v.chain) :=
    fun ev hev => h23 ev (List.mem_append_right _ hev)
  have hseg : chainUnderlyingEvents h.state h.rotor h.vis v.chain v.outcome.footprint v.lawful =
      chainUnderlyingEvents h.state h.rotor h.vis v.chain l₁ h1 ++
        (chainUnderlyingEvents h.state h.rotor h.vis v.chain [Event.query q] h2 ++
          chainUnderlyingEvents h.state h.rotor h.vis v.chain l₂ h3) := by
    rw [chainUnderlyingEvents_congr h.state h.rotor h.vis v.chain _ (l₁ ++ ([Event.query q] ++ l₂)) hsplit _ hl,
      chainUnderlyingEvents_append h.state h.rotor h.vis v.chain l₁ _ hl h1 h23,
      chainUnderlyingEvents_append h.state h.rotor h.vis v.chain [Event.query q] l₂ h23 h2 h3]
  have hsingle : chainUnderlyingEvents h.state h.rotor h.vis v.chain [Event.query q] h2 =
      (chainUnderlying h.state h.rotor h.vis v.chain [q]
        (fun q'' hq'' => by
          rw [List.mem_singleton.mp hq'']
          exact v.lawful (Event.query q) hq)).map Event.query :=
    chainUnderlyingEvents_queries h.state h.rotor h.vis v.chain [q] h2 _
  apply t.mem_account_of_segment _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  rw [hseg, hsingle]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨q', hq', rfl⟩))

/-! ## Bounds -/

/-- The total length of the stored footprints of the attempted stages. -/
def CapturedTrace.footprintTotal : {h : Handoff} → CapturedTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ out _ _ _ => out.footprint.length
  | _, .step _ _ out _ _ _ t => out.footprint.length + t.footprintTotal

/-- The sum over the attempted stages of the reviewed per-stage bound of each STORED outcome (`reviewedBound`: the
reviewed `StageInputs.bound` of a stage that decoded its packet, the stored footprint length otherwise). -/
noncomputable def CapturedTrace.stageBound : {h : Handoff} → CapturedTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ out _ _ _ => out.reviewedBound
  | _, .step _ _ out _ _ _ t => out.reviewedBound + t.stageBound

theorem CapturedTrace.footprintTotal_erase : ∀ {h : Handoff} (t : CapturedTrace h),
    t.footprintTotal = t.erase.footprintTotal
  | _, .nil _ => rfl
  | _, .stop _ _ _ hout _ _ => by
    subst hout
    rfl
  | _, .step h pk _ hout _ _ t => by
    have ih := t.footprintTotal_erase
    subst hout
    exact congrArg ((h.stage pk).footprint.length + ·) ih

theorem CapturedTrace.stageBound_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.stageBound = t.erase.stageBound
  | _, .nil _ => rfl
  | _, .stop _ _ _ hout _ _ => by
    subst hout
    rfl
  | _, .step h pk _ hout _ _ t => by
    have ih := t.stageBound_erase
    subst hout
    exact congrArg ((h.stage pk).reviewedBound + ·) ih

theorem CapturedTrace.footprintTotal_eq_sum : ∀ {h : Handoff} (t : CapturedTrace h),
    t.footprintTotal = (t.receipts.map (fun r => r.outcome.footprint.length)).sum
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => (Nat.add_zero _).symm
  | _, .step _ _ out _ _ _ t => congrArg (out.footprint.length + ·) t.footprintTotal_eq_sum

theorem CapturedTrace.stageBound_eq_sum : ∀ {h : Handoff} (t : CapturedTrace h),
    t.stageBound = (t.receipts.map (fun r => r.outcome.reviewedBound)).sum
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => (Nat.add_zero _).symm
  | _, .step _ _ out _ _ _ t => congrArg (out.reviewedBound + ·) t.stageBound_eq_sum

/-- **The precise limitation of the per-stage bound, kept**: a stage that has not decoded its packet contributes
its actual (stored) footprint length — not an a-priori budget. -/
theorem StageOutcome.reviewedBound_of_undecoded {R : StoredArcState} {D : List Cell}
    {o : {c : Cell // ¬ R.Material c} → Rotor} {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}
    (out : StageOutcome R D (StageInputs R D o ov)) (hs : out.decoded = none) :
    out.reviewedBound = out.footprint.length := by
  unfold StageOutcome.reviewedBound
  rw [hs]

/-- **The translation bound**: the account is no longer than the stored footprints together. -/
theorem CapturedTrace.account_length_le_footprintTotal {h : Handoff} (t : CapturedTrace h) :
    t.account.length ≤ t.footprintTotal := by
  rw [t.account_erase, t.footprintTotal_erase]
  exact t.erase.account_length_le_footprintTotal

/-- The stored footprints are within the sum of their reviewed per-stage bounds. -/
theorem CapturedTrace.footprintTotal_le_stageBound {h : Handoff} (t : CapturedTrace h) :
    t.footprintTotal ≤ t.stageBound := by
  rw [t.footprintTotal_erase, t.stageBound_erase]
  exact t.erase.footprintTotal_le_stageBound

/-- **The total bound**: the account is no longer than the sum, over the attempted stages only, of the reviewed
per-stage bounds of the stored outcomes. -/
theorem CapturedTrace.account_length_le_stageBound {h : Handoff} (t : CapturedTrace h) :
    t.account.length ≤ t.stageBound :=
  Nat.le_trans t.account_length_le_footprintTotal t.footprintTotal_le_stageBound

/-! ## The empty list -/

/-- **The empty packet list**: the starting hand-off, zero attempts, zero advances, nothing unconsumed, no produced
hand-off, no stored outcome, no failure, no event, the empty observation. -/
theorem runCaptured_nil_spec (h : Handoff) :
    (runCaptured h []).final = h ∧ (runCaptured h []).attempted = 0 ∧ (runCaptured h []).advances = 0 ∧
      (runCaptured h []).unconsumed = [] ∧ (runCaptured h []).handoffs = [] ∧ (runCaptured h []).stopped = false ∧
      (runCaptured h []).receipts = [] ∧ (runCaptured h []).failure = none ∧ (runCaptured h []).account = [] ∧
      (runCaptured h []).observe = ⟨.exhausted, []⟩ := by
  rw [runCaptured_nil]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The empty packet list at the original data returns the original record and presentation. -/
theorem runCaptured_nil_initial (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    (runCaptured (Handoff.initial R D o ov) []).final.state = R ∧
      (runCaptured (Handoff.initial R D o ov) []).final.presentation = D ∧
      (runCaptured (Handoff.initial R D o ov) []).advances = 0 ∧
      (runCaptured (Handoff.initial R D o ov) []).receipts = [] ∧
      (runCaptured (Handoff.initial R D o ov) []).account = [] ∧
      (runCaptured (Handoff.initial R D o ov) []).observe = ⟨.exhausted, []⟩ := by
  rw [runCaptured_nil]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## One packet -/

/-- **One packet**: one attempt, nothing unconsumed; the stored outcome is the reviewed stage at the hand-off; the run
hands on exactly what the stage hands on; the account is the stored footprint; the observation is the reviewed
one-packet observation. -/
theorem runCaptured_single (h : Handoff) (pk : InputPacket) :
    (runCaptured h [pk]).receipts = [⟨h, pk, h.stage pk, rfl⟩] ∧ (runCaptured h [pk]).attempted = 1 ∧
      (runCaptured h [pk]).unconsumed = [] ∧ (runCaptured h [pk]).handoffs = (h.next pk).toList ∧
      (runCaptured h [pk]).final = (h.next pk).getD h ∧
      (runCaptured h [pk]).advances = (h.next pk).toList.length ∧
      (runCaptured h [pk]).stopped = (h.next pk).isNone ∧ (runCaptured h [pk]).account = (h.stage pk).footprint ∧
      (runCaptured h [pk]).observe = (runPackets h [pk]).observe := by
  have hobs : (runCaptured h [pk]).observe = (runPackets h [pk]).observe := by
    rw [CapturedTrace.observe_erase, erase_runCaptured]
  cases hn : h.next pk with
  | none =>
    rw [runCaptured_cons_none h pk [] hn]
    rw [runCaptured_cons_none h pk [] hn] at hobs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hobs⟩
  | some h' =>
    rw [runCaptured_cons_some h pk [] h' hn, runCaptured_nil]
    rw [runCaptured_cons_some h pk [] h' hn, runCaptured_nil] at hobs
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.append_nil _, hobs⟩

/-! ## Two packets -/

section Two
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket)

/-- **The shape of a two-packet captured run**, branch by branch, with the stored outcomes named: the first stage
(stored outcome `stageRun R D o ov pk1`) hands nothing on; or it hands on H and the second stage (stored outcome
`stageRun H.state H.presentation H.rotor H.vis pk2`) hands nothing on; or both hand on. -/
theorem runCaptured_two_cases :
    ((stageRun R D o ov pk1).handoffResult o ov = none ∧
        ∃ hn, runCaptured (Handoff.initial R D o ov) [pk1, pk2] =
          .stop (Handoff.initial R D o ov) pk1 (stageRun R D o ov pk1) rfl hn [pk2]) ∨
      (∃ H, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
        (stageRun H.state H.presentation H.rotor H.vis pk2).handoffResult H.rotor H.vis = none ∧
        ∃ hs hn, runCaptured (Handoff.initial R D o ov) [pk1, pk2] =
          .step (Handoff.initial R D o ov) pk1 (stageRun R D o ov pk1) rfl H hs
            (.stop H pk2 (stageRun H.state H.presentation H.rotor H.vis pk2) rfl hn [])) ∨
      (∃ H H₂, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
        (stageRun H.state H.presentation H.rotor H.vis pk2).handoffResult H.rotor H.vis = some H₂ ∧
        ∃ hs hs₂, runCaptured (Handoff.initial R D o ov) [pk1, pk2] =
          .step (Handoff.initial R D o ov) pk1 (stageRun R D o ov pk1) rfl H hs
            (.step H pk2 (stageRun H.state H.presentation H.rotor H.vis pk2) rfl H₂ hs₂ (.nil H₂))) := by
  rcases Option.eq_none_or_eq_some ((stageRun R D o ov pk1).handoffResult o ov) with hn | ⟨H, hn⟩
  · exact Or.inl ⟨hn, hn, runCaptured_cons_none (Handoff.initial R D o ov) pk1 [pk2] hn⟩
  · rcases Option.eq_none_or_eq_some ((stageRun H.state H.presentation H.rotor H.vis pk2).handoffResult H.rotor H.vis)
      with hn2 | ⟨H₂, hn2⟩
    · refine Or.inr (Or.inl ⟨H, hn, hn2, hn, hn2, ?_⟩)
      rw [runCaptured_cons_some (Handoff.initial R D o ov) pk1 [pk2] H hn, runCaptured_cons_none H pk2 [] hn2]
      rfl
    · refine Or.inr (Or.inr ⟨H, H₂, hn, hn2, hn, hn2, ?_⟩)
      rw [runCaptured_cons_some (Handoff.initial R D o ov) pk1 [pk2] H hn, runCaptured_cons_some H pk2 [] H₂ hn2,
        runCaptured_nil]
      rfl

/-- **The composed account of two packets IS the reviewed two-stage composed footprint**, on every branch. -/
theorem runCaptured_two_account :
    (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).account = (twoStagePackets R D o ov pk1 pk2).footprint := by
  rw [CapturedTrace.account_erase, erase_runCaptured]
  exact runPackets_two_account R D o ov pk1 pk2

/-- **The produced hand-offs of two packets are the reviewed first hand-off and the reviewed `secondHandoff`.** -/
theorem runCaptured_two_handoffs :
    (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).handoffs[0]? = (stageRun R D o ov pk1).handoffResult o ov ∧
      (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).handoffs[1]? = secondHandoff R D o ov pk1 pk2 := by
  rw [CapturedTrace.handoffs_erase, erase_runCaptured]
  exact runPackets_two_handoffs R D o ov pk1 pk2

/-- The interpreted second target of the reviewed composition is the state of the second produced hand-off. -/
theorem runCaptured_two_state :
    (twoStagePackets R D o ov pk1 pk2).state =
      ((runCaptured (Handoff.initial R D o ov) [pk1, pk2]).handoffs[1]?).map Handoff.state := by
  rw [CapturedTrace.handoffs_erase, erase_runCaptured]
  exact runPackets_two_state R D o ov pk1 pk2

/-- **The observation of two packets projects to the reviewed two-stage observation**, on every branch. -/
theorem runCaptured_two_observe :
    (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).observe.toTwoStage =
      some (twoStagePackets R D o ov pk1 pk2).observe := by
  rw [CapturedTrace.observe_erase, erase_runCaptured]
  exact runPackets_two_observe R D o ov pk1 pk2

/-- The first stored stage of two packets is the reviewed first stage, on every branch. -/
theorem runCaptured_two_first :
    (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).observe.stages.firstStage =
      some (twoStagePackets R D o ov pk1 pk2).observe.first := by
  rw [CapturedTrace.observe_erase, erase_runCaptured]
  exact runPackets_two_first R D o ov pk1 pk2

/-- **The stored outcomes of two packets ARE the reviewed two-stage outcomes**: on the stopped branch, one receipt
storing the reviewed first outcome. -/
theorem runCaptured_two_receipts_stopped (f : StageOutcome R D (StageInputs R D o ov))
    (he : twoStagePackets R D o ov pk1 pk2 = .stopped f) :
    ∃ hp, (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).receipts = [⟨Handoff.initial R D o ov, pk1, f, hp⟩] := by
  rcases Option.eq_none_or_eq_some ((stageRun R D o ov pk1).handoffResult o ov) with hn | ⟨H, hn⟩
  · rw [(twoStagePackets_stopped R D o ov pk1 pk2 hn).1] at he
    cases he
    rw [runCaptured_cons_none (Handoff.initial R D o ov) pk1 [pk2] hn]
    exact ⟨rfl, rfl⟩
  · rw [(twoStagePackets_handed R D o ov pk1 pk2 H hn).1] at he
    cases he

/-- **The stored outcomes of two packets ARE the reviewed two-stage outcomes**: on the continued branch, two receipts
storing the reviewed first outcome and the reviewed second outcome at the first hand-off. -/
theorem runCaptured_two_receipts_continued (f : StageOutcome R D (StageInputs R D o ov)) (H : Handoff)
    (s : StageOutcome H.state H.presentation (StageInputs H.state H.presentation H.rotor H.vis))
    (hl : ∀ ev ∈ s.footprint, ev.Lawful H.state) (he : twoStagePackets R D o ov pk1 pk2 = .continued f H s hl) :
    ∃ hp₁ hp₂, (runCaptured (Handoff.initial R D o ov) [pk1, pk2]).receipts =
      [⟨Handoff.initial R D o ov, pk1, f, hp₁⟩, ⟨H, pk2, s, hp₂⟩] := by
  rcases Option.eq_none_or_eq_some ((stageRun R D o ov pk1).handoffResult o ov) with hn | ⟨H', hn⟩
  · rw [(twoStagePackets_stopped R D o ov pk1 pk2 hn).1] at he
    cases he
  · rw [(twoStagePackets_handed R D o ov pk1 pk2 H' hn).1] at he
    cases he
    rcases Option.eq_none_or_eq_some ((stageRun H.state H.presentation H.rotor H.vis pk2).handoffResult H.rotor H.vis)
      with hn2 | ⟨H₂, hn2⟩
    · rw [runCaptured_cons_some (Handoff.initial R D o ov) pk1 [pk2] H hn, runCaptured_cons_none H pk2 [] hn2]
      exact ⟨rfl, rfl, rfl⟩
    · rw [runCaptured_cons_some (Handoff.initial R D o ov) pk1 [pk2] H hn, runCaptured_cons_some H pk2 [] H₂ hn2,
        runCaptured_nil]
      exact ⟨rfl, rfl, rfl⟩

end Two

/-! ## Later packets after a stop; continuation after a successful prefix -/

section AppendRestProjections

theorem CapturedTrace.appendRest_account : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).account = t.account
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step h _ out _ h' _ t, l =>
    congrArg (out.footprint ++ ·)
      (underlyingEvents_congr h.state h.rotor h.vis h'.state _ _ (t.appendRest_account l) _ _)

theorem CapturedTrace.appendRest_executed : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).executed = t.executed
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ out _ h' _ t, l => by
    show ExecutedStages.advanced out.forget h'.state h'.presentation (t.appendRest l).executed =
      ExecutedStages.advanced out.forget h'.state h'.presentation t.executed
    rw [t.appendRest_executed l]

/-- Appending to the unconsumed suffix leaves the observation unchanged. -/
theorem CapturedTrace.appendRest_observe {h : Handoff} (t : CapturedTrace h) (l : List InputPacket) :
    (t.appendRest l).observe = t.observe := by
  show PacketObservation.mk (t.appendRest l).executed (t.appendRest l).account = PacketObservation.mk t.executed t.account
  rw [t.appendRest_executed l, t.appendRest_account l]

theorem CapturedTrace.appendRest_views : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).views = t.views
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step h _ _ _ h' _ t, l => congrArg (_ :: ·) (congrArg (List.map (CapturedView.shift h.state h'.state))
      (t.appendRest_views l))

end AppendRestProjections

/-- **Unused-tail noninterference for the observation**: after a stop, the observation read from the stored
outcomes does not depend on the packets after it. -/
theorem runCaptured_append_stopped_observe (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runCaptured h l₁).stopped = true) : (runCaptured h (l₁ ++ l₂)).observe = (runCaptured h l₁).observe := by
  rw [runCaptured_append_of_stopped l₁ l₂ h hst]
  exact (runCaptured h l₁).appendRest_observe l₂

/-- **Two different tails after a stop** give the same observation, the same stored outcomes and the same produced
hand-offs. -/
theorem runCaptured_suffix_not_inspected (l₁ l₂ l₂' : List InputPacket) (h : Handoff)
    (hst : (runCaptured h l₁).stopped = true) :
    (runCaptured h (l₁ ++ l₂)).observe = (runCaptured h (l₁ ++ l₂')).observe ∧
      (runCaptured h (l₁ ++ l₂)).receipts = (runCaptured h (l₁ ++ l₂')).receipts ∧
      (runCaptured h (l₁ ++ l₂)).handoffs = (runCaptured h (l₁ ++ l₂')).handoffs := by
  rw [runCaptured_append_of_stopped l₁ l₂ h hst, runCaptured_append_of_stopped l₁ l₂' h hst,
    CapturedTrace.appendRest_observe, CapturedTrace.appendRest_observe, CapturedTrace.appendRest_receipts,
    CapturedTrace.appendRest_receipts, CapturedTrace.appendRest_handoffs, CapturedTrace.appendRest_handoffs]
  exact ⟨rfl, rfl, rfl⟩

/-- **The append law of the account after a prefix that did not stop**: the prefix's account, then the
continuation's account translated through the prefix's chain of produced records by `chainUnderlyingEvents`. -/
theorem CapturedTrace.graft_account {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final)
    (hst : t.stopped = false) :
    (t.graft t').account = t.account ++ chainUnderlyingEvents h.state h.rotor h.vis t.records t'.account
      (fun ev hev => t.final_state_chain ▸ t'.account_lawful ev hev) := by
  induction t with
  | nil h => rfl
  | stop h pk out hout hn rest => cases hst
  | step h pk out hout h' hs t ih =>
    obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (StageOutcome.handoffResult_some_iff h.rotor h.vis out h').mp hs
    have ih' := ih t' hst
    have e2 := underlyingEvents_of_eq_append h.state h.rotor h.vis (handoff h.state h.presentation P hok h.rotor h.vis).state
      (t.graft t').account t.account _ ih' (t.graft t').account_lawful t.account_lawful
      (chainUnderlyingEvents_lawful _ _ _ _ _ _)
    show out.footprint ++ underlyingEvents h.state h.rotor h.vis _ (t.graft t').account
      (t.graft t').account_lawful = _
    rw [e2]
    exact (List.append_assoc _ _ _).symm

/-- **The append law for captured runs**: the account of `l₁ ++ l₂` after a prefix that did not stop is the prefix's
account followed by the account of the captured run on `l₂` FROM THE PREFIX'S FINAL HAND-OFF, translated through
the prefix's chain of produced records. -/
theorem runCaptured_account_append (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runCaptured h l₁).stopped = false) :
    (runCaptured h (l₁ ++ l₂)).account = (runCaptured h l₁).account ++
      chainUnderlyingEvents h.state h.rotor h.vis (runCaptured h l₁).records
        (runCaptured (runCaptured h l₁).final l₂).account
        (fun ev hev => (runCaptured h l₁).final_state_chain ▸
          (runCaptured (runCaptured h l₁).final l₂).account_lawful ev hev) := by
  rw [runCaptured_append_of_complete l₁ l₂ h hst]
  exact (runCaptured h l₁).graft_account _ hst

end TurmiteLean.Parity
