import TurmiteLean.Parity.IterationAccounting

/-!
# Footprint determinism of a finite packet-driven iteration, by induction over the stages

Two ORIGINAL oracle pairs `(o, ov)` and `(o₂, ov₂)` on the same original record R and presentation D, and the SAME
finite packet list. Agreement of the second pair is required only with the FIRST execution's composed
original-oracle account; nothing is assumed about intermediate records, intermediate oracle functions, decoded
inputs, an analogue of the reviewed `hin`, or any unqueried cell.

* **The theorem** (`runPackets_det`): the two executions have equal observations (`PacketObservation`: every
  executed stage's forgotten outcome — branch, failure information, captured results, run, assembly, footprint —,
  every produced record and presentation, and the composed account), hence equal composed accounts
  (`runPackets_det_account`), equal executed stages, advance counts, attempt counts, failures, produced records and
  presentations, and unconsumed suffixes (`runPackets_det_executed`, `runPackets_det_advances`,
  `runPackets_det_attempted`, `runPackets_det_failure`, `runPackets_det_produced`, `runPackets_det_records`,
  `runPackets_det_unconsumed`).
* **The induction** is over the packet list with the ROOT generalised, the form of the reviewed
  `twoStagePackets_det` and `chainUnderlyingEvents_det`: agreement on the account gives agreement on the first
  stage's footprint, and the reviewed `chainStageRun_det` at the generalised root (depth zero) gives equal
  forgotten first outcomes; through the reviewed `StageOutcome.handoffResult_some_iff` and
  `StageOutcome.forget_eq_completed` both executions then stop together or hand on the hand-offs of the SAME
  assembled payload, so the next record and presentation are equal — the produced record chain is derived equal
  progressively, one advance at a time. The provenance of the continuation's account is DERIVED from the actual
  run (`PacketTrace.account_agrees_self`), the reviewed `agreesEvents_of_underlying` turns agreement on its
  translation into agreement of the second pair's adapters with it, and the induction hypothesis applies at the
  produced hand-off; the reviewed `underlyingEvents_det` gives the equal translated account.
* **The next stage through the chain, at every depth** (`runPackets_stage_det_chain`): for every executed stage of
  the first execution — at the k-link chain of its preceding records — the second execution ran its stage at the
  terminal hand-off of the SAME chain from ITS OWN original oracles, on the same packet, and the reviewed
  `chainStageRun_det` at depth k gives the equal forgotten outcome and the equal translated segment; the
  second execution's independently decoded inputs are the reviewed transport of the first's
  (`runPackets_stage_det_inputs`, through the reviewed `chainStageRun_det_inputs`). The equality of the view data
  of the two executions comes from the equal observations (`runPackets_views_data`, `runPackets_det_views`).
* **Closures are not compared** (`runPackets_det_closures`): under the same agreement, two original rotor oracles
  that differ at a cell outside the material of the original record and of every produced record give equal
  observations and DIFFERENT final hand-offs; the second execution's retained closures are over ITS OWN original
  oracles (`PacketTrace.final_chain`), and equality of complete oracle-containing outputs is not claimed.

Not claimed: execution on any trajectory; any packet population; infinite iteration; equality of retained
closures; agreement at unqueried cells; joint caches or vectors; automatic budgets; executable extraction;
residual elimination; Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Unfolding of the observation -/

section ObserveUnfold
variable (h : Handoff) (pk : InputPacket)

theorem PacketTrace.observe_nil : (PacketTrace.nil h).observe = ⟨.exhausted, []⟩ := rfl

theorem PacketTrace.observe_stop (hn : h.next pk = none) (rest : List InputPacket) :
    (PacketTrace.stop h pk hn rest).observe = ⟨.stopped (h.stage pk).forget, (h.stage pk).footprint⟩ := rfl

theorem PacketTrace.observe_step (h' : Handoff) (hs : h.next pk = some h') (t : PacketTrace h') :
    (PacketTrace.step h pk h' hs t).observe =
      ⟨.advanced (h.stage pk).forget h'.state h'.presentation t.executed,
        (h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.account t.account_lawful⟩ := rfl

end ObserveUnfold

/-- The first stage's footprint opens the composed account of a run. -/
theorem runPackets_cons_footprint_prefix (h : Handoff) (pk : InputPacket) (rest : List InputPacket) :
    (h.stage pk).footprint <+: (runPackets h (pk :: rest)).account := by
  cases hn : h.next pk with
  | none =>
    rw [runPackets_cons_none h pk rest hn]
    exact List.prefix_refl _
  | some h' =>
    rw [runPackets_cons_some h pk rest h' hn]
    exact List.prefix_append _ _

/-! ## The determinism theorem -/

/-- **Footprint determinism of the finite iteration, by induction over the stages.** For the same original record,
presentation and finite packet list, a second ORIGINAL oracle pair agreeing with every question of the FIRST
execution's composed original-oracle account gives the same observation: the same forgotten outcome of every
executed stage (failures included), the same produced records and presentations, the same number of advances, and
the same composed account. Nothing is assumed about intermediate records or oracle functions, decoded inputs, an
analogue of `hin`, or unqueried cells; the second execution keeps its own closures. -/
theorem runPackets_det : ∀ (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool),
    (∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂) →
    (runPackets (Handoff.initial R D o₂ ov₂) pks).observe = (runPackets (Handoff.initial R D o ov) pks).observe := by
  intro pks
  induction pks with
  | nil =>
    intro R D o o₂ ov ov₂ _
    rw [runPackets_nil, runPackets_nil]
    rfl
  | cons pk rest ih =>
    intro R D o o₂ ov ov₂ hu
    -- the first stage, at the generalised root: the reviewed `chainStageRun_det` at depth zero
    have hu1 : ∀ q, Event.query q ∈ (stageRun R D o ov pk).footprint → q.AgreesWith R o₂ ov₂ :=
      fun q hq => hu q ((runPackets_cons_footprint_prefix (Handoff.initial R D o ov) pk rest).subset hq)
    have hf : (stageRun R D o₂ ov₂ pk).forget = (stageRun R D o ov pk).forget :=
      (chainStageRun_det R o o₂ ov ov₂ [] D pk hu1).1
    rcases Option.eq_none_or_eq_some ((Handoff.initial R D o ov).next pk) with h1 | ⟨H, h1⟩
    · have h1' : (stageRun R D o ov pk).handoffResult o ov = none := h1
      have h2 : (Handoff.initial R D o₂ ov₂).next pk = none :=
        StageOutcome.handoffResult_none_of_forget o o₂ ov ov₂ (stageRun R D o ov pk) (stageRun R D o₂ ov₂ pk) hf h1'
      rw [runPackets_cons_none (Handoff.initial R D o₂ ov₂) pk rest h2,
        runPackets_cons_none (Handoff.initial R D o ov) pk rest h1, PacketTrace.observe_stop, PacketTrace.observe_stop]
      show PacketObservation.mk (ExecutedStages.stopped (stageRun R D o₂ ov₂ pk).forget) (stageRun R D o₂ ov₂ pk).footprint =
        PacketObservation.mk (ExecutedStages.stopped (stageRun R D o ov pk).forget) (stageRun R D o ov pk).footprint
      rw [hf, ← StageOutcome.footprint_forget (stageRun R D o₂ ov₂ pk), hf, StageOutcome.footprint_forget]
    · have h1' : (stageRun R D o ov pk).handoffResult o ov = some H := h1
      obtain ⟨s₁, c, res, src, P, hok, hst1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp h1'
      have hf' : (stageRun R D o₂ ov₂ pk).forget = .completed () c res (.assembled src P hok) := by
        rw [hf, hst1]
        rfl
      obtain ⟨s₂, hst2⟩ := StageOutcome.forget_eq_completed hf'
      have h2 : (Handoff.initial R D o₂ ov₂).next pk = some (handoff R D P hok o₂ ov₂) := by
        show (stageRun R D o₂ ov₂ pk).handoffResult o₂ ov₂ = _
        rw [hst2]
        rfl
      rw [runPackets_cons_some (Handoff.initial R D o ov) pk rest _ h1] at hu
      rw [runPackets_cons_some (Handoff.initial R D o₂ ov₂) pk rest _ h2,
        runPackets_cons_some (Handoff.initial R D o ov) pk rest _ h1]
      -- the continuation's account: agreement on its translation, provenance from the actual run
      have hu2 : ∀ q, Event.query q ∈ underlyingEvents R o ov (targetState R D P hok)
          (runPackets (handoff R D P hok o ov) rest).account (runPackets (handoff R D P hok o ov) rest).account_lawful →
          q.AgreesWith R o₂ ov₂ :=
        fun q hq => hu q (List.mem_append_right _ hq)
      have hlog := agreesEvents_of_underlying R o ov (targetState R D P hok) o₂ ov₂ _ _
        ((runPackets (handoff R D P hok o ov) rest).account_agrees_self) hu2
      have hih := ih (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
        (rotorAdapter R o₂ (targetState R D P hok)) (visAdapter R ov (targetState R D P hok))
        (visAdapter R ov₂ (targetState R D P hok)) hlog
      have hacc : (runPackets (handoff R D P hok o₂ ov₂) rest).account = (runPackets (handoff R D P hok o ov) rest).account :=
        congrArg PacketObservation.account hih
      have hexe : (runPackets (handoff R D P hok o₂ ov₂) rest).executed = (runPackets (handoff R D P hok o ov) rest).executed :=
        congrArg PacketObservation.stages hih
      have hund : underlyingEvents R o₂ ov₂ (targetState R D P hok) (runPackets (handoff R D P hok o₂ ov₂) rest).account
          (runPackets (handoff R D P hok o₂ ov₂) rest).account_lawful =
          underlyingEvents R o ov (targetState R D P hok) (runPackets (handoff R D P hok o ov) rest).account
            (runPackets (handoff R D P hok o ov) rest).account_lawful :=
        (underlyingEvents_congr R o₂ ov₂ _ _ _ hacc _ _).trans (underlyingEvents_det R o ov _ o₂ ov₂ _ _ hu2)
      rw [PacketTrace.observe_step, PacketTrace.observe_step]
      show PacketObservation.mk (ExecutedStages.advanced (stageRun R D o₂ ov₂ pk).forget (targetState R D P hok)
          (nextPresentation P) (runPackets (handoff R D P hok o₂ ov₂) rest).executed)
          ((stageRun R D o₂ ov₂ pk).footprint ++ underlyingEvents R o₂ ov₂ (targetState R D P hok)
            (runPackets (handoff R D P hok o₂ ov₂) rest).account (runPackets (handoff R D P hok o₂ ov₂) rest).account_lawful) =
        PacketObservation.mk (ExecutedStages.advanced (stageRun R D o ov pk).forget (targetState R D P hok)
          (nextPresentation P) (runPackets (handoff R D P hok o ov) rest).executed)
          ((stageRun R D o ov pk).footprint ++ underlyingEvents R o ov (targetState R D P hok)
            (runPackets (handoff R D P hok o ov) rest).account (runPackets (handoff R D P hok o ov) rest).account_lawful)
      rw [hund, hexe, hf, ← StageOutcome.footprint_forget (stageRun R D o₂ ov₂ pk), hf, StageOutcome.footprint_forget]

/-! ## Corollaries: the observable pieces -/

section DetCorollaries
variable (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
  (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (hu : ∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
include hu

/-- **Equal composed footprints.** -/
theorem runPackets_det_account :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).account = (runPackets (Handoff.initial R D o ov) pks).account :=
  congrArg PacketObservation.account (runPackets_det pks R D o o₂ ov ov₂ hu)

/-- Equal executed stages: every forgotten outcome, failures included, and every produced record and presentation. -/
theorem runPackets_det_executed :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).executed = (runPackets (Handoff.initial R D o ov) pks).executed :=
  congrArg PacketObservation.stages (runPackets_det pks R D o o₂ ov ov₂ hu)

/-- Equal successful-advance counts. -/
theorem runPackets_det_advances :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).advances = (runPackets (Handoff.initial R D o ov) pks).advances :=
  calc (runPackets (Handoff.initial R D o₂ ov₂) pks).advances
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.advances := (PacketTrace.executed_advances _).symm
    _ = (runPackets (Handoff.initial R D o ov) pks).executed.advances :=
        congrArg (fun E : ExecutedStages R D => E.advances) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)
    _ = (runPackets (Handoff.initial R D o ov) pks).advances := PacketTrace.executed_advances _

/-- Equal attempt counts. -/
theorem runPackets_det_attempted :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).attempted = (runPackets (Handoff.initial R D o ov) pks).attempted :=
  calc (runPackets (Handoff.initial R D o₂ ov₂) pks).attempted
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.attempted := (PacketTrace.executed_attempted _).symm
    _ = (runPackets (Handoff.initial R D o ov) pks).executed.attempted :=
        congrArg (fun E : ExecutedStages R D => E.attempted) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)
    _ = (runPackets (Handoff.initial R D o ov) pks).attempted := PacketTrace.executed_attempted _

/-- Equal stop flags. -/
theorem runPackets_det_stopped :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).stopped = (runPackets (Handoff.initial R D o ov) pks).stopped :=
  calc (runPackets (Handoff.initial R D o₂ ov₂) pks).stopped
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.endsInStop := (PacketTrace.executed_stopped _).symm
    _ = (runPackets (Handoff.initial R D o ov) pks).executed.endsInStop :=
        congrArg (fun E : ExecutedStages R D => E.endsInStop) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)
    _ = (runPackets (Handoff.initial R D o ov) pks).stopped := PacketTrace.executed_stopped _

/-- Equal failures: the same failed stage outcome at the same record and presentation, or none for both. -/
theorem runPackets_det_failure :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.failure =
      (runPackets (Handoff.initial R D o ov) pks).executed.failure :=
  congrArg (fun E : ExecutedStages R D => E.failure) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)

/-- **Equal produced records and presentations**, in order. -/
theorem runPackets_det_produced :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).produced = (runPackets (Handoff.initial R D o ov) pks).produced :=
  calc (runPackets (Handoff.initial R D o₂ ov₂) pks).produced
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.produced := (PacketTrace.executed_produced _).symm
    _ = (runPackets (Handoff.initial R D o ov) pks).executed.produced :=
        congrArg (fun E : ExecutedStages R D => E.produced) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)
    _ = (runPackets (Handoff.initial R D o ov) pks).produced := PacketTrace.executed_produced _

/-- **Equal produced record chains.** -/
theorem runPackets_det_records :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).records = (runPackets (Handoff.initial R D o ov) pks).records := by
  have e := congrArg (List.map Prod.fst) (runPackets_det_produced pks R D o o₂ ov ov₂ hu)
  unfold PacketTrace.produced at e
  rw [List.map_map, List.map_map] at e
  exact e

/-- Equal unconsumed suffixes (the unused-tail metadata). -/
theorem runPackets_det_unconsumed :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).unconsumed = (runPackets (Handoff.initial R D o ov) pks).unconsumed := by
  rw [runPackets_unconsumed_eq_drop, runPackets_unconsumed_eq_drop, runPackets_det_attempted pks R D o o₂ ov ov₂ hu]

end DetCorollaries

/-! ## View data, determined by the observation -/

/-- The oracle-free data of a stage view: index, chain of preceding records, presentation, packet. -/
def StageView.data (v : StageView) : Nat × List StoredArcState × List Cell × InputPacket :=
  (v.index, v.chain, v.start.presentation, v.packet)

/-- The view data shifted one level from the root. -/
def shiftViewData (R' : StoredArcState) (d : Nat × List StoredArcState × List Cell × InputPacket) :
    Nat × List StoredArcState × List Cell × InputPacket :=
  (d.1 + 1, R' :: d.2.1, d.2.2.1, d.2.2.2)

/-- The view data of an observation's executed stages, read with the packet list. -/
def ExecutedStages.viewData : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D → List InputPacket →
    List (Nat × List StoredArcState × List Cell × InputPacket)
  | _, _, .exhausted, _ => []
  | _, _, .stopped _, [] => []
  | _, D, .stopped _, pk :: _ => [(0, [], D, pk)]
  | _, _, .advanced _ _ _ _, [] => []
  | _, D, .advanced _ R' _ next, pk :: rest => (0, [], D, pk) :: (next.viewData rest).map (shiftViewData R')

/-- **The view data of a run are read off its executed stages and its packet list.** -/
theorem runPackets_views_data : ∀ (pks : List InputPacket) (h : Handoff),
    (runPackets h pks).views.map StageView.data = (runPackets h pks).executed.viewData pks := by
  intro pks
  induction pks with
  | nil => intro h; rw [runPackets_nil]; rfl
  | cons pk rest ih =>
    intro h
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn]
      rfl
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn]
      show StageView.data ⟨0, [], h, pk⟩ :: ((runPackets h' rest).views.map (StageView.shift h'.state)).map StageView.data =
        (0, [], h.presentation, pk) :: ((runPackets h' rest).executed.viewData rest).map (shiftViewData h'.state)
      rw [← ih h', List.map_map, List.map_map]
      rfl

/-- **Equal view data**: under the agreement of `runPackets_det`, the two executions ran their stages at the same
indices, on the same chains of preceding records, at the same presentations and on the same packets. -/
theorem runPackets_det_views (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂) :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).views.map StageView.data =
      (runPackets (Handoff.initial R D o ov) pks).views.map StageView.data := by
  calc (runPackets (Handoff.initial R D o₂ ov₂) pks).views.map StageView.data
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).executed.viewData pks := runPackets_views_data _ _
    _ = (runPackets (Handoff.initial R D o ov) pks).executed.viewData pks :=
        congrArg (fun E : ExecutedStages R D => E.viewData pks) (runPackets_det_executed pks R D o o₂ ov ov₂ hu)
    _ = (runPackets (Handoff.initial R D o ov) pks).views.map StageView.data := (runPackets_views_data _ _).symm

/-! ## The next stage through the chain, at every depth -/

/-- **The k-th stage through the k-link chain** — the reviewed `chainStageRun_det` at depth k. For every executed
stage of the first execution, at the chain `v.chain` of its k preceding records: the first execution ran it at the
terminal hand-off of that chain over the first original pair; the second execution ran its k-th stage at the
terminal hand-off of the SAME chain over ITS OWN original pair, on the same packet; and these two stages have
equal forgotten outcomes and equal segments translated to the original oracles. -/
theorem runPackets_stage_det_chain (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (v : StageView) (hv : v ∈ (runPackets (Handoff.initial R D o ov) pks).views) :
    v.start = chainHandoff R o ov v.chain v.start.presentation ∧
      (∃ v₂ ∈ (runPackets (Handoff.initial R D o₂ ov₂) pks).views, v₂.index = v.index ∧ v₂.chain = v.chain ∧
        v₂.packet = v.packet ∧ v₂.start = chainHandoff R o₂ ov₂ v.chain v.start.presentation) ∧
      ((chainHandoff R o₂ ov₂ v.chain v.start.presentation).stage v.packet).forget =
        ((chainHandoff R o ov v.chain v.start.presentation).stage v.packet).forget ∧
      chainStageSegment R o₂ ov₂ v.chain v.start.presentation v.packet =
        chainStageSegment R o ov v.chain v.start.presentation v.packet := by
  have hspec := (runPackets (Handoff.initial R D o ov) pks).views_spec v hv
  have hseg : ∀ q, Event.query q ∈ chainStageSegment R o ov v.chain v.start.presentation v.packet →
      q.AgreesWith R o₂ ov₂ := by
    intro q hq
    apply hu q
    exact (runPackets (Handoff.initial R D o ov) pks).mem_account_of_segment _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ hq
  have hdet := chainStageRun_det R o o₂ ov ov₂ v.chain v.start.presentation v.packet hseg
  refine ⟨hspec.2.2.1, ?_, hdet.1, hdet.2⟩
  have hd : v.data ∈ (runPackets (Handoff.initial R D o₂ ov₂) pks).views.map StageView.data := by
    rw [runPackets_det_views pks R D o o₂ ov ov₂ hu]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨v₂, hv₂, hdata⟩ := List.mem_map.mp hd
  have hspec₂ := (runPackets (Handoff.initial R D o₂ ov₂) pks).views_spec v₂ hv₂
  have e1 : v₂.index = v.index := congrArg Prod.fst hdata
  have e2 : v₂.chain = v.chain := congrArg (fun d => d.2.1) hdata
  have e3 : v₂.start.presentation = v.start.presentation := congrArg (fun d => d.2.2.1) hdata
  have e4 : v₂.packet = v.packet := congrArg (fun d => d.2.2.2) hdata
  refine ⟨v₂, hv₂, e1, e2, e4, ?_⟩
  have e5 := hspec₂.2.2.1
  rw [e2, e3] at e5
  exact e5

/-- **Input transport at every depth, derived**: when the first execution's k-th stage (at the k-link chain of
its preceding records) decodes `s`, the second execution's k-th stage — at the same chain over its own original
pair, on the same packet — decodes exactly the reviewed transport of `s` (the reviewed
`chainStageRun_det_inputs`). -/
theorem runPackets_stage_det_inputs (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (v : StageView) (hv : v ∈ (runPackets (Handoff.initial R D o ov) pks).views)
    (s : StageInputs (chainRecord R v.chain) v.start.presentation (chainRotor R o v.chain) (chainVis R ov v.chain))
    (hs : ((chainHandoff R o ov v.chain v.start.presentation).stage v.packet).decoded = some s) :
    ∃ hu' : (∀ q, Event.query q ∈ s.chronological →
        q.AgreesWith (chainRecord R v.chain) (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain)),
      ((chainHandoff R o₂ ov₂ v.chain v.start.presentation).stage v.packet).decoded =
        some (s.transportAlong (chainRotor R o₂ v.chain) (chainVis R ov₂ v.chain) hu') := by
  have hseg : ∀ q, Event.query q ∈ chainStageSegment R o ov v.chain v.start.presentation v.packet →
      q.AgreesWith R o₂ ov₂ := by
    intro q hq
    apply hu q
    exact (runPackets (Handoff.initial R D o ov) pks).mem_account_of_segment _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ hq
  exact chainStageRun_det_inputs R o o₂ ov ov₂ v.chain v.start.presentation v.packet s hs hseg

/-! ## What equal observations do not say: the retained closures -/

/-- **Equal observations, different retained closures.** Under the agreement of `runPackets_det`, if the two
original rotor oracles differ at a cell outside the material of the original record and of every record the first
execution produced (necessarily a cell neither execution's account asked about at the root), the two executions
have equal observations while their final hand-offs are different: each execution keeps its closures over its own
original oracles, and equality of complete oracle-containing outputs is not implied. -/
theorem runPackets_det_closures (pks : List InputPacket) (R : StoredArcState) (D : List Cell)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ (runPackets (Handoff.initial R D o ov) pks).account → q.AgreesWith R o₂ ov₂)
    (x : Cell) (hx : ∀ S ∈ R :: (runPackets (Handoff.initial R D o ov) pks).records, ¬ S.Material x)
    (hne : o₂ ⟨x, hx R List.mem_cons_self⟩ ≠ o ⟨x, hx R List.mem_cons_self⟩) :
    (runPackets (Handoff.initial R D o₂ ov₂) pks).observe = (runPackets (Handoff.initial R D o ov) pks).observe ∧
      (runPackets (Handoff.initial R D o₂ ov₂) pks).final ≠ (runPackets (Handoff.initial R D o ov) pks).final := by
  refine ⟨runPackets_det pks R D o o₂ ov ov₂ hu, ?_⟩
  intro heq
  apply hne
  have hrec := runPackets_det_records pks R D o o₂ ov ov₂ hu
  have hx₂ : ∀ S ∈ R :: (runPackets (Handoff.initial R D o₂ ov₂) pks).records, ¬ S.Material x := by
    rw [hrec]
    exact hx
  have hfin₁ := (runPackets (Handoff.initial R D o ov) pks).final_state_chain
  have hfin₂ := (runPackets (Handoff.initial R D o₂ ov₂) pks).final_state_chain
  have hm₁ : ¬ (runPackets (Handoff.initial R D o ov) pks).final.state.Material x := by
    rw [hfin₁]
    exact hx _ (chainRecord_mem R _)
  have hm₂ : ¬ (runPackets (Handoff.initial R D o₂ ov₂) pks).final.state.Material x := by
    rw [hfin₂]
    exact hx₂ _ (chainRecord_mem R _)
  have hc₁ := (runPackets (Handoff.initial R D o ov) pks).final_rotor_chain x hm₁ (hx _ (chainRecord_mem R _))
  have hc₂ := (runPackets (Handoff.initial R D o₂ ov₂) pks).final_rotor_chain x hm₂ (hx₂ _ (chainRecord_mem R _))
  have he₁ := chainRotor_apply_external R o (runPackets (Handoff.initial R D o ov) pks).records x hx
    (hx _ (chainRecord_mem R _))
  have he₂ := chainRotor_apply_external R o₂ (runPackets (Handoff.initial R D o₂ ov₂) pks).records x hx₂
    (hx₂ _ (chainRecord_mem R _))
  have hsame := Handoff.rotor_apply_of_eq heq x hm₂ hm₁
  calc o₂ ⟨x, hx R List.mem_cons_self⟩
      = (runPackets (Handoff.initial R D o₂ ov₂) pks).final.rotor ⟨x, hm₂⟩ := (hc₂.trans he₂).symm
    _ = (runPackets (Handoff.initial R D o ov) pks).final.rotor ⟨x, hm₁⟩ := hsame
    _ = o ⟨x, hx R List.mem_cons_self⟩ := hc₁.trans he₁

end TurmiteLean.Parity
