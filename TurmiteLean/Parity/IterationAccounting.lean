import TurmiteLean.Parity.PacketIteration

/-!
# Accounting of a finite packet-driven iteration at the original oracles: the segment form, its laws,
provenance, the nested-call evaluator, bounds, and the inputs of every executed stage

For a trace `t` from a hand-off `h` (the original data, for `Handoff.initial R D o ov`), the composed account
`t.account` (`PacketIteration.lean`) is root-recursive: a stage's footprint, then the continuation's account
translated by one reviewed link. This module proves that it is EXACTLY the commission's chronological concatenation
of per-stage segments:

* **The segment form** (`StageView`, `PacketTrace.views`, `chainStageSegment`, `PacketTrace.segments`,
  `PacketTrace.account_eq_flatten_segments`): the k-th executed stage has a view — its index k, the chain of the k
  records produced before it, the hand-off it ran at and its packet — and its segment is the stage's footprint
  translated through that k-link chain by the reviewed `chainUnderlyingEvents` from the ORIGINAL record and oracles;
  the account is the concatenation of the segments in order. The view's hand-off is the terminal hand-off of its
  chain and is the hand-off reached after k advances (`PacketTrace.views_spec`), so the segment equals the
  footprint of the stage at the hand-off actually reached, translated through the chain of preceding records
  (`PacketTrace.segment_eq_stage`); for a run its packet is the k-th packet (`runPackets_views_packet`). The
  segment is DEFINED by `chainStageSegment`, which evaluates `stageRun` at the chain's terminal record and oracles:
  no stage outcome is stored or read (see the review correction below).
* **Laws.** Zero stages (`PacketTrace.account_nil`), a stop (`PacketTrace.account_stop`), a step
  (`PacketTrace.account_step`); **append** after a prefix that did not stop (`PacketTrace.account_graft`,
  `runPackets_account_append`): the prefix's account, then the continuation's account translated through the
  prefix's chain of records — an equation between pure-function values.
* **Boundaries, order, repetitions, inputs, questions before failure.** Stage boundaries: the segments, in order
  (`PacketTrace.segments_length`, `PacketTrace.mem_account_of_segment`); phase boundaries inside a decoded stage's
  segment: the reviewed seven phases translated one by one (`chainStageSegment_phases`); every executed stage,
  failed ones included, satisfies the reviewed `StageAccounting` (`PacketTrace.views_accounting`), and the account of
  a stop is the failed stage's whole footprint (`PacketTrace.account_stop`); query order
  and repetitions are the reviewed translation's (`chainUnderlyingEvents_append`, `chainUnderlying_repeat`); input
  values and positions are preserved (`PacketTrace.account_inputs`, `PacketTrace.account_input_retained`).
* **Lawfulness and provenance from the actual outcomes** (`PacketTrace.account_lawful`,
  `PacketTrace.account_agrees_self`, `PacketTrace.segment_agrees_self`): every event is lawful in the original
  domains and every recorded answer is the original oracles' own — the first stage's by the reviewed
  `stageRun_footprint_agrees_self`, the translated ones by the reviewed adapter provenance.
* **The nested-call evaluator** (`chainStageSegment_eq_eval`, `PacketTrace.account_queries_eq_eval`): the questions
  of every segment are the reviewed `chainEvalRequests` transcript on the requests of the stage's own logical
  questions, and the account's questions are their concatenation.
* **The hand-off adds no event** (`PacketTrace.account_step`: the produced hand-off contributes no term), and every
  pipeline event of every executed stage is retained in translated form (`PacketTrace.segment_eq_stage`,
  `PacketTrace.mem_account_of_segment`; each logical question by the questions its chain translation sends to the
  original oracles, `PacketTrace.account_query_retained`; each parity input unchanged,
  `PacketTrace.account_input_retained`).
* **Bounds** (`PacketTrace.footprintTotal`, `PacketTrace.stageBound`, `PacketTrace.account_length_le_footprintTotal`,
  `PacketTrace.footprintTotal_le_stageBound`, `PacketTrace.account_length_le_stageBound`): the account is no longer
  than the executed stages' footprints together (the reviewed translation bound), which is at most the sum, over the
  EXECUTED stages only, of the reviewed `StageInputs.bound` of each stage that decoded its packet and of the
  length of the phases actually reached by each stage that did not.
* **Inputs, preparation zeros and completed folds** (`PacketTrace.account_input_source`,
  `PacketTrace.folds_from_empty`): every input event of the account is one executed stage's own — a bookkeeping
  zero of its preparation or a coordinate of its own decoded vector in its own completed fold (the reviewed
  `PacketInputSource`); every decoded stage's preparations and completed folds start from the reviewed EMPTY cache.
  The only data passed from one stage to the next is the hand-off; no cache and no vector crosses a stage.

Not claimed: execution on any trajectory; any packet population; infinite iteration; joint caches or vectors;
automatic budgets; executable extraction; residual elimination; Addendum 4.

**Review correction (2026-11-01).** The value-producing definitions of this module evaluate the reviewed stage
again: `PacketTrace.segments` through `chainStageSegment` (which calls `stageRun`), `PacketTrace.footprintTotal`
and `PacketTrace.stageBound` through `h.stage pk`. The theorems about them are theorems about these pure functions;
the earlier wording that the segment is a "captured" footprint and that "nothing is run again" is withdrawn. The
segments, phase accounts and bounds read from stored outcomes are in `CapturedProjections.lean`, with their
correspondence to this module's definitions.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Provenance of the account -/

/-- **Answer provenance from the actual stages**: every question of the composed account carries the starting
hand-off's own oracle answer — the first stage's by the reviewed `stageRun_footprint_agrees_self`, the deeper
stages' (translated) by the reviewed adapter provenance `underlyingEvents_agrees_self`. -/
theorem PacketTrace.account_agrees_self : ∀ {h : Handoff} (t : PacketTrace h),
    ∀ q, Event.query q ∈ t.account → q.AgreesWith h.state h.rotor h.vis
  | _, .nil _, _, hq => by cases hq
  | _, .stop h pk _ _, q, hq => stageRun_footprint_agrees_self h.state h.presentation h.rotor h.vis pk q hq
  | _, .step h pk h' _ t, q, hq => by
    rcases List.mem_append.mp hq with h1 | h2
    · exact stageRun_footprint_agrees_self h.state h.presentation h.rotor h.vis pk q h1
    · exact underlyingEvents_agrees_self h.state h.rotor h.vis h'.state _ _ q h2

/-! ## Stage views and segments -/

/-- **A view of an executed stage**: its index, the chain of records produced before it, the hand-off it ran at,
and its packet. -/
structure StageView where
  index : Nat
  chain : List StoredArcState
  start : Handoff
  packet : InputPacket

/-- Seen one level further from the root: one more preceding record. -/
def StageView.shift (R' : StoredArcState) (v : StageView) : StageView :=
  ⟨v.index + 1, R' :: v.chain, v.start, v.packet⟩

/-- The executed stages of a trace, as views relative to the trace's starting hand-off. -/
def PacketTrace.views : {h : Handoff} → PacketTrace h → List StageView
  | _, .nil _ => []
  | _, .stop h pk _ _ => [⟨0, [], h, pk⟩]
  | _, .step h pk h' _ t => ⟨0, [], h, pk⟩ :: t.views.map (StageView.shift h'.state)

/-- **The segment of a stage at the terminal of a record chain**: the footprint of the reviewed packet stage at the
chain's terminal record, presentation and oracles, translated through the chain by the reviewed
`chainUnderlyingEvents` to the root oracles. -/
noncomputable def chainStageSegment (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (pk : InputPacket) :
    List Event :=
  chainUnderlyingEvents R₀ o₀ ov₀ Rs (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint
    (stageRun_footprint_lawful _ _ _ _ pk)

/-- **The segments of a trace**, one per executed stage, in order: the k-th stage's footprint translated through the
k-link chain of the records produced before it. -/
noncomputable def PacketTrace.segments {h : Handoff} (t : PacketTrace h) : List (List Event) :=
  t.views.map (fun v => chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.packet)

section ViewFacts

theorem PacketTrace.views_length : ∀ {h : Handoff} (t : PacketTrace h), t.views.length = t.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => by
    show (t.views.map _).length + 1 = t.attempted + 1
    rw [List.length_map, t.views_length]

theorem PacketTrace.segments_length {h : Handoff} (t : PacketTrace h) : t.segments.length = t.attempted := by
  unfold PacketTrace.segments
  rw [List.length_map, t.views_length]

/-- **Every view is an executed stage at its place**: the k-th stage ran at the hand-off reached after k advances;
its chain is the first k produced records; that hand-off is the terminal hand-off of its chain from the starting
record and oracles; and k is below the number of attempted stages. -/
theorem PacketTrace.views_spec {h : Handoff} (t : PacketTrace h) : ∀ v ∈ t.views,
    t.reached v.index = some v.start ∧ v.chain = t.records.take v.index ∧
      v.start = chainHandoff h.state h.rotor h.vis v.chain v.start.presentation ∧ v.index < t.attempted := by
  induction t with
  | nil h => intro v hv; cases hv
  | stop h pk hn rest =>
    intro v hv
    have hv' : v = ⟨0, [], h, pk⟩ := List.mem_singleton.mp hv
    subst hv'
    exact ⟨rfl, rfl, rfl, Nat.zero_lt_one⟩
  | step h pk h' hs t ih =>
    intro v hv
    obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (Handoff.next_some_iff h pk h').mp hs
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl, Nat.succ_pos _⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨h1, h2, h3, h4⟩ := ih w hw
      refine ⟨h1, ?_, h3, Nat.succ_lt_succ h4⟩
      show _ :: w.chain = List.take (w.index + 1) (_ :: t.records)
      rw [h2]
      rfl

/-- The first view is the first executed stage, at the starting hand-off, on its own packet. -/
theorem PacketTrace.views_head : ∀ {h : Handoff} (t : PacketTrace h), t.attempted ≠ 0 →
    ∃ pk, t.views.head? = some ⟨0, [], h, pk⟩ ∧ t.stages.head? = some (h, pk)
  | _, .nil _, h0 => absurd rfl h0
  | _, .stop _ pk _ _, _ => ⟨pk, rfl, rfl⟩
  | _, .step _ pk _ _ _, _ => ⟨pk, rfl, rfl⟩

/-- The segment at a chain's terminal hand-off is the chain translation of the stage at ANY hand-off equal to it. -/
theorem chainStageSegment_eq_of_handoff (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (H : Handoff)
    (pk : InputPacket) (e : H = chainHandoff R₀ o₀ ov₀ Rs D) :
    ∃ hl : ∀ ev ∈ (H.stage pk).footprint, ev.Lawful (chainRecord R₀ Rs),
      chainStageSegment R₀ o₀ ov₀ Rs D pk = chainUnderlyingEvents R₀ o₀ ov₀ Rs (H.stage pk).footprint hl := by
  subst e
  exact ⟨_, rfl⟩

/-- **The segment of a view is the footprint of the stage at the view's hand-off — evaluated by `Handoff.stage`, not
stored — translated through the chain of the records produced before it** (that chain is the first `index`
produced records), from the starting record and oracles. -/
theorem PacketTrace.segment_eq_stage {h : Handoff} (t : PacketTrace h) (v : StageView) (hv : v ∈ t.views) :
    v.chain = t.records.take v.index ∧
      ∃ hl : ∀ ev ∈ (v.start.stage v.packet).footprint, ev.Lawful (chainRecord h.state v.chain),
        chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.packet =
          chainUnderlyingEvents h.state h.rotor h.vis v.chain (v.start.stage v.packet).footprint hl := by
  obtain ⟨_, hc, hs, _⟩ := t.views_spec v hv
  exact ⟨hc, chainStageSegment_eq_of_handoff h.state h.rotor h.vis v.chain v.start.presentation v.start v.packet hs⟩

end ViewFacts

/-- For a run, the packet of the k-th view is the k-th packet. -/
theorem runPackets_views_packet : ∀ (pks : List InputPacket) (h : Handoff), ∀ v ∈ (runPackets h pks).views,
    ∃ hk : v.index < pks.length, v.packet = pks[v.index]'hk := by
  intro pks
  induction pks with
  | nil => intro h v hv; rw [runPackets_nil] at hv; cases hv
  | cons pk rest ih =>
    intro h v hv
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn] at hv
      rw [List.mem_singleton.mp hv]
      exact ⟨by simp, rfl⟩
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨by simp, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hk, hp⟩ := ih h' w hw
        exact ⟨by show w.index + 1 < rest.length + 1; omega, hp⟩

/-! ## The account is the concatenation of the segments -/

/-- The reviewed single-level translation distributes over a concatenation of translated pieces. -/
theorem underlyingEvents_flatten_map {α : Type} (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) :
    ∀ (L : List α) (F : α → List Event) (hF : ∀ a, ∀ ev ∈ F a, ev.Lawful R')
      (h : ∀ ev ∈ (L.map F).flatten, ev.Lawful R'),
      underlyingEvents R o ov R' (L.map F).flatten h = (L.map (fun a => underlyingEvents R o ov R' (F a) (hF a))).flatten
  | [], _, _, _ => rfl
  | a :: L, F, hF, h =>
    (underlyingEvents_of_eq_append R o ov R' _ (F a) (L.map F).flatten rfl h (hF a)
      (fun ev hev => h ev (List.mem_append_right _ hev))).trans
      (congrArg (underlyingEvents R o ov R' (F a) (hF a) ++ ·) (underlyingEvents_flatten_map R o ov R' L F hF _))

/-- **The account is the chronological concatenation of the per-stage segments**: the k-th executed stage's
footprint translated through the k-link chain of preceding records by `chainUnderlyingEvents`, in order. -/
theorem PacketTrace.account_eq_flatten_segments {h : Handoff} (t : PacketTrace h) :
    t.account = t.segments.flatten := by
  induction t with
  | nil h => rfl
  | stop h pk hn rest => exact (List.append_nil _).symm
  | step h pk h' hs t ih =>
    obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (Handoff.next_some_iff h pk h').mp hs
    have hl : ∀ ev ∈ (t.segments).flatten, ev.Lawful (targetState h.state h.presentation P hok) := by
      intro ev hev
      rw [← ih] at hev
      exact t.account_lawful ev hev
    have hd := underlyingEvents_flatten_map h.state h.rotor h.vis (targetState h.state h.presentation P hok) t.views
      (fun v => chainStageSegment (targetState h.state h.presentation P hok)
        (rotorAdapter h.state h.rotor (targetState h.state h.presentation P hok))
        (visAdapter h.state h.vis (targetState h.state h.presentation P hok)) v.chain v.start.presentation v.packet)
      (fun v => chainUnderlyingEvents_lawful _ _ _ _ _ _) hl
    calc (PacketTrace.step h pk _ hs t).account
        = (h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis (targetState h.state h.presentation P hok)
            t.account t.account_lawful := rfl
      _ = (h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis (targetState h.state h.presentation P hok)
            t.segments.flatten hl :=
          congrArg ((h.stage pk).footprint ++ ·) (underlyingEvents_congr _ _ _ _ _ _ ih _ _)
      _ = (h.stage pk).footprint ++ (t.views.map (fun v => underlyingEvents h.state h.rotor h.vis
            (targetState h.state h.presentation P hok)
            (chainStageSegment (targetState h.state h.presentation P hok)
              (rotorAdapter h.state h.rotor (targetState h.state h.presentation P hok))
              (visAdapter h.state h.vis (targetState h.state h.presentation P hok)) v.chain v.start.presentation v.packet)
            (chainUnderlyingEvents_lawful _ _ _ _ _ _))).flatten :=
          congrArg ((h.stage pk).footprint ++ ·) hd
      _ = (PacketTrace.step h pk _ hs t).segments.flatten := by
          show _ = (chainStageSegment h.state h.rotor h.vis [] h.presentation pk ::
            (t.views.map (StageView.shift (targetState h.state h.presentation P hok))).map
              (fun v => chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.packet)).flatten
          rw [List.map_map]
          exact congrArg ((h.stage pk).footprint ++ ·) (congrArg List.flatten (List.map_congr_left (fun v _ => rfl)))

/-- A segment's events are events of the account. -/
theorem PacketTrace.mem_account_of_segment {h : Handoff} (t : PacketTrace h) (seg : List Event)
    (hseg : seg ∈ t.segments) : ∀ ev ∈ seg, ev ∈ t.account := by
  intro ev hev
  rw [t.account_eq_flatten_segments]
  exact List.mem_flatten.mpr ⟨seg, hseg, hev⟩

/-- Every recorded answer of every segment is the starting hand-off's own oracle answer. -/
theorem PacketTrace.segment_agrees_self {h : Handoff} (t : PacketTrace h) (seg : List Event) (hseg : seg ∈ t.segments) :
    ∀ q, Event.query q ∈ seg → q.AgreesWith h.state h.rotor h.vis :=
  fun q hq => t.account_agrees_self q (t.mem_account_of_segment seg hseg _ hq)

/-! ## The append law -/

/-- **The append law after a prefix that did not stop**: the account of the grafted trace is the prefix's
account, then the continuation's account translated through the prefix's chain of produced records by
`chainUnderlyingEvents` (an equation between pure-function values). -/
theorem PacketTrace.account_graft {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final) (hst : t.stopped = false) :
    (t.graft t').account = t.account ++ chainUnderlyingEvents h.state h.rotor h.vis t.records t'.account
      (fun ev hev => t.final_state_chain ▸ t'.account_lawful ev hev) := by
  induction t with
  | nil h => rfl
  | stop h pk hn rest => cases hst
  | step h pk h' hs t ih =>
    obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (Handoff.next_some_iff h pk h').mp hs
    have ih' := ih t' hst
    have e2 := underlyingEvents_of_eq_append h.state h.rotor h.vis (handoff h.state h.presentation P hok h.rotor h.vis).state
      (t.graft t').account t.account _ ih' (t.graft t').account_lawful t.account_lawful
      (chainUnderlyingEvents_lawful _ _ _ _ _ _)
    show (h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis _ (t.graft t').account
      (t.graft t').account_lawful = _
    rw [e2]
    exact (List.append_assoc _ _ _).symm

/-- **The append law for runs**: the account of `l₁ ++ l₂` after a prefix that did not stop is the prefix's
account followed by the account of the run on `l₂` FROM THE PREFIX'S FINAL HAND-OFF, translated through the
prefix's chain of produced records. -/
theorem runPackets_account_append (l₁ l₂ : List InputPacket) (h : Handoff) (hst : (runPackets h l₁).stopped = false) :
    (runPackets h (l₁ ++ l₂)).account = (runPackets h l₁).account ++
      chainUnderlyingEvents h.state h.rotor h.vis (runPackets h l₁).records
        (runPackets (runPackets h l₁).final l₂).account
        (fun ev hev => (runPackets h l₁).final_state_chain ▸ (runPackets (runPackets h l₁).final l₂).account_lawful ev hev) := by
  rw [runPackets_append_of_complete l₁ l₂ h hst]
  exact (runPackets h l₁).account_graft _ hst

/-! ## Phases, the nested-call evaluator, inputs -/

/-- **Phase boundaries inside a decoded stage's segment**: the segment is the concatenation, in order, of the
translations of the reviewed seven phases — companion geometry, node-(7) preparation, node-(7) fold, fossil
geometry, visitedness, node-(11) preparation, node-(11) fold. -/
theorem chainStageSegment_phases (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (pk : InputPacket)
    (s : StageInputs (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs))
    (hs : (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).decoded = some s) :
    ∃ hseg : ∀ seg ∈ [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents, s.prep11Events,
        s.fold11Events], ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ Rs),
      chainStageSegment R₀ o₀ ov₀ Rs D pk =
        (chainUnderlyingSegments R₀ o₀ ov₀ Rs [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents,
          s.visitedEvents, s.prep11Events, s.fold11Events] hseg).flatten := by
  obtain ⟨_, _, _, _, hfp⟩ := stageRun_decoded_spec _ _ _ _ pk s hs
  have hflat : s.chronological = [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents,
      s.prep11Events, s.fold11Events].flatten := by
    rw [StageInputs.chronological_phases]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hseg : ∀ seg ∈ [s.geometryEvents, s.prep7Events, s.fold7Events, s.fossilEvents, s.visitedEvents,
      s.prep11Events, s.fold11Events], ∀ ev ∈ seg, ev.Lawful (chainRecord R₀ Rs) :=
    fun seg hseg ev hev => s.chronological_lawful ev (by rw [hflat]; exact List.mem_flatten.mpr ⟨seg, hseg, hev⟩)
  refine ⟨hseg, ?_⟩
  unfold chainStageSegment
  rw [chainUnderlyingEvents_congr R₀ o₀ ov₀ Rs _ _ (hfp.trans hflat) _
    (fun ev hev => by
      obtain ⟨seg, hs', hev'⟩ := List.mem_flatten.mp hev
      exact hseg seg hs' ev hev')]
  exact chainUnderlyingEvents_flatten R₀ o₀ ov₀ Rs _ _ hseg

/-- **The nested-call evaluator, per segment**: the questions of a stage's segment are the transcript of the
reviewed `chainEvalRequests` on the requests of the stage's own logical questions — the nested adapter calls
actually made, in order; the provenance premise is the reviewed `stageRun_footprint_agrees_self`. -/
theorem chainStageSegment_eq_eval (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) (pk : InputPacket) :
    eventQueries (chainStageSegment R₀ o₀ ov₀ Rs D pk) =
      (chainEvalRequests R₀ o₀ ov₀ Rs (requestsOfQueries (chainRecord R₀ Rs)
        (eventQueries (stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk).footprint)
        (eventQueries_lawful _ _ (stageRun_footprint_lawful _ _ _ _ pk)))).2 :=
  chainUnderlyingEvents_eq_eval R₀ o₀ ov₀ Rs _ _ (stageRun_footprint_agrees_self _ _ _ _ pk)

theorem eventQueries_flatten : ∀ (L : List (List Event)), eventQueries L.flatten = (L.map eventQueries).flatten
  | [] => rfl
  | l :: L => (eventQueries_append l L.flatten).trans (congrArg (eventQueries l ++ ·) (eventQueries_flatten L))

/-- **The account's questions are the concatenation, stage by stage, of the nested-call evaluator's transcripts.** -/
theorem PacketTrace.account_queries_eq_eval {h : Handoff} (t : PacketTrace h) :
    eventQueries t.account = (t.views.map (fun v =>
      (chainEvalRequests h.state h.rotor h.vis v.chain (requestsOfQueries (chainRecord h.state v.chain)
        (eventQueries (stageRun (chainRecord h.state v.chain) v.start.presentation (chainRotor h.state h.rotor v.chain)
          (chainVis h.state h.vis v.chain) v.packet).footprint)
        (eventQueries_lawful _ _ (stageRun_footprint_lawful _ _ _ _ v.packet)))).2)).flatten := by
  rw [t.account_eq_flatten_segments, eventQueries_flatten]
  unfold PacketTrace.segments
  rw [List.map_map]
  exact congrArg List.flatten (List.map_congr_left (fun v _ =>
    chainStageSegment_eq_eval h.state h.rotor h.vis v.chain v.start.presentation v.packet))

/-- **Input values and positions are preserved**: the parity-input sequence of the account is the concatenation, in
order, of the executed stages' own input sequences. -/
theorem PacketTrace.account_inputs : ∀ {h : Handoff} (t : PacketTrace h),
    eventInputs t.account = (t.stages.map (fun s => eventInputs (s.1.stage s.2).footprint)).flatten
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => (List.append_nil _).symm
  | _, .step h pk h' _ t =>
    (eventInputs_append _ _).trans (congrArg (eventInputs (h.stage pk).footprint ++ ·)
      ((underlyingEvents_inputs h.state h.rotor h.vis h'.state _ _).trans t.account_inputs))

/-- **Every executed stage's phases are accounted**, failed stages included: its outcome satisfies the reviewed
`StageAccounting` (the phases reached, in order, cut at the phase that ended it), at the hand-off it ran at. -/
theorem PacketTrace.views_accounting {h : Handoff} (t : PacketTrace h) (v : StageView) (_hv : v ∈ t.views) :
    StageAccounting v.start.state v.start.presentation v.start.rotor v.start.vis v.packet (v.start.stage v.packet) :=
  stageRun_accounting v.start.state v.start.presentation v.start.rotor v.start.vis v.packet

/-- **Every logical question of every executed stage is retained in translated form**: each question its chain
translation sends to the original oracles is a question of the composed account. -/
theorem PacketTrace.account_query_retained {h : Handoff} (t : PacketTrace h) (v : StageView) (hv : v ∈ t.views)
    (q : Query) (hq : Event.query q ∈ (stageRun (chainRecord h.state v.chain) v.start.presentation
      (chainRotor h.state h.rotor v.chain) (chainVis h.state h.vis v.chain) v.packet).footprint) :
    ∀ q' ∈ chainUnderlying h.state h.rotor h.vis v.chain [q]
        (fun q'' hq'' => by
          rw [List.mem_singleton.mp hq'']
          exact stageRun_footprint_lawful _ _ _ _ v.packet (Event.query q) hq),
      Event.query q' ∈ t.account := by
  intro q' hq'
  have hfl := stageRun_footprint_lawful (chainRecord h.state v.chain) v.start.presentation
    (chainRotor h.state h.rotor v.chain) (chainVis h.state h.vis v.chain) v.packet
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hq
  have hl : ∀ ev ∈ l₁ ++ ([Event.query q] ++ l₂), ev.Lawful (chainRecord h.state v.chain) := by
    intro ev hev
    apply hfl ev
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
  have hseg : chainStageSegment h.state h.rotor h.vis v.chain v.start.presentation v.packet =
      chainUnderlyingEvents h.state h.rotor h.vis v.chain l₁ h1 ++
        (chainUnderlyingEvents h.state h.rotor h.vis v.chain [Event.query q] h2 ++
          chainUnderlyingEvents h.state h.rotor h.vis v.chain l₂ h3) := by
    unfold chainStageSegment
    rw [chainUnderlyingEvents_congr h.state h.rotor h.vis v.chain _ (l₁ ++ ([Event.query q] ++ l₂)) hsplit _ hl,
      chainUnderlyingEvents_append h.state h.rotor h.vis v.chain l₁ _ hl h1 h23,
      chainUnderlyingEvents_append h.state h.rotor h.vis v.chain [Event.query q] l₂ h23 h2 h3]
  have hsingle : chainUnderlyingEvents h.state h.rotor h.vis v.chain [Event.query q] h2 =
      (chainUnderlying h.state h.rotor h.vis v.chain [q]
        (fun q'' hq'' => by
          rw [List.mem_singleton.mp hq'']
          exact stageRun_footprint_lawful _ _ _ _ v.packet (Event.query q) hq)).map Event.query :=
    chainUnderlyingEvents_queries h.state h.rotor h.vis v.chain [q] h2 _
  apply t.mem_account_of_segment _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  rw [hseg, hsingle]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨q', hq', rfl⟩))

/-- Every parity input of every executed stage's footprint is retained in the account, unchanged. -/
theorem PacketTrace.account_input_retained : ∀ {h : Handoff} (t : PacketTrace h), ∀ s ∈ t.stages,
    ∀ req v, Event.input req v ∈ (s.1.stage s.2).footprint → Event.input req v ∈ t.account
  | _, .nil _, _, hs, _, _, _ => by cases hs
  | _, .stop h pk _ _, s, hs, req, v, hin => by
    have hs' : s = (h, pk) := List.mem_singleton.mp hs
    subst hs'
    exact hin
  | _, .step h pk h' _ t, s, hs, req, v, hin => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_append_left _ hin
    · exact List.mem_append_right _
        ((mem_underlyingEvents_input h.state h.rotor h.vis h'.state _ _ req v).mpr (t.account_input_retained s hs req v hin))

/-- **Every input of the account is one executed stage's own**: a bookkeeping zero of its node-(7) or node-(11)
preparation, or a coordinate of its own decoded node-(7) or node-(11) vector in its own completed fold (the
reviewed `PacketInputSource` at the hand-off the stage ran at). -/
theorem PacketTrace.account_input_source : ∀ {h : Handoff} (t : PacketTrace h) (req : ParityRequest) (v : Parity),
    Event.input req v ∈ t.account →
      ∃ s ∈ t.stages, PacketInputSource s.1.state s.1.presentation s.1.rotor s.1.vis s.2 req v
  | _, .nil _, _, _, hin => by cases hin
  | _, .stop h pk _ _, req, v, hin =>
    ⟨(h, pk), List.mem_singleton_self _, stageRun_footprint_inputs h.state h.presentation h.rotor h.vis pk req v hin⟩
  | _, .step h pk h' _ t, req, v, hin => by
    rcases List.mem_append.mp hin with h1 | h2
    · exact ⟨(h, pk), List.mem_cons_self, stageRun_footprint_inputs h.state h.presentation h.rotor h.vis pk req v h1⟩
    · obtain ⟨s, hs, hsrc⟩ := t.account_input_source req v
        ((mem_underlyingEvents_input h.state h.rotor h.vis h'.state _ _ req v).mp h2)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsrc⟩

/-- **Each decoded stage's preparations and completed folds start from the reviewed empty cache**; no cache or
vector is shared between stages (the only datum passed on is the hand-off). -/
theorem PacketTrace.folds_from_empty {h : Handoff} (t : PacketTrace h) : ∀ s ∈ t.stages,
    ∀ inp : StageInputs s.1.state s.1.presentation s.1.rotor s.1.vis, (s.1.stage s.2).decoded = some inp →
      ThreadedDX CurveCache.empty (foldDXFromEmpty s.1.state s.1.rotor s.1.vis dummyAnswer inp.items7).1
          (foldDXFromEmpty s.1.state s.1.rotor s.1.vis dummyAnswer inp.items7).2.1 ∧
        ThreadedDX CurveCache.empty (compressedFold s.1.state s.1.rotor s.1.vis inp.items7 inp.w).1
          (compressedFold s.1.state s.1.rotor s.1.vis inp.items7 inp.w).2.1 ∧
        ThreadedDX CurveCache.empty (foldDXFromEmpty s.1.state s.1.rotor s.1.vis dummyAnswer inp.items11).1
          (foldDXFromEmpty s.1.state s.1.rotor s.1.vis dummyAnswer inp.items11).2.1 ∧
        ThreadedDX CurveCache.empty (compressedFold s.1.state s.1.rotor s.1.vis inp.items11 inp.w11).1
          (compressedFold s.1.state s.1.rotor s.1.vis inp.items11 inp.w11).2.1 :=
  fun s _ inp hinp => stageRun_folds_from_empty s.1.state s.1.presentation s.1.rotor s.1.vis s.2 inp hinp

/-! ## Bounds -/

/-- The total length of the executed stages' own footprints (stages actually run only). -/
noncomputable def PacketTrace.footprintTotal : {h : Handoff} → PacketTrace h → Nat
  | _, .nil _ => 0
  | _, .stop h pk _ _ => (h.stage pk).footprint.length
  | _, .step h pk _ _ t => (h.stage pk).footprint.length + t.footprintTotal

/-- The reviewed per-stage bound of an outcome: `StageInputs.bound` when the stage decoded its packet; otherwise
the length of its footprint — exactly the phases it reached. -/
noncomputable def StageOutcome.reviewedBound {R : StoredArcState} {D : List Cell}
    {o : {c : Cell // ¬ R.Material c} → Rotor} {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}
    (out : StageOutcome R D (StageInputs R D o ov)) : Nat :=
  match out.decoded with
  | some s => s.bound
  | none => out.footprint.length

/-- The sum over the EXECUTED stages of their reviewed per-stage bounds. -/
noncomputable def PacketTrace.stageBound : {h : Handoff} → PacketTrace h → Nat
  | _, .nil _ => 0
  | _, .stop h pk _ _ => (h.stage pk).reviewedBound
  | _, .step h pk _ _ t => (h.stage pk).reviewedBound + t.stageBound

/-- A stage's footprint is within its reviewed per-stage bound. -/
theorem stageRun_footprint_le_reviewedBound (R : StoredArcState) (D : List Cell)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk : InputPacket) :
    (stageRun R D o ov pk).footprint.length ≤ (stageRun R D o ov pk).reviewedBound := by
  unfold StageOutcome.reviewedBound
  cases hs : (stageRun R D o ov pk).decoded with
  | none => exact Nat.le_refl _
  | some s =>
    obtain ⟨_, _, _, _, hfp⟩ := stageRun_decoded_spec R D o ov pk s hs
    rw [hfp]
    exact s.chronological_length

/-- **The translation bound**: the account is no longer than the executed stages' footprints together. -/
theorem PacketTrace.account_length_le_footprintTotal : ∀ {h : Handoff} (t : PacketTrace h),
    t.account.length ≤ t.footprintTotal
  | _, .nil _ => Nat.le_refl 0
  | _, .stop _ _ _ _ => Nat.le_refl _
  | _, .step h pk h' _ t => by
    show ((h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.account t.account_lawful).length ≤
      (h.stage pk).footprint.length + t.footprintTotal
    rw [List.length_append]
    exact Nat.add_le_add_left (Nat.le_trans (underlyingEvents_length_le _ _ _ _ _ _)
      t.account_length_le_footprintTotal) _

/-- The executed stages' footprints are within the sum of their reviewed per-stage bounds. -/
theorem PacketTrace.footprintTotal_le_stageBound : ∀ {h : Handoff} (t : PacketTrace h),
    t.footprintTotal ≤ t.stageBound
  | _, .nil _ => Nat.le_refl 0
  | _, .stop h pk _ _ => stageRun_footprint_le_reviewedBound h.state h.presentation h.rotor h.vis pk
  | _, .step h pk _ _ t => Nat.add_le_add (stageRun_footprint_le_reviewedBound h.state h.presentation h.rotor h.vis pk)
      t.footprintTotal_le_stageBound

/-- **The total bound**: the composed account is no longer than the sum, over the executed stages only, of the
reviewed per-stage bounds. -/
theorem PacketTrace.account_length_le_stageBound {h : Handoff} (t : PacketTrace h) : t.account.length ≤ t.stageBound :=
  Nat.le_trans t.account_length_le_footprintTotal t.footprintTotal_le_stageBound

/-- A decoded stage contributes its reviewed `StageInputs.bound`. -/
theorem StageOutcome.reviewedBound_of_decoded {R : StoredArcState} {D : List Cell}
    {o : {c : Cell // ¬ R.Material c} → Rotor} {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}
    (out : StageOutcome R D (StageInputs R D o ov)) (s : StageInputs R D o ov) (hs : out.decoded = some s) :
    out.reviewedBound = s.bound := by
  unfold StageOutcome.reviewedBound
  rw [hs]

end TurmiteLean.Parity
