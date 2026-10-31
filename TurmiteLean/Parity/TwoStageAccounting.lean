import TurmiteLean.Parity.TwoStage

/-!
# Execution-faithful accounting and footprint determinism of the two-stage composition

* **Phases of a stage** (`StageInputs.geometryEvents` … `StageInputs.fold11Events`): the reviewed chronological
  transcript of a stage IS, in order, its node-(6) questions (the node-(5) companion tracing), the node-(7)
  preparation, the node-(7) completed fold, the node-(9) fossil questions, the node-(10) visitedness questions,
  the node-(11) preparation and the node-(11) completed fold (`StageInputs.chronological_phases`, by definition).
* **The second stage's logical transcript and its translation** (`secondLogical`, `secondUnderlying`): on the
  handed branch, the reviewed chronological transcript of the second stage (lawful for R′), and its ordered
  translation through the re-entry adapters into the questions sent to the ORIGINAL oracles (parity inputs kept
  in position) — which IS the finite evaluator's transcript on the requests the second stage actually made
  (`secondUnderlying_eq_eval`); phase by phase (`StageInputs.translate_phases`). Nothing is re-executed.
* **The composed footprint** (`twoStageChronological`): the COMPLETE first-stage footprint, THEN the translated
  second stage — on a non-handed first stage the first-stage footprint alone (`twoStageChronological_stopped`); the
  first stage is always a prefix and every translated second-stage event is present (`twoStageChronological_retains`),
  so questions made before any failure, of either stage, are kept. Lawful in the ORIGINAL domains
  (`twoStageChronological_lawful`); the total bound is the first-stage bound plus the second-stage bound
  (`twoStageChronological_length`), the translated second stage being no longer than its logical transcript.
* **Provenance and timestamps**: every first-stage question carries a T_i answer; every translated second-stage
  question a T_i answer reconciled to T_{i+2} (`twoStageChronological_timestamps`); every logical second-stage
  answer is the adapters' value (`adapted_stage_sources`, source by source: companion tracing, both
  preparations, both folds, fossil tracing, visitedness recovery) and hence a T_{i+2} value
  (`adapted_stage_timestamps`). **Inputs** stay separated by stage and phase, each with its own vector or the
  bookkeeping zero (`twoStageChronological_inputs`); no global answer function is formed.
* **Second-stage provenance at the actual hand-off** (`twoStage_second_answersAdapted`,
  `twoStage_second_timestamps`): whatever the first stage hands on, its oracles ARE the adapters of the original
  record, so the second stage's logical answers are adapter values and T_{i+2} values.
* **Footprint determinism, derived in order** (`StageInputs.agreements` → `StageInputs.det_chain`, then
  `twoStage_det_first`, `twoStage_det_second`, `twoStage_det_composed`; `twoStage_agrees_first`,
  `twoStage_agrees_second` split one agreement hypothesis on the composed footprint into the two stages'):
  agreement of a second original oracle pair with the FIRST execution's
  recorded footprints only — the first stage's (logical = underlying) and the second stage's UNDERLYING footprint,
  transported to logical agreement at R′ through the provenance (`stage2_logical_agrees`). First the equal
  first-stage outputs (the reviewed `assemble_det`), hence the hand-off of the same payload — equal handed states
  and presentations; then, at the handed state, equal captured geometry and contexts BEFORE budgets are
  transported, equal schedules BEFORE vectors are transported (`StageInputs.transportAlong`: the reviewed
  `Fin.cast` transports along the derived equalities), equal folds, sites, domains, assembled states and
  transcripts; finally equal composed outputs and composed footprints. No equality of intermediate states,
  contexts, schedules or caches is assumed.

Correction (2026-10-31): "equal composed outputs" above overstates the result. `twoStage_det_composed` does not
prove the two composed outputs literally equal: it states each one separately, as a `continued` output carrying its
own hand-off, `handoff R D P hok o₂ ov₂` and `handoff R D P hok o ov`. These hand-offs have equal states and
presentations, but they retain different adapter closures (`rotorAdapter R o₂ R′` versus `rotorAdapter R o R′`, and
likewise for visitedness), which need not be equal as functions off the queried cells. What is proved equal is the
first-stage run, transcript and assembly (hence the payload), the handed state and presentation, the second-stage
assembly output, the interpreted second target and the composed footprint.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Query sequences of translations -/

theorem eventQueries_append (l₁ l₂ : List Event) : eventQueries (l₁ ++ l₂) = eventQueries l₁ ++ eventQueries l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e l₁ ih =>
    cases e with
    | query q =>
      show q :: eventQueries (l₁ ++ l₂) = (q :: eventQueries l₁) ++ eventQueries l₂
      rw [ih, List.cons_append]
    | input req v =>
      show eventQueries (l₁ ++ l₂) = eventQueries l₁ ++ eventQueries l₂
      exact ih

theorem eventQueries_map_query (qs : List Query) : eventQueries (qs.map Event.query) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    show q :: eventQueries (qs.map Event.query) = q :: qs
    rw [ih]

section Translation
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- The questions of a translated event list are the ordered translation of its logical questions. -/
theorem eventQueries_underlyingEvents (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    eventQueries (underlyingEvents R o ov R' evs h) = underlyingList R o ov R' (eventQueries evs) (eventQueries_lawful R' evs h) := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    cases e with
    | query q =>
      rw [underlyingEvents_query, eventQueries_append, eventQueries_map_query, ih]
      rfl
    | input req v =>
      rw [underlyingEvents_input]
      exact ih _

/-- **Execution faithfulness**: the questions of a translated event list are exactly the finite evaluator's
transcript on the requests of its logical questions — the adapter calls actually made, in order. -/
theorem underlyingEvents_eq_eval (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    eventQueries (underlyingEvents R o ov R' evs h) =
      (evalRequests R o ov R' (requestsOfQueries R' (eventQueries evs) (eventQueries_lawful R' evs h))).2 := by
  rw [eventQueries_underlyingEvents, underlyingList_eq_eval]

/-- The translation of seven consecutive phases is the concatenation of their translations, in order. -/
theorem underlyingEvents_seven (l1 l2 l3 l4 l5 l6 l7 : List Event)
    (h : ∀ ev ∈ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7, ev.Lawful R')
    (h1 : ∀ ev ∈ l1, ev.Lawful R') (h2 : ∀ ev ∈ l2, ev.Lawful R') (h3 : ∀ ev ∈ l3, ev.Lawful R')
    (h4 : ∀ ev ∈ l4, ev.Lawful R') (h5 : ∀ ev ∈ l5, ev.Lawful R') (h6 : ∀ ev ∈ l6, ev.Lawful R')
    (h7 : ∀ ev ∈ l7, ev.Lawful R') :
    underlyingEvents R o ov R' (l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) h =
      underlyingEvents R o ov R' l1 h1 ++ underlyingEvents R o ov R' l2 h2 ++ underlyingEvents R o ov R' l3 h3 ++
        underlyingEvents R o ov R' l4 h4 ++ underlyingEvents R o ov R' l5 h5 ++ underlyingEvents R o ov R' l6 h6 ++
        underlyingEvents R o ov R' l7 h7 := by
  rw [underlyingEvents_append, underlyingEvents_append, underlyingEvents_append, underlyingEvents_append,
    underlyingEvents_append, underlyingEvents_append]

end Translation

/-! ## The phases of a stage -/

section Phases
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- The stage's node-(6) executed questions — the node-(5) companion tracing — as events. -/
noncomputable def StageInputs.geometryEvents (inp : StageInputs R D o ov) : List Event := (node6Q R D o inp.b).2.map Event.query
/-- The stage's node-(7) schedule preparation (the empty-cache dummy fold). -/
noncomputable def StageInputs.prep7Events (inp : StageInputs R D o ov) : List Event := node7PrepFootprint R D o inp.b ov inp.b7
/-- The stage's node-(7) completed parity fold (empty on a failed branch). -/
noncomputable def StageInputs.fold7Events (inp : StageInputs R D o ov) : List Event := (node7Run R D o inp.b ov inp.b7 inp.w).events
/-- The stage's node-(9) fossil-tracing questions. -/
noncomputable def StageInputs.fossilEvents (inp : StageInputs R D o ov) : List Event := inp.run9.transcript.map Event.query
/-- The stage's node-(10) visitedness questions. -/
noncomputable def StageInputs.visitedEvents (inp : StageInputs R D o ov) : List Event := inp.run10.transcript.map Event.query
/-- The stage's node-(11) schedule preparation. -/
noncomputable def StageInputs.prep11Events (inp : StageInputs R D o ov) : List Event := node11PrepFootprint R D o ov inp.run10 inp.b11
/-- The stage's node-(11) completed parity fold (empty on a failed branch). -/
noncomputable def StageInputs.fold11Events (inp : StageInputs R D o ov) : List Event := inp.run.events

/-- **The chronological transcript of a stage is its seven phases, in order.** -/
theorem StageInputs.chronological_phases (inp : StageInputs R D o ov) :
    inp.chronological = inp.geometryEvents ++ inp.prep7Events ++ inp.fold7Events ++ inp.fossilEvents ++
      inp.visitedEvents ++ inp.prep11Events ++ inp.fold11Events := rfl

/-- Every phase of a stage is lawful for the stage's OWN record. -/
theorem StageInputs.phases_lawful (inp : StageInputs R D o ov) :
    (∀ ev ∈ inp.geometryEvents, ev.Lawful R) ∧ (∀ ev ∈ inp.prep7Events, ev.Lawful R) ∧
    (∀ ev ∈ inp.fold7Events, ev.Lawful R) ∧ (∀ ev ∈ inp.fossilEvents, ev.Lawful R) ∧
    (∀ ev ∈ inp.visitedEvents, ev.Lawful R) ∧ (∀ ev ∈ inp.prep11Events, ev.Lawful R) ∧
    (∀ ev ∈ inp.fold11Events, ev.Lawful R) := by
  have hl := inp.chronological_lawful
  rw [StageInputs.chronological_phases] at hl
  refine ⟨fun ev h => hl ev ?_, fun ev h => hl ev ?_, fun ev h => hl ev ?_, fun ev h => hl ev ?_,
    fun ev h => hl ev ?_, fun ev h => hl ev ?_, fun ev h => hl ev ?_⟩
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; exact h
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact h
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right; exact h
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right; exact h
  · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact h
  · apply List.mem_append_left; apply List.mem_append_right; exact h
  · apply List.mem_append_right; exact h

/-- **The translation of a stage, phase by phase**: the translated chronological transcript is the concatenation, in
order, of the translations of its seven phases (for any lawfulness proofs). -/
theorem StageInputs.translate_phases (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (inp : StageInputs R D o ov)
    (h1 : ∀ ev ∈ inp.geometryEvents, ev.Lawful R) (h2 : ∀ ev ∈ inp.prep7Events, ev.Lawful R)
    (h3 : ∀ ev ∈ inp.fold7Events, ev.Lawful R) (h4 : ∀ ev ∈ inp.fossilEvents, ev.Lawful R)
    (h5 : ∀ ev ∈ inp.visitedEvents, ev.Lawful R) (h6 : ∀ ev ∈ inp.prep11Events, ev.Lawful R)
    (h7 : ∀ ev ∈ inp.fold11Events, ev.Lawful R) :
    underlyingEvents R₀ o₀ ov₀ R inp.chronological inp.chronological_lawful =
      underlyingEvents R₀ o₀ ov₀ R inp.geometryEvents h1 ++ underlyingEvents R₀ o₀ ov₀ R inp.prep7Events h2 ++
        underlyingEvents R₀ o₀ ov₀ R inp.fold7Events h3 ++ underlyingEvents R₀ o₀ ov₀ R inp.fossilEvents h4 ++
        underlyingEvents R₀ o₀ ov₀ R inp.visitedEvents h5 ++ underlyingEvents R₀ o₀ ov₀ R inp.prep11Events h6 ++
        underlyingEvents R₀ o₀ ov₀ R inp.fold11Events h7 :=
  underlyingEvents_seven R₀ o₀ ov₀ R _ _ _ _ _ _ _ inp.chronological_lawful h1 h2 h3 h4 h5 h6 h7

end Phases

/-! ## Provenance and timestamps of a stage run with the re-entry adapters -/

section AdaptedStage
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) {R' : StoredArcState} {D' : List Cell}

/-- **Logical-answer provenance of a stage run with the re-entry adapters, source by source**, derived from the
executions: every recorded answer of the companion tracing, both preparations, both completed folds, the fossil
tracing and the visitedness recovery is the adapters' own value; the whole logical transcript has adapted answers. -/
theorem adapted_stage_sources (inp : StageInputs R' D' (rotorAdapter R o R') (visAdapter R ov R')) :
    (∀ q ∈ (node6Q R' D' (rotorAdapter R o R') inp.b).2, q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q, Event.query q ∈ inp.prep7Events → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q, Event.query q ∈ inp.fold7Events → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q ∈ inp.run9.transcript, q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q ∈ inp.run10.transcript, q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q, Event.query q ∈ inp.prep11Events → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    (∀ q, Event.query q ∈ inp.fold11Events → q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R')) ∧
    AnswersAdapted R o ov R' (eventQueries inp.chronological) (eventQueries_lawful R' _ inp.chronological_lawful) :=
  ⟨node6Q_agrees_self R' _ _ D' inp.b,
    prepFootprint_agrees_self R' _ _ _,
    fun q h => node7Run_events_agrees_self R' _ _ D' inp.b inp.b7 inp.w (.query q) h,
    node9_transcript_agrees_self R' _ _ D' _ inp.b9,
    node10_transcript_agrees_self R' _ _ D' _,
    prepFootprint_agrees_self R' _ _ _,
    fun q h => node11Run_events_agrees_self R' _ _ D' _ inp.b11 inp.w11 (.query q) h,
    answersAdapted_of_events R o ov R' inp.chronological inp.chronological_lawful inp.chronological_agrees_self⟩

/-- **The logical agreement of a second original oracle pair at R′, from agreement on the UNDERLYING footprint**: the
stage's logical questions carry the adapters' answers (provenance), so `agreesEvents_of_underlying` applies. -/
theorem stage2_logical_agrees (inp : StageInputs R' D' (rotorAdapter R o R') (visAdapter R ov R'))
    (o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hu : ∀ q, Event.query q ∈ underlyingEvents R o ov R' inp.chronological inp.chronological_lawful → q.AgreesWith R o₂ ov₂) :
    ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R' (rotorAdapter R o₂ R') (visAdapter R ov₂ R') :=
  agreesEvents_of_underlying R o ov R' o₂ ov₂ inp.chronological inp.chronological_lawful inp.chronological_agrees_self hu

end AdaptedStage

section AdaptedTimestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {R' : StoredArcState} {D' : List Cell}

/-- **Timestamps of a stage run with the re-entry adapters** (local adapter hypotheses only, ANY new record): every
logical answer is a T_{i+2} value; every underlying answer of its translation is a T_i value that is also the
T_{i+2} value, lawful in the ORIGINAL domains. -/
theorem adapted_stage_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (inp : StageInputs R' D' (rotorAdapter R o R') (visAdapter R ov R')) :
    (∀ q, Event.query q ∈ inp.chronological →
      (∃ x r, q = .rotor x r ∧ ¬ R'.Material x ∧ r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ R'.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u)) ∧
    (∀ q, Event.query q ∈ underlyingEvents R o ov R' inp.chronological inp.chronological_lawful →
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u)) :=
  ⟨logicalEvents_timestamps hR hb o ho ov hov R' inp.chronological inp.chronological_lawful inp.chronological_agrees_self,
    underlyingEvents_timestamps hR hb o ho ov hov R' inp.chronological inp.chronological_lawful⟩

/-- **Timestamps of a stage run at the original record** (its questions go to the original oracles directly): every
question carries a T_i answer. -/
theorem stage_query_timestamps {R : StoredArcState} {D : List Cell} (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (inp : StageInputs R D o ov) :
    ∀ q, Event.query q ∈ inp.chronological →
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u) := by
  intro q hq
  have hl : q.Lawful R := inp.chronological_lawful _ hq
  have ha := inp.chronological_agrees_self q hq
  cases q with
  | rotor x r =>
    left
    refine ⟨x, r, rfl, hl, ?_⟩
    rw [← ha hl, ho ⟨x, hl⟩, W_returnTime_symbols σ₀ hb i]
  | vis u b =>
    right
    refine ⟨u, b, rfl, hl, ?_⟩
    rw [← ha hl, hov ⟨u, hl⟩]

end AdaptedTimestamps

/-! ## The composed footprint -/

section Composed
variable {R : StoredArcState} {D : List Cell}

/-- The second stage's logical transcript on a hand-off output: the reviewed chronological transcript of the
stage at the handed state; empty when nothing is handed on. -/
noncomputable def secondLogical (first : HandoffOutput R D) (in2 : HandedInputs) : List Event :=
  match first with
  | .notAssembled _ => []
  | .handed _ _ _ h => (in2 h).chronological

/-- **The second stage's translated footprint**: its logical questions replaced, in order, by the questions the
re-entry adapters of the ORIGINAL record send to the ORIGINAL oracles; parity inputs kept in position. -/
noncomputable def secondUnderlying (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (first : HandoffOutput R D) (in2 : HandedInputs) : List Event :=
  match first with
  | .notAssembled _ => []
  | .handed _ _ _ h => underlyingEvents R o ov h.state (in2 h).chronological (in2 h).chronological_lawful

/-- The reviewed bound of the second stage on a hand-off output (0 when nothing is handed on). -/
noncomputable def secondBound (first : HandoffOutput R D) (in2 : HandedInputs) : Nat :=
  match first with
  | .notAssembled _ => 0
  | .handed _ _ _ h => (in2 h).bound

end Composed

/-- **The composed chronological footprint**: the complete first-stage footprint, THEN the second stage's
translated footprint. -/
noncomputable def twoStageChronological (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs) : List Event :=
  in1.chronological ++ secondUnderlying o ov in1.handoffOutput in2

/-- The composed bound: the first-stage bound plus the second-stage bound. -/
noncomputable def twoStageBound (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs) : Nat :=
  in1.bound + secondBound in1.handoffOutput in2

section ComposedFacts
variable {R : StoredArcState} {D : List Cell} (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs)

theorem secondUnderlying_lawful (first : HandoffOutput R D) : ∀ ev ∈ secondUnderlying o ov first in2, ev.Lawful R := by
  cases first with
  | notAssembled src => intro ev h; cases h
  | handed src P hok h => exact underlyingEvents_lawful R o ov h.state _ _

theorem secondUnderlying_length (first : HandoffOutput R D) :
    (secondUnderlying o ov first in2).length ≤ (secondLogical first in2).length := by
  cases first with
  | notAssembled src => exact Nat.le_refl 0
  | handed src P hok h => exact underlyingEvents_length_le R o ov h.state _ _

theorem secondLogical_length (first : HandoffOutput R D) : (secondLogical first in2).length ≤ secondBound first in2 := by
  cases first with
  | notAssembled src => exact Nat.le_refl 0
  | handed src P hok h => exact (in2 h).chronological_length

/-- **A non-handed first stage contributes its whole footprint and nothing else.** -/
theorem twoStageChronological_stopped (h : in1.assembled.isAssembled = false) :
    twoStageChronological R D o ov in1 in2 = in1.chronological := by
  unfold twoStageChronological StageInputs.handoffOutput
  cases hout : in1.assembled with
  | assembled src P hok =>
    rw [hout] at h
    cases h
  | noPayload src => exact List.append_nil _
  | malformed src P => exact List.append_nil _
  | incomplete src P mN mPi => exact List.append_nil _

/-- **A handed first stage**: its whole footprint, then the second stage's footprint at the authentic hand-off,
translated through the adapters over the ORIGINAL record and oracles. -/
theorem twoStageChronological_handed (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h : in1.assembled = .assembled src P hok) :
    twoStageChronological R D o ov in1 in2 =
      in1.chronological ++ underlyingEvents R o ov (handoff R D P hok o ov).state
        (in2 (handoff R D P hok o ov)).chronological (in2 (handoff R D P hok o ov)).chronological_lawful := by
  unfold twoStageChronological
  rw [(twoStage_of_assembled o ov in1 in2 src P hok h).1]
  rfl

/-- The first-stage footprint is a prefix of the composed footprint on every branch. -/
theorem twoStageChronological_first_prefix : in1.chronological <+: twoStageChronological R D o ov in1 in2 :=
  List.prefix_append _ _

/-- **Lawful access in the ORIGINAL domains** for the whole composed footprint. -/
theorem twoStageChronological_lawful : ∀ ev ∈ twoStageChronological R D o ov in1 in2, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact in1.chronological_lawful ev h
  · exact secondUnderlying_lawful o ov in2 _ ev h

/-- **The total bound**: the first-stage bound plus the second-stage bound (the translated second stage is no
longer than its logical transcript). -/
theorem twoStageChronological_length :
    (twoStageChronological R D o ov in1 in2).length ≤ twoStageBound R D o ov in1 in2 := by
  unfold twoStageChronological twoStageBound
  rw [List.length_append]
  have h1 := in1.chronological_length
  have h2 := secondUnderlying_length o ov in2 in1.handoffOutput
  have h3 := secondLogical_length in2 in1.handoffOutput
  omega

/-- **Nothing is dropped**: every first-stage event is in the composed footprint, and on the handed branch every
second-stage event is there in translated form — each logical question by its underlying questions, each parity
input unchanged. -/
theorem twoStageChronological_retains :
    (∀ ev ∈ in1.chronological, ev ∈ twoStageChronological R D o ov in1 in2) ∧
    ∀ (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true), in1.assembled = .assembled src P hok →
      (∀ q, ∀ hq : Event.query q ∈ (in2 (handoff R D P hok o ov)).chronological,
        ∀ q' ∈ underlyingOf R o ov (handoff R D P hok o ov).state q ((in2 (handoff R D P hok o ov)).chronological_lawful _ hq),
          Event.query q' ∈ twoStageChronological R D o ov in1 in2) ∧
      (∀ req v, Event.input req v ∈ (in2 (handoff R D P hok o ov)).chronological →
        Event.input req v ∈ twoStageChronological R D o ov in1 in2) := by
  refine ⟨fun ev h => List.mem_append_left _ h, fun src P hok hout => ⟨?_, ?_⟩⟩
  · intro q hq q' hq'
    rw [twoStageChronological_handed o ov in1 in2 src P hok hout]
    exact List.mem_append_right _ (underlyingEvents_query_mem R o ov _ _ _ q hq q' hq')
  · intro req v h
    rw [twoStageChronological_handed o ov in1 in2 src P hok hout]
    exact List.mem_append_right _ ((mem_underlyingEvents_input R o ov _ _ _ req v).mpr h)

/-- **Accounting chronologically for every phase**: on the handed branch the composed footprint is the first stage's
seven phases, then the second stage's seven phases — companion geometry, node-(7) preparation, node-(7) fold,
fossil geometry, visitedness, node-(11) preparation, node-(11) fold — each translated in order. -/
theorem twoStageChronological_phases (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : in1.assembled = .assembled src P hok) :
    twoStageChronological R D o ov in1 in2 =
      (in1.geometryEvents ++ in1.prep7Events ++ in1.fold7Events ++ in1.fossilEvents ++ in1.visitedEvents ++
        in1.prep11Events ++ in1.fold11Events) ++
      (underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).geometryEvents ((in2 (handoff R D P hok o ov)).phases_lawful).1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).prep7Events ((in2 (handoff R D P hok o ov)).phases_lawful).2.1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).fold7Events ((in2 (handoff R D P hok o ov)).phases_lawful).2.2.1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).fossilEvents ((in2 (handoff R D P hok o ov)).phases_lawful).2.2.2.1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).visitedEvents
          ((in2 (handoff R D P hok o ov)).phases_lawful).2.2.2.2.1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).prep11Events
          ((in2 (handoff R D P hok o ov)).phases_lawful).2.2.2.2.2.1 ++
        underlyingEvents R o ov _ (in2 (handoff R D P hok o ov)).fold11Events
          ((in2 (handoff R D P hok o ov)).phases_lawful).2.2.2.2.2.2) := by
  rw [twoStageChronological_handed o ov in1 in2 src P hok hout, StageInputs.translate_phases R o ov]
  rfl

/-- **Execution faithfulness of the translated second stage**: on the handed branch its questions are exactly the
finite evaluator's transcript on the requests the second stage actually made, in order. -/
theorem secondUnderlying_eq_eval (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : in1.assembled = .assembled src P hok) :
    eventQueries (secondUnderlying o ov in1.handoffOutput in2) =
      (evalRequests R o ov (handoff R D P hok o ov).state
        (requestsOfQueries (handoff R D P hok o ov).state (eventQueries (in2 (handoff R D P hok o ov)).chronological)
          (eventQueries_lawful _ _ (in2 (handoff R D P hok o ov)).chronological_lawful))).2 := by
  rw [(twoStage_of_assembled o ov in1 in2 src P hok hout).1]
  exact underlyingEvents_eq_eval R o ov _ _ _

/-- **The inputs of the composed footprint are separated by stage and phase**: bookkeeping zeros of the four
preparations, the decoded coordinates of the first stage's own node-(7) and node-(11) vectors, and — on the handed
branch — those of the second stage's own vectors; no global answer function is formed. -/
theorem twoStageChronological_inputs (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ twoStageChronological R D o ov in1 in2) :
    (Event.input req v ∈ in1.chronological ∧
      ((Event.input req v ∈ in1.prep7Events ∧ v = 0) ∨
       (Event.input req v ∈ in1.fold7Events ∧ v = decode in1.schedule7 (expand in1.schedule7 in1.w) req) ∨
       (Event.input req v ∈ in1.prep11Events ∧ v = 0) ∨
       (Event.input req v ∈ in1.fold11Events ∧ v = decode in1.schedule11 (expand in1.schedule11 in1.w11) req))) ∨
    (∃ H, in1.handoffOutput.result = some H ∧ Event.input req v ∈ (in2 H).chronological ∧
      ((Event.input req v ∈ (in2 H).prep7Events ∧ v = 0) ∨
       (Event.input req v ∈ (in2 H).fold7Events ∧ v = decode (in2 H).schedule7 (expand (in2 H).schedule7 (in2 H).w) req) ∨
       (Event.input req v ∈ (in2 H).prep11Events ∧ v = 0) ∨
       (Event.input req v ∈ (in2 H).fold11Events ∧
          v = decode (in2 H).schedule11 (expand (in2 H).schedule11 (in2 H).w11) req))) := by
  unfold twoStageChronological at h
  rcases List.mem_append.mp h with h1 | h2
  · exact Or.inl ⟨h1, in1.chronological_inputs req v h1⟩
  · right
    cases hg : in1.handoffOutput with
    | notAssembled src =>
      rw [hg] at h2
      cases h2
    | handed src P hok H =>
      rw [hg] at h2
      have h2' := (mem_underlyingEvents_input R o ov H.state (in2 H).chronological (in2 H).chronological_lawful req v).mp h2
      exact ⟨H, rfl, h2', (in2 H).chronological_inputs req v h2'⟩

end ComposedFacts

/-! ## Provenance of the second stage at the actual hand-off -/

section SecondProvenance
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Logical-answer provenance of the second stage at the actual hand-off**: whatever the first stage hands on, the
second stage's recorded logical answers are the re-entry adapters' own values (derived from its executions; the
hand-off's oracles ARE the adapters of the original record, `handoffOf_result_some_iff`). -/
theorem twoStage_second_answersAdapted (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (in1 : StageInputs R D o ov) (in2 : HandedInputs) (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    AnswersAdapted R o ov H.state (eventQueries (in2 H).chronological) (eventQueries_lawful _ _ (in2 H).chronological_lawful) := by
  obtain ⟨src, P, hok, _, rfl⟩ := (handoffOf_result_some_iff R D o ov in1.assembled H).mp hH
  exact (adapted_stage_sources R o ov (in2 (handoff R D P hok o ov))).2.2.2.2.2.2.2

/-- **The second stage's logical answers are T_{i+2} values** at the actual hand-off (local adapter hypotheses
only). -/
theorem twoStage_second_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (in1 : StageInputs R D o ov) (in2 : HandedInputs) (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    ∀ q, Event.query q ∈ (in2 H).chronological →
      (∃ x r, q = .rotor x r ∧ ¬ H.state.Material x ∧
        r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ H.state.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  obtain ⟨src, P, hok, _, rfl⟩ := (handoffOf_result_some_iff R D o ov in1.assembled H).mp hH
  exact (adapted_stage_timestamps hR hb o ho ov hov (in2 (handoff R D P hok o ov))).1

end SecondProvenance

/-! ## Timestamps of the composed footprint -/

section ComposedTimestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Timestamps of every question of the composed footprint**, with the reconciliation explicit: a first-stage
question carries a T_i answer of the original oracles; a translated second-stage question is lawful in the ORIGINAL
domains and carries a T_i answer that is also the T_{i+2} value (untouchedness, two-lap visitedness). Local
hypotheses only: no correctness of R′ is used. -/
theorem twoStageChronological_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (in1 : StageInputs R D o ov) (in2 : HandedInputs) :
    ∀ q, Event.query q ∈ twoStageChronological R D o ov in1 in2 →
      (Event.query q ∈ in1.chronological ∧
        ((∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x)) ∨
         (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u))) ∨
      (Event.query q ∈ secondUnderlying o ov in1.handoffOutput in2 ∧
        ((∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
         (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
            v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
            v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u))) := by
  intro q hq
  rcases List.mem_append.mp hq with h1 | h2
  · exact Or.inl ⟨h1, stage_query_timestamps hb o ho ov hov in1 q h1⟩
  · refine Or.inr ⟨h2, ?_⟩
    cases hg : in1.handoffOutput with
    | notAssembled src =>
      rw [hg] at h2
      cases h2
    | handed src P hok H =>
      rw [hg] at h2
      exact underlyingEvents_timestamps hR hb o ho ov hov H.state (in2 H).chronological (in2 H).chronological_lawful q h2

end ComposedTimestamps

/-! ## Stage determinism from agreement on the recorded footprint, in order, with explicit transport -/

section StageDet
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- **Agreement on a stage's recorded footprint, phase by phase**, from agreement on its chronological questions; the
fold inputs agree by construction (each is the answer function's own value) — no input agreement is assumed. -/
theorem StageInputs.agreements (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    (∀ q ∈ (node6Q R D o inp.b).2, q.AgreesWith R o₂ ov₂) ∧
    (∀ q, Event.query q ∈ node7PrepFootprint R D o inp.b ov inp.b7 → q.AgreesWith R o₂ ov₂) ∧
    (∀ ev ∈ (compressedFold R o ov (node7Items R D o inp.b inp.b7) inp.w).2.2,
      ev.AgreesWith R o₂ ov₂ (decode (scheduleD R o ov (node7Items R D o inp.b inp.b7))
        (expand (scheduleD R o ov (node7Items R D o inp.b inp.b7)) inp.w))) ∧
    (∀ q ∈ (node9Run R D o inp.b ov inp.b7 inp.w inp.b9).transcript, q.AgreesRotor R o₂) ∧
    (∀ q ∈ (node10Run R D o inp.b ov inp.b7 inp.w inp.b9).transcript, q.AgreesVis R ov₂) ∧
    (∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11 →
      q.AgreesWith R o₂ ov₂) ∧
    (∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11) inp.w11).2.2,
      ev.AgreesWith R o₂ ov₂ (decode (scheduleD R o ov (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11))
        (expand (scheduleD R o ov (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11)) inp.w11))) := by
  refine ⟨fun q h => hu q (node6Q_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 q h),
    fun q h => hu q (prep7_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 _ h), ?_,
    fun q h => Query.agreesRotor_of_agreesWith R o₂ ov₂ q
      (hu q (node9_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 q h)),
    fun q h => Query.agreesVis_of_agreesWith R o₂ ov₂ q
      (hu q (node10_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 q h)),
    fun q h => hu q (prep11_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 _ h), ?_⟩
  · intro ev hev
    cases ev with
    | query q => exact hu q (compressedFold7_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 _ hev)
    | input req v =>
      exact (foldDX_input_value R o ov _ (node7Items R D o inp.b inp.b7) CurveCache.empty req v hev).symm
  · intro ev hev
    cases ev with
    | query q => exact hu q (compressedFold11_mem_chronological R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11 _ hev)
    | input req v =>
      exact (foldDX_input_value R o ov _ (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11)
        CurveCache.empty req v hev).symm

/-- **Explicit transport of a stage's supplied inputs** along PROVED equalities of its generated contexts, schedules
and sites — the reviewed `transportBudgets`/`transportVec`/`transportSites` (`Fin.cast` re-indexing). The equalities
are arguments; the data are the supplied ones, re-indexed. -/
noncomputable def StageInputs.transport (inp : StageInputs R D o ov) {o₂ : {c : Cell // ¬ R.Material c} → Rotor}
    {ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool}
    (e7 : node7ContextsOf R D o₂ inp.b = node7ContextsOf R D o inp.b)
    (s7 : scheduleD R o₂ ov₂ (node7Items R D o₂ inp.b (transportBudgets e7 inp.b7)) =
      scheduleD R o ov (node7Items R D o inp.b inp.b7))
    (e9 : node9Sites R D o₂ inp.b ov₂ (transportBudgets e7 inp.b7) (transportVec s7 inp.w) =
      node9Sites R D o inp.b ov inp.b7 inp.w)
    (e11 : node11ContextsOf R D (node10Run R D o₂ inp.b ov₂ (transportBudgets e7 inp.b7) (transportVec s7 inp.w)
        (transportSites e9 inp.b9)) = node11ContextsOf R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9))
    (s11 : scheduleD R o₂ ov₂ (node11Items R D (node10Run R D o₂ inp.b ov₂ (transportBudgets e7 inp.b7)
        (transportVec s7 inp.w) (transportSites e9 inp.b9)) (transportBudgets e11 inp.b11)) =
      scheduleD R o ov (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11)) :
    StageInputs R D o₂ ov₂ :=
  ⟨inp.b, transportBudgets e7 inp.b7, transportVec s7 inp.w, transportSites e9 inp.b9, transportBudgets e11 inp.b11,
    transportVec s11 inp.w11⟩

/-- (1) **Equal generated contexts**, derived from the node-(6) agreement — BEFORE any budget is transported. -/
theorem StageInputs.contexts7_det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    node7ContextsOf R D o₂ inp.b = node7ContextsOf R D o inp.b :=
  node7_contexts_det R D o o₂ inp.b ov₂ (inp.agreements o₂ ov₂ hu).1

/-- (2) **Equal node-(7) schedules** after the budgets are transported — BEFORE the vector is transported. -/
theorem StageInputs.schedule7_det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    scheduleD R o₂ ov₂ (node7Items R D o₂ inp.b (transportBudgets (inp.contexts7_det o₂ ov₂ hu) inp.b7)) =
      scheduleD R o ov (node7Items R D o inp.b inp.b7) :=
  node7_schedule_det R D o o₂ inp.b ov ov₂ (inp.agreements o₂ ov₂ hu).1 inp.b7 (inp.agreements o₂ ov₂ hu).2.1

/-- (3) **Equal generated node-(9) sites**, after the node-(7) vector is transported. -/
theorem StageInputs.sites9_det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    node9Sites R D o₂ inp.b ov₂ (transportBudgets (inp.contexts7_det o₂ ov₂ hu) inp.b7)
        (transportVec (inp.schedule7_det o₂ ov₂ hu) inp.w) = node9Sites R D o inp.b ov inp.b7 inp.w :=
  node9_sites_det R D o o₂ inp.b ov ov₂ (inp.agreements o₂ ov₂ hu).1 inp.b7 (inp.agreements o₂ ov₂ hu).2.1 inp.w
    (inp.agreements o₂ ov₂ hu).2.2.1

/-- (4) **Equal generated node-(11) contexts**, after the node-(9) budgets are transported. -/
theorem StageInputs.contexts11_det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    node11ContextsOf R D (node10Run R D o₂ inp.b ov₂ (transportBudgets (inp.contexts7_det o₂ ov₂ hu) inp.b7)
        (transportVec (inp.schedule7_det o₂ ov₂ hu) inp.w) (transportSites (inp.sites9_det o₂ ov₂ hu) inp.b9)) =
      node11ContextsOf R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) :=
  node11_contexts_det R D o o₂ inp.b ov ov₂ (inp.agreements o₂ ov₂ hu).1 inp.b7 (inp.agreements o₂ ov₂ hu).2.1 inp.w
    (inp.agreements o₂ ov₂ hu).2.2.1 inp.b9 (inp.agreements o₂ ov₂ hu).2.2.2.1 (inp.agreements o₂ ov₂ hu).2.2.2.2.1

/-- (5) **Equal node-(11) schedules** after the node-(11) budgets are transported — BEFORE the vector is. -/
theorem StageInputs.schedule11_det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    scheduleD R o₂ ov₂ (node11Items R D (node10Run R D o₂ inp.b ov₂ (transportBudgets (inp.contexts7_det o₂ ov₂ hu) inp.b7)
        (transportVec (inp.schedule7_det o₂ ov₂ hu) inp.w) (transportSites (inp.sites9_det o₂ ov₂ hu) inp.b9))
        (transportBudgets (inp.contexts11_det o₂ ov₂ hu) inp.b11)) =
      scheduleD R o ov (node11Items R D (node10Run R D o inp.b ov inp.b7 inp.w inp.b9) inp.b11) :=
  node11_schedule_det R D o o₂ inp.b ov ov₂ (inp.agreements o₂ ov₂ hu).1 inp.b7 (inp.agreements o₂ ov₂ hu).2.1 inp.w
    (inp.agreements o₂ ov₂ hu).2.2.1 inp.b9 (inp.agreements o₂ ov₂ hu).2.2.2.1 (inp.agreements o₂ ov₂ hu).2.2.2.2.1 inp.b11
    (inp.agreements o₂ ov₂ hu).2.2.2.2.2.1

/-- **The second execution's supplied inputs**: the first execution's, transported explicitly along the DERIVED
equalities (1)–(5). The agreement proof only types the `Fin.cast`s; the data are the supplied ones. -/
noncomputable def StageInputs.transportAlong (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    StageInputs R D o₂ ov₂ :=
  inp.transport (inp.contexts7_det o₂ ov₂ hu) (inp.schedule7_det o₂ ov₂ hu) (inp.sites9_det o₂ ov₂ hu)
    (inp.contexts11_det o₂ ov₂ hu) (inp.schedule11_det o₂ ov₂ hu)

/-- **Stage determinism, derived in order**: from agreement on the first execution's recorded footprint only, the same
captured geometry and executed node-(6) transcript, the same generated contexts (before budgets are transported),
the same schedule (before the vector is transported), the same completed fold, sites, fossil receipts, visitedness
domain and table, node-(11) contexts, schedule and fold, run, chronological transcript, assembly and state. -/
theorem StageInputs.det_chain (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    node6 R D o₂ inp.b = node6 R D o inp.b ∧
    (node6Q R D o₂ inp.b).2 = (node6Q R D o inp.b).2 ∧
    node7ContextsOf R D o₂ inp.b = node7ContextsOf R D o inp.b ∧
    (inp.transportAlong o₂ ov₂ hu).schedule7 = inp.schedule7 ∧
    compressedFold R o₂ ov₂ (inp.transportAlong o₂ ov₂ hu).items7 (inp.transportAlong o₂ ov₂ hu).w =
      compressedFold R o ov inp.items7 inp.w ∧
    (inp.transportAlong o₂ ov₂ hu).sites9 = inp.sites9 ∧
    (inp.transportAlong o₂ ov₂ hu).run9 = inp.run9 ∧
    (inp.transportAlong o₂ ov₂ hu).run10 = inp.run10 ∧
    node11ContextsOf R D (inp.transportAlong o₂ ov₂ hu).run10 = node11ContextsOf R D inp.run10 ∧
    (inp.transportAlong o₂ ov₂ hu).schedule11 = inp.schedule11 ∧
    compressedFold R o₂ ov₂ (inp.transportAlong o₂ ov₂ hu).items11 (inp.transportAlong o₂ ov₂ hu).w11 =
      compressedFold R o ov inp.items11 inp.w11 ∧
    (inp.transportAlong o₂ ov₂ hu).run = inp.run ∧
    (inp.transportAlong o₂ ov₂ hu).chronological = inp.chronological ∧
    (inp.transportAlong o₂ ov₂ hu).assembled = inp.assembled ∧
    (inp.transportAlong o₂ ov₂ hu).assembled.state = inp.assembled.state := by
  obtain ⟨h6, hp7, hf7, h9, h10, hp11, hf11⟩ := inp.agreements o₂ ov₂ hu
  have e6 := node7_node6_det R D o o₂ inp.b ov₂ h6
  have e6q : (node6Q R D o₂ inp.b).2 = (node6Q R D o inp.b).2 :=
    (node6_det_executed R D o o₂ inp.b (fun q hq => Query.agreesRotor_of_agreesWith R o₂ ov₂ q (h6 q hq))).2
  have e7 := node7_contexts_det R D o o₂ inp.b ov₂ h6
  have s7 := node7_schedule_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7
  have f7 := node7_fold_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7
  have e9 := node9_sites_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7
  have r9 := (node9_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9).1
  have r10 := (node10_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10).1
  have e11 := node11_contexts_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10
  have s11 := node11_schedule_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10 inp.b11 hp11
  have f11 := node11_fold_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10 inp.b11 hp11 inp.w11 hf11
  have d11 := node11_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10 inp.b11 hp11 inp.w11 hf11
  have da := assemble_det R D o o₂ inp.b ov ov₂ h6 inp.b7 hp7 inp.w hf7 inp.b9 h9 h10 inp.b11 hp11 inp.w11 hf11
  exact ⟨e6, e6q, e7, s7, f7, e9, r9, r10, e11, s11, f11, d11.1, d11.2, da.1, da.2.2⟩

/-- The short form: the same run, chronological transcript and assembly. -/
theorem StageInputs.det (inp : StageInputs R D o ov) (o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (hu : ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o₂ ov₂) :
    (inp.transportAlong o₂ ov₂ hu).run = inp.run ∧
    (inp.transportAlong o₂ ov₂ hu).chronological = inp.chronological ∧
    (inp.transportAlong o₂ ov₂ hu).assembled = inp.assembled :=
  let hc := inp.det_chain o₂ ov₂ hu
  ⟨hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end StageDet

/-! ## Composed footprint determinism -/

section ComposedDet
variable {R : StoredArcState} {D : List Cell} (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs)

/-- From agreement on the FIRST execution's composed footprint: agreement on its first-stage footprint. -/
theorem twoStage_agrees_first (hu : ∀ q, Event.query q ∈ twoStageChronological R D o ov in1 in2 → q.AgreesWith R o₂ ov₂) :
    ∀ q, Event.query q ∈ in1.chronological → q.AgreesWith R o₂ ov₂ :=
  fun q h => hu q (List.mem_append_left _ h)

/-- … and, on the handed branch, agreement on its translated second-stage footprint. -/
theorem twoStage_agrees_second (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : in1.assembled = .assembled src P hok)
    (hu : ∀ q, Event.query q ∈ twoStageChronological R D o ov in1 in2 → q.AgreesWith R o₂ ov₂) :
    ∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).chronological
      (in2 (handoff R D P hok o ov)).chronological_lawful → q.AgreesWith R o₂ ov₂ := by
  intro q h
  apply hu q
  rw [twoStageChronological_handed o ov in1 in2 src P hok hout]
  exact List.mem_append_right _ h

/-- **First the first stage**: from agreement on the first execution's first-stage footprint, the second execution
(with its inputs transported explicitly) produces the same first-stage run, transcript and assembly — the same
payload — hence hands on the same state and presentation (with its own adapters). -/
theorem twoStage_det_first (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : in1.assembled = .assembled res P hok)
    (hu1 : ∀ q, Event.query q ∈ in1.chronological → q.AgreesWith R o₂ ov₂) :
    (in1.transportAlong o₂ ov₂ hu1).run = in1.run ∧
    (in1.transportAlong o₂ ov₂ hu1).chronological = in1.chronological ∧
    (in1.transportAlong o₂ ov₂ hu1).assembled = .assembled res P hok ∧
    (in1.transportAlong o₂ ov₂ hu1).handoffOutput = .handed (.assembled res P hok) P hok (handoff R D P hok o₂ ov₂) ∧
    (handoff R D P hok o₂ ov₂).state = (handoff R D P hok o ov).state ∧
    (handoff R D P hok o₂ ov₂).presentation = (handoff R D P hok o ov).presentation := by
  have hd := in1.det o₂ ov₂ hu1
  have hasm : (in1.transportAlong o₂ ov₂ hu1).assembled = .assembled res P hok := hd.2.2.trans hout
  have hh : (in1.transportAlong o₂ ov₂ hu1).handoffOutput =
      .handed (.assembled res P hok) P hok (handoff R D P hok o₂ ov₂) := by
    unfold StageInputs.handoffOutput
    rw [hasm]
    rfl
  exact ⟨hd.1, hd.2.1, hasm, hh, rfl, rfl⟩

/-- **Then the second stage, at the handed state**: agreement on the FIRST execution's translated (underlying)
second-stage footprint transports, through the provenance, to logical agreement of the second oracle pair's adapters
at R′; the second stage's chain of equalities follows in order (geometry and contexts, then schedules after budget
transport, folds after vector transport, sites, domains, schedules and folds of node (11), run, transcript, assembly,
state), and its translated footprint is the same. -/
theorem twoStage_det_second (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hu2 : ∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).chronological
      (in2 (handoff R D P hok o ov)).chronological_lawful → q.AgreesWith R o₂ ov₂) :
    (∀ q, Event.query q ∈ (in2 (handoff R D P hok o ov)).chronological →
      q.AgreesWith (handoff R D P hok o ov).state (rotorAdapter R o₂ (handoff R D P hok o ov).state) (visAdapter R ov₂ (handoff R D P hok o ov).state)) ∧
    (node6 (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (rotorAdapter R o₂ (handoff R D P hok o ov).state) (in2 (handoff R D P hok o ov)).b =
        node6 (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor (in2 (handoff R D P hok o ov)).b ∧
      (node6Q (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (rotorAdapter R o₂ (handoff R D P hok o ov).state) (in2 (handoff R D P hok o ov)).b).2 =
        (node6Q (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor (in2 (handoff R D P hok o ov)).b).2 ∧
      node7ContextsOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (rotorAdapter R o₂ (handoff R D P hok o ov).state) (in2 (handoff R D P hok o ov)).b =
        node7ContextsOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor (in2 (handoff R D P hok o ov)).b ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).schedule7 = (in2 (handoff R D P hok o ov)).schedule7 ∧
      compressedFold (handoff R D P hok o ov).state (rotorAdapter R o₂ (handoff R D P hok o ov).state) (visAdapter R ov₂ (handoff R D P hok o ov).state) ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).items7
          ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).w =
        compressedFold (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items7 (in2 (handoff R D P hok o ov)).w ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).sites9 = (in2 (handoff R D P hok o ov)).sites9 ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).run9 = (in2 (handoff R D P hok o ov)).run9 ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).run10 = (in2 (handoff R D P hok o ov)).run10 ∧
      node11ContextsOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).run10 =
        node11ContextsOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (in2 (handoff R D P hok o ov)).run10 ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).schedule11 = (in2 (handoff R D P hok o ov)).schedule11 ∧
      compressedFold (handoff R D P hok o ov).state (rotorAdapter R o₂ (handoff R D P hok o ov).state) (visAdapter R ov₂ (handoff R D P hok o ov).state) ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).items11
          ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).w11 =
        compressedFold (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items11 (in2 (handoff R D P hok o ov)).w11 ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).run = (in2 (handoff R D P hok o ov)).run ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).chronological = (in2 (handoff R D P hok o ov)).chronological ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).assembled = (in2 (handoff R D P hok o ov)).assembled ∧
      ((in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)).assembled.state = (in2 (handoff R D P hok o ov)).assembled.state) ∧
    underlyingEvents R o₂ ov₂ (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).chronological (in2 (handoff R D P hok o ov)).chronological_lawful =
      underlyingEvents R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).chronological (in2 (handoff R D P hok o ov)).chronological_lawful := by
  have hlog := stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2
  exact ⟨hlog, (in2 (handoff R D P hok o ov)).det_chain (rotorAdapter R o₂ (handoff R D P hok o ov).state) (visAdapter R ov₂ (handoff R D P hok o ov).state) hlog, underlyingEvents_det R o ov _ o₂ ov₂ _ _ hu2⟩

/-- **Composed footprint determinism**: from agreement of a second original oracle pair with the FIRST execution's
first-stage footprint and its translated second-stage footprint only, the second execution — its first-stage inputs
transported explicitly, its second-stage inputs the explicit transport of the first execution's at the hand-off
(`hin`) — produces the same composed output (the same first-stage payload, the hand-off of the same state and
presentation, the same second-stage assembly), the same interpreted second target and the same composed footprint.
Correction (2026-10-31): the two composed outputs are not literally equal — the statement gives each one
separately, as a `continued` output carrying its own hand-off (`handoff R D P hok o₂ ov₂`, resp.
`handoff R D P hok o ov`); the two hand-offs have equal states and presentations but retain different adapter
closures, which need not be equal off the queried cells. Equal are the first-stage payload, the handed state and
presentation, the second-stage assembly output, the interpreted second target and the composed footprint. -/
theorem twoStage_det_composed (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : in1.assembled = .assembled res P hok)
    (hu1 : ∀ q, Event.query q ∈ in1.chronological → q.AgreesWith R o₂ ov₂)
    (hu2 : ∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).chronological
      (in2 (handoff R D P hok o ov)).chronological_lawful → q.AgreesWith R o₂ ov₂)
    (in2₂ : HandedInputs)
    (hin : in2₂ (handoff R D P hok o₂ ov₂) =
      (in2 (handoff R D P hok o ov)).transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)) :
    twoStage R D o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂ =
      .continued (.handed (.assembled res P hok) P hok (handoff R D P hok o₂ ov₂)) (handoff R D P hok o₂ ov₂)
        (in2 (handoff R D P hok o ov)).assembled ∧
    twoStage R D o ov in1 in2 =
      .continued (.handed (.assembled res P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
        (in2 (handoff R D P hok o ov)).assembled ∧
    (twoStage R D o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂).state = (twoStage R D o ov in1 in2).state ∧
    twoStageChronological R D o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂ = twoStageChronological R D o ov in1 in2 := by
  have hd1 := in1.det o₂ ov₂ hu1
  have hasm1 : (in1.transportAlong o₂ ov₂ hu1).assembled = .assembled res P hok := hd1.2.2.trans hout
  obtain ⟨_, htwo2⟩ := twoStage_of_assembled o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂ res P hok hasm1
  obtain ⟨_, htwo1⟩ := twoStage_of_assembled o ov in1 in2 res P hok hout
  have hd2 := (in2 (handoff R D P hok o ov)).det (rotorAdapter R o₂ (handoff R D P hok o ov).state)
    (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov (in2 (handoff R D P hok o ov)) o₂ ov₂ hu2)
  have e : (in2₂ (handoff R D P hok o₂ ov₂)).assembled = (in2 (handoff R D P hok o ov)).assembled :=
    (congrArg StageInputs.assembled hin).trans hd2.2.2
  have htwo2' : twoStage R D o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂ =
      .continued (.handed (.assembled res P hok) P hok (handoff R D P hok o₂ ov₂)) (handoff R D P hok o₂ ov₂)
        (in2 (handoff R D P hok o ov)).assembled := by
    rw [htwo2, e]
  refine ⟨htwo2', htwo1, ?_, ?_⟩
  · rw [htwo2', htwo1]
    rfl
  · rw [twoStageChronological_handed o₂ ov₂ (in1.transportAlong o₂ ov₂ hu1) in2₂ res P hok hasm1,
      twoStageChronological_handed o ov in1 in2 res P hok hout, hd1.2.1]
    congr 1
    exact (underlyingEvents_congr R o₂ ov₂ (handoff R D P hok o ov).state _ _
      ((congrArg StageInputs.chronological hin).trans hd2.2.1) _ (in2 (handoff R D P hok o ov)).chronological_lawful).trans
      (underlyingEvents_det R o ov (handoff R D P hok o ov).state o₂ ov₂ _ _ hu2)

end ComposedDet

end TurmiteLean.Parity
