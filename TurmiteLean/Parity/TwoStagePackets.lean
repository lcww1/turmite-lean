import TurmiteLean.Parity.InputPacketDeterminism

/-!
# The two-stage composition on two finite packets: hand-off, accounting, determinism without `hin`, soundness at
i+4 and conditional completion

The wrapper (`twoStagePackets R D o ov pk1 pk2`, through `twoStagePacketsOf`) receives TWO separate data-only packets.
The first stage is the packet run of `pk1` at (R, D, o, ov). Its hand-off is the reviewed `handoffOf` on the assembly
of a completed stage (`StageOutcome.handoffResult`); a packet-shape failure, a pipeline stop or a completion whose
assembly is not `assembled` hands nothing on, and the output is `stopped` with no second-stage run
(`twoStagePackets_stopped`). On a hand-off H the second stage is the packet run of `pk2` at H's state, presentation
and adapters (`twoStagePackets_handed`): the second packet is decoded against the domains generated at the handed
state. The first-stage outcome is retained on every branch (`twoStagePackets_first`).

* **Composed accounting** (`TwoStagePacketOutput.footprint`): the first stage's footprint, then the second stage's
  translated through the re-entry adapters into the questions sent to the ORIGINAL oracles, parity inputs in
  position; lawful in the original domains (`twoStagePackets_footprint_lawful`); inputs separated by stage and phase
  (`twoStagePackets_footprint_inputs`); T_i answers for the first stage and T_i answers reconciled to T_{i+2} for the
  translated second stage (`twoStagePackets_timestamps`).
* **The observable projection** (`TwoStageObservation`, `TwoStagePacketOutput.observe`): the first-stage outcome
  without its decoded inputs (results, captures, failure information, footprint), the handed stored state and
  presentation, the second-stage outcome likewise, and the composed footprint. It contains no oracle closure.
* **Determinism for fixed packets, without `hin`** (`twoStagePackets_det`, `twoStagePacketsOf_det`,
  `twoStagePackets_det_spec`): agreement of a second ORIGINAL oracle pair with the first execution's composed
  footprint gives the same observation. The first stage first (`stageRun_det`): the same branch and, when it hands
  on, the same assembled payload P, so the second execution hands on `handoff R D P hok o₂ ov₂` — the same state and
  presentation, its own adapters. At the handed state, agreement on the translated second-stage footprint transfers
  to logical agreement of the second pair's adapters through the reviewed provenance (`stageRun_footprint_agrees_self`
  at R′, `agreesEvents_of_underlying`), and `stageRun_det` applies at R′. A stopped first stage and every
  second-stage outcome are covered. The reviewed `hin` premise itself is DERIVED for packet-decoded inputs
  (`twoStagePackets_hin`).
* **Soundness** (`twoStagePackets_sound`): a successful composition's second target R″ satisfies
  `RealisesArcs R″ σ₀ (i + 4)`, and the handed state `RealisesArcs R′ σ₀ (i + 2)`, under the base hypotheses, the
  node-(7) period budgets and the schedule-scoped `CompCorrect` premises for the inputs each packet encodes; the
  node-(5) and node-(9) closures come from the gates the run passed (`allClosed_of_node7_ready`,
  `allClosed9_of_node11_ready`), R′'s realisation, presentation and adapter correctness from the reviewed
  `handed_actual`, and R″'s from the reviewed `targetState_realises` at index i+2. The second stage's generated
  contexts, their validity and coverage, its sites and its target domains are derived as well
  (`twoStagePackets_second_generated`).
* **Completion** (`twoStagePackets_complete_of_budgets`), kept separate: with structural packet requirements
  (`PacketCanonical` for both packets), the base hypotheses, adequate period budgets for nodes (5), (7), (9) and (11)
  at both stages and the schedule-scoped `CompCorrect` premises, the composition hands on and assembles R″ with
  `RealisesArcs R″ σ₀ (i + 4)` — through the reviewed `foldSites_complete_of_budgets`, `node9_closed_of_budgets`,
  `assemble_actual` and `handed_actual`.
* **Canonical packets reproduce the reviewed composition** (`twoStagePackets_toPacket`): the retained first-stage
  outcome, the reviewed composed footprint `twoStageChronological` and the interpreted second target of `twoStage`.

Not claimed: a third stage, arbitrary iteration or a second hand-off of R″; multi-level adapter translation; joint
caches or vectors; automatic budgets; executable extraction; residual elimination; Addendum 4; equality of the
retained adapter closures of two executions (`rotorAdapter R o R′` and `rotorAdapter R o₂ R′` need not agree off
the queried cells, and the observation does not contain them).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The first stage's hand-off -/

section HandoffResult
variable {R : StoredArcState} {D : List Cell} {α : Type}

/-- **The first stage's hand-off**: the reviewed `handoffOf` on a completed stage's assembly; nothing after a
packet-shape failure or a pipeline stop. -/
noncomputable def StageOutcome.handoffResult (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) : StageOutcome R D α → Option Handoff
  | .completed _ _ _ asm => (handoffOf R D o ov asm).result
  | .mismatch5 _ _ => none
  | .stopped7 _ => none
  | .mismatch7 _ _ _ => none
  | .mismatchW7 _ _ _ => none
  | .stopped8 _ => none
  | .mismatch9 _ _ _ => none
  | .stopped11 _ => none
  | .mismatch11 _ _ _ => none
  | .mismatchW11 _ _ _ => none

theorem StageOutcome.handoffResult_some_iff (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out : StageOutcome R D α) (h : Handoff) :
    out.handoffResult o ov = some h ↔
      ∃ (s : α) (c : Capture11) (res src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true),
        out = .completed s c res (.assembled src P hok) ∧ h = handoff R D P hok o ov := by
  constructor
  · intro hh
    cases out with
    | completed s c res asm =>
      obtain ⟨src, P, hok, hasm, rfl⟩ := (handoffOf_result_some_iff R D o ov asm h).mp hh
      exact ⟨s, c, res, src, P, hok, by rw [hasm], rfl⟩
    | mismatch5 _ _ => cases hh
    | stopped7 _ => cases hh
    | mismatch7 _ _ _ => cases hh
    | mismatchW7 _ _ _ => cases hh
    | stopped8 _ => cases hh
    | mismatch9 _ _ _ => cases hh
    | stopped11 _ => cases hh
    | mismatch11 _ _ _ => cases hh
    | mismatchW11 _ _ _ => cases hh
  · rintro ⟨s, c, res, src, P, hok, rfl, rfl⟩
    rfl

end HandoffResult

/-! ## The wrapper and its output -/

/-- **The output of the two-stage composition on two packets**: the first stage handed nothing on (its outcome is
retained and no second stage is started), or it handed on `h` and the second stage's outcome at the handed state is
retained with the lawfulness of its footprint for the handed record. -/
inductive TwoStagePacketOutput (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) where
  | stopped (first : StageOutcome R D (StageInputs R D o ov))
  | continued (first : StageOutcome R D (StageInputs R D o ov)) (h : Handoff)
      (second : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis))
      (lawful : ∀ ev ∈ second.footprint, ev.Lawful h.state)

section Wrapper
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The second stage on a first-stage outcome: a hand-off is consumed — the SECOND packet is run at its state,
presentation and adapters; otherwise nothing is started. -/
noncomputable def twoStagePacketsOf (first : StageOutcome R D (StageInputs R D o ov)) (pk2 : InputPacket) :
    TwoStagePacketOutput R D o ov :=
  match first.handoffResult o ov with
  | some h => .continued first h (stageRun h.state h.presentation h.rotor h.vis pk2)
      (stageRun_footprint_lawful h.state h.presentation h.rotor h.vis pk2)
  | none => .stopped first

/-- **The two-stage composition on two finite packets** S_i → S_{i+2} → S_{i+4}: the first packet's stage, its
hand-off, then the second packet's stage at the handed state. -/
noncomputable def twoStagePackets (pk1 pk2 : InputPacket) : TwoStagePacketOutput R D o ov :=
  twoStagePacketsOf R D o ov (stageRun R D o ov pk1) pk2

end Wrapper

section OutputProjections
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- The first-stage outcome, retained on every branch. -/
def TwoStagePacketOutput.first : TwoStagePacketOutput R D o ov → StageOutcome R D (StageInputs R D o ov)
  | .stopped f => f
  | .continued f _ _ _ => f

/-- **The composed footprint**: the first stage's, then the second stage's translated through the re-entry
adapters into the questions sent to the ORIGINAL oracles. -/
noncomputable def TwoStagePacketOutput.footprint : TwoStagePacketOutput R D o ov → List Event
  | .stopped f => f.footprint
  | .continued f h s hl => f.footprint ++ underlyingEvents R o ov h.state s.footprint hl

/-- The interpreted second target R″: only when both stages completed and assembled. -/
noncomputable def TwoStagePacketOutput.state : TwoStagePacketOutput R D o ov → Option StoredArcState
  | .stopped _ => none
  | .continued _ _ s _ => s.state

end OutputProjections

/-- **The observable projection of the composition**: the oracle-free first-stage outcome and composed footprint,
and on the handed branch the handed stored state and presentation and the oracle-free second-stage outcome. No
adapter closure is retained. -/
inductive TwoStageObservation (R : StoredArcState) (D : List Cell) where
  | stopped (first : StageOutcome R D Unit) (footprint : List Event)
  | continued (first : StageOutcome R D Unit) (state : StoredArcState) (presentation : List Cell)
      (second : StageOutcome state presentation Unit) (footprint : List Event)

section Observation
variable {R : StoredArcState} {D : List Cell}

/-- The composed footprint of an observation. -/
def TwoStageObservation.footprint : TwoStageObservation R D → List Event
  | .stopped _ fp => fp
  | .continued _ _ _ _ fp => fp

/-- The interpreted second target of an observation. -/
noncomputable def TwoStageObservation.state : TwoStageObservation R D → Option StoredArcState
  | .stopped _ _ => none
  | .continued _ _ _ s _ => s.state

/-- The first-stage outcome of an observation. -/
def TwoStageObservation.first : TwoStageObservation R D → StageOutcome R D Unit
  | .stopped f _ => f
  | .continued f _ _ _ _ => f

variable {o : {c : Cell // ¬ R.Material c} → Rotor} {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- The observation of an output: decoded inputs forgotten, adapter closures dropped, everything else kept. -/
noncomputable def TwoStagePacketOutput.observe : TwoStagePacketOutput R D o ov → TwoStageObservation R D
  | .stopped f => .stopped f.forget f.footprint
  | .continued f h s hl => .continued f.forget h.state h.presentation s.forget
      (f.footprint ++ underlyingEvents R o ov h.state s.footprint hl)

theorem TwoStagePacketOutput.observe_footprint (out : TwoStagePacketOutput R D o ov) :
    out.observe.footprint = out.footprint := by
  cases out <;> rfl

theorem TwoStagePacketOutput.observe_state (out : TwoStagePacketOutput R D o ov) : out.observe.state = out.state := by
  cases out with
  | stopped f => rfl
  | continued f h s hl => exact StageOutcome.state_forget s

theorem TwoStagePacketOutput.observe_first (out : TwoStagePacketOutput R D o ov) :
    out.observe.first = out.first.forget := by
  cases out <;> rfl

end Observation


/-! ## Basic facts of the wrapper -/

section WrapperFacts
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

theorem twoStagePacketsOf_none (first : StageOutcome R D (StageInputs R D o ov)) (pk2 : InputPacket)
    (h : first.handoffResult o ov = none) : twoStagePacketsOf R D o ov first pk2 = .stopped first := by
  unfold twoStagePacketsOf
  rw [h]

theorem twoStagePacketsOf_some (first : StageOutcome R D (StageInputs R D o ov)) (pk2 : InputPacket) (H : Handoff)
    (h : first.handoffResult o ov = some H) :
    twoStagePacketsOf R D o ov first pk2 =
      .continued first H (stageRun H.state H.presentation H.rotor H.vis pk2)
        (stageRun_footprint_lawful H.state H.presentation H.rotor H.vis pk2) := by
  unfold twoStagePacketsOf
  rw [h]

/-- **The first-stage outcome is retained on every branch**, a later second-stage failure included. -/
theorem twoStagePackets_first (pk1 pk2 : InputPacket) :
    (twoStagePackets R D o ov pk1 pk2).first = stageRun R D o ov pk1 := by
  unfold twoStagePackets
  cases h : (stageRun R D o ov pk1).handoffResult o ov with
  | none =>
    rw [twoStagePacketsOf_none R D o ov _ pk2 h]
    rfl
  | some H =>
    rw [twoStagePacketsOf_some R D o ov _ pk2 H h]
    rfl

/-- **A first stage that hands nothing on** — a packet-shape failure, a pipeline stop, or a completed stage whose
assembly is not `assembled` — is propagated: no second-stage run, the footprint is the first stage's. -/
theorem twoStagePackets_stopped (pk1 pk2 : InputPacket) (h : (stageRun R D o ov pk1).handoffResult o ov = none) :
    twoStagePackets R D o ov pk1 pk2 = .stopped (stageRun R D o ov pk1) ∧
    (twoStagePackets R D o ov pk1 pk2).footprint = (stageRun R D o ov pk1).footprint ∧
    (twoStagePackets R D o ov pk1 pk2).state = none := by
  unfold twoStagePackets
  rw [twoStagePacketsOf_none R D o ov _ pk2 h]
  exact ⟨rfl, rfl, rfl⟩

/-- **A first stage that hands on `H`**: the second stage decodes the SECOND packet at the handed state,
presentation and adapters; the composed footprint is the first stage's, then the second stage's translated through
the adapters into the questions sent to the ORIGINAL oracles. -/
theorem twoStagePackets_handed (pk1 pk2 : InputPacket) (H : Handoff)
    (h : (stageRun R D o ov pk1).handoffResult o ov = some H) :
    twoStagePackets R D o ov pk1 pk2 =
      .continued (stageRun R D o ov pk1) H (stageRun H.state H.presentation H.rotor H.vis pk2)
        (stageRun_footprint_lawful H.state H.presentation H.rotor H.vis pk2) ∧
    (twoStagePackets R D o ov pk1 pk2).footprint = (stageRun R D o ov pk1).footprint ++
      underlyingEvents R o ov H.state (stageRun H.state H.presentation H.rotor H.vis pk2).footprint
        (stageRun_footprint_lawful H.state H.presentation H.rotor H.vis pk2) ∧
    (twoStagePackets R D o ov pk1 pk2).state = (stageRun H.state H.presentation H.rotor H.vis pk2).state := by
  unfold twoStagePackets
  rw [twoStagePacketsOf_some R D o ov _ pk2 H h]
  exact ⟨rfl, rfl, rfl⟩

theorem twoStagePacketsOf_first_prefix (first : StageOutcome R D (StageInputs R D o ov)) (pk2 : InputPacket) :
    first.footprint <+: (twoStagePacketsOf R D o ov first pk2).footprint := by
  cases h : first.handoffResult o ov with
  | none =>
    rw [twoStagePacketsOf_none R D o ov first pk2 h]
    exact List.prefix_refl _
  | some H =>
    rw [twoStagePacketsOf_some R D o ov first pk2 H h]
    exact List.prefix_append _ _

/-- **Lawful access in the ORIGINAL domains** for the whole composed footprint. -/
theorem twoStagePackets_footprint_lawful (pk1 pk2 : InputPacket) :
    ∀ ev ∈ (twoStagePackets R D o ov pk1 pk2).footprint, ev.Lawful R := by
  intro ev hev
  unfold twoStagePackets at hev
  cases h : (stageRun R D o ov pk1).handoffResult o ov with
  | none =>
    rw [twoStagePacketsOf_none R D o ov _ pk2 h] at hev
    exact stageRun_footprint_lawful R D o ov pk1 ev hev
  | some H =>
    rw [twoStagePacketsOf_some R D o ov _ pk2 H h] at hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact stageRun_footprint_lawful R D o ov pk1 ev h1
    · exact underlyingEvents_lawful R o ov H.state _ _ ev h2

end WrapperFacts

/-! ## Determinism of the two-stage wrapper for fixed packets, without `hin` -/

section TwoDet
variable {R : StoredArcState} {D : List Cell} {α : Type}

theorem StageOutcome.forget_eq_completed {out : StageOutcome R D α} {c : Capture11} {res : Node11Result}
    {asm : TargetOutput R D} (h : out.forget = .completed () c res asm) : ∃ s, out = .completed s c res asm := by
  cases out with
  | completed s c' res' asm' =>
    cases h
    exact ⟨s, rfl⟩
  | mismatch5 _ _ => cases h
  | stopped7 _ => cases h
  | mismatch7 _ _ _ => cases h
  | mismatchW7 _ _ _ => cases h
  | stopped8 _ => cases h
  | mismatch9 _ _ _ => cases h
  | stopped11 _ => cases h
  | mismatch11 _ _ _ => cases h
  | mismatchW11 _ _ _ => cases h

theorem StageOutcome.handoffResult_none_of_forget {β : Type} (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (out₁ : StageOutcome R D α) (out₂ : StageOutcome R D β)
    (hf : out₂.forget = out₁.forget) (h : out₁.handoffResult o ov = none) : out₂.handoffResult o₂ ov₂ = none := by
  cases h2 : out₂.handoffResult o₂ ov₂ with
  | none => rfl
  | some H =>
    obtain ⟨s, c, res, src, P, hok, rfl, _⟩ := (StageOutcome.handoffResult_some_iff o₂ ov₂ out₂ H).mp h2
    obtain ⟨s₁, rfl⟩ := StageOutcome.forget_eq_completed hf.symm
    cases h

end TwoDet

section TwoDetMain
variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)

theorem twoStagePacketsOf_det (first₁ : StageOutcome R D (StageInputs R D o ov))
    (first₂ : StageOutcome R D (StageInputs R D o₂ ov₂)) (hf : first₂.forget = first₁.forget) (pk2 : InputPacket)
    (hu : ∀ q, Event.query q ∈ (twoStagePacketsOf R D o ov first₁ pk2).footprint → q.AgreesWith R o₂ ov₂) :
    (twoStagePacketsOf R D o₂ ov₂ first₂ pk2).observe = (twoStagePacketsOf R D o ov first₁ pk2).observe := by
  cases h1 : first₁.handoffResult o ov with
  | none =>
    have h2 := StageOutcome.handoffResult_none_of_forget o o₂ ov ov₂ first₁ first₂ hf h1
    rw [twoStagePacketsOf_none R D o₂ ov₂ first₂ pk2 h2, twoStagePacketsOf_none R D o ov first₁ pk2 h1]
    show TwoStageObservation.stopped first₂.forget first₂.footprint = TwoStageObservation.stopped first₁.forget first₁.footprint
    rw [← StageOutcome.footprint_forget first₂, hf, StageOutcome.footprint_forget]
  | some H =>
    obtain ⟨s₁, c, res, src, P, hok, rfl, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov first₁ H).mp h1
    obtain ⟨s₂, rfl⟩ := StageOutcome.forget_eq_completed hf
    have h2 : (StageOutcome.completed s₂ c res (.assembled src P hok) : StageOutcome R D (StageInputs R D o₂ ov₂)).handoffResult
        o₂ ov₂ = some (handoff R D P hok o₂ ov₂) := rfl
    rw [twoStagePacketsOf_some R D o₂ ov₂ _ pk2 _ h2]
    rw [twoStagePacketsOf_some R D o ov _ pk2 _ h1] at hu ⊢
    have hu2 : ∀ q, Event.query q ∈ underlyingEvents R o ov (targetState R D P hok)
        (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
          (visAdapter R ov (targetState R D P hok)) pk2).footprint
        (stageRun_footprint_lawful _ _ _ _ pk2) → q.AgreesWith R o₂ ov₂ :=
      fun q hq => hu q (List.mem_append_right _ hq)
    have hlog := agreesEvents_of_underlying R o ov (targetState R D P hok) o₂ ov₂ _ _
      (stageRun_footprint_agrees_self (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
        (visAdapter R ov (targetState R D P hok)) pk2) hu2
    have hdet2 := stageRun_det (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
      (rotorAdapter R o₂ (targetState R D P hok)) (visAdapter R ov (targetState R D P hok))
      (visAdapter R ov₂ (targetState R D P hok)) pk2 hlog
    have hF : (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o₂ (targetState R D P hok))
        (visAdapter R ov₂ (targetState R D P hok)) pk2).footprint =
        (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
          (visAdapter R ov (targetState R D P hok)) pk2).footprint := by
      rw [← StageOutcome.footprint_forget, hdet2, StageOutcome.footprint_forget]
    have hund : underlyingEvents R o₂ ov₂ (targetState R D P hok)
        (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o₂ (targetState R D P hok))
          (visAdapter R ov₂ (targetState R D P hok)) pk2).footprint (stageRun_footprint_lawful _ _ _ _ pk2) =
        underlyingEvents R o ov (targetState R D P hok)
          (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
            (visAdapter R ov (targetState R D P hok)) pk2).footprint (stageRun_footprint_lawful _ _ _ _ pk2) :=
      (underlyingEvents_congr R o₂ ov₂ _ _ _ hF _ _).trans (underlyingEvents_det R o ov _ o₂ ov₂ _ _ hu2)
    show TwoStageObservation.continued (StageOutcome.completed s₂ c res (.assembled src P hok)).forget
        (targetState R D P hok) (nextPresentation P)
        (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o₂ (targetState R D P hok))
          (visAdapter R ov₂ (targetState R D P hok)) pk2).forget
        ((StageOutcome.completed s₂ c res (.assembled src P hok)).footprint ++
          underlyingEvents R o₂ ov₂ (targetState R D P hok)
            (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o₂ (targetState R D P hok))
              (visAdapter R ov₂ (targetState R D P hok)) pk2).footprint (stageRun_footprint_lawful _ _ _ _ pk2)) =
      TwoStageObservation.continued (StageOutcome.completed s₁ c res (.assembled src P hok)).forget
        (targetState R D P hok) (nextPresentation P)
        (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
          (visAdapter R ov (targetState R D P hok)) pk2).forget
        ((StageOutcome.completed s₁ c res (.assembled src P hok)).footprint ++
          underlyingEvents R o ov (targetState R D P hok)
            (stageRun (targetState R D P hok) (nextPresentation P) (rotorAdapter R o (targetState R D P hok))
              (visAdapter R ov (targetState R D P hok)) pk2).footprint (stageRun_footprint_lawful _ _ _ _ pk2))
    rw [hdet2, hund]
    rfl

/-- **Two-stage determinism for fixed packets, without `hin`**: the same two packets and a second ORIGINAL oracle
pair agreeing with the FIRST execution's composed footprint — the first stage's questions and the translated
(underlying) questions of the second stage — give the same observation: the same first-stage outcome (results,
captures, failure information, footprint), the same handed state and presentation when the first stage hands
on, the same second-stage outcome, and the same composed footprint. Each execution decodes its second packet
independently at its own handed adapters; no equality of retained adapter closures is required or claimed, and
no agreement at unqueried cells. -/
theorem twoStagePackets_det (pk1 pk2 : InputPacket)
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂) :
    (twoStagePackets R D o₂ ov₂ pk1 pk2).observe = (twoStagePackets R D o ov pk1 pk2).observe := by
  have hu1 : ∀ q, Event.query q ∈ (stageRun R D o ov pk1).footprint → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q ((twoStagePacketsOf_first_prefix R D o ov _ pk2).subset hq)
  exact twoStagePacketsOf_det R D o o₂ ov ov₂ _ _ (stageRun_det R D o o₂ ov ov₂ pk1 hu1) pk2 hu

theorem twoStagePackets_det_spec (pk1 pk2 : InputPacket)
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂) :
    (twoStagePackets R D o₂ ov₂ pk1 pk2).footprint = (twoStagePackets R D o ov pk1 pk2).footprint ∧
    (twoStagePackets R D o₂ ov₂ pk1 pk2).state = (twoStagePackets R D o ov pk1 pk2).state ∧
    (twoStagePackets R D o₂ ov₂ pk1 pk2).first.forget = (twoStagePackets R D o ov pk1 pk2).first.forget := by
  have h := twoStagePackets_det R D o o₂ ov ov₂ pk1 pk2 hu
  refine ⟨?_, ?_, ?_⟩
  · rw [← TwoStagePacketOutput.observe_footprint, h, TwoStagePacketOutput.observe_footprint]
  · rw [← TwoStagePacketOutput.observe_state, h, TwoStagePacketOutput.observe_state]
  · rw [← TwoStagePacketOutput.observe_first, h, TwoStagePacketOutput.observe_first]

end TwoDetMain


/-! ## The reviewed `hin`, derived for fixed packets -/

section Hin
variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **The reviewed `hin`, derived — not assumed — for fixed packets.** If the first execution's first stage completes
with an assembled payload `P` and its second stage decodes `s₂` from the second packet at the hand-off, then, under
agreement with the FIRST execution's composed footprint only: the second execution's first stage hands on the
hand-off of the same payload `handoff R D P hok o₂ ov₂`, and its second stage — decoding the SAME second packet
independently at its own adapters — decodes exactly the reviewed explicit transport of `s₂`, in the very form of the
`hin` premise of `twoStage_det_composed` (agreement transferred through `stage2_logical_agrees`). -/
theorem twoStagePackets_hin (pk1 pk2 : InputPacket) (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result)
    (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h1 : stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok))
    (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
      (handoff R D P hok o ov).vis)
    (hs₂ : (stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
      (handoff R D P hok o ov).vis pk2).decoded = some s₂)
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂) :
    (stageRun R D o₂ ov₂ pk1).handoffResult o₂ ov₂ = some (handoff R D P hok o₂ ov₂) ∧
    ∃ hu2 : (∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state s₂.chronological
        s₂.chronological_lawful → q.AgreesWith R o₂ ov₂),
      (stageRun (handoff R D P hok o₂ ov₂).state (handoff R D P hok o₂ ov₂).presentation (handoff R D P hok o₂ ov₂).rotor
        (handoff R D P hok o₂ ov₂).vis pk2).decoded =
      some (s₂.transportAlong (rotorAdapter R o₂ (handoff R D P hok o ov).state)
        (visAdapter R ov₂ (handoff R D P hok o ov).state) (stage2_logical_agrees R o ov s₂ o₂ ov₂ hu2)) := by
  have hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) := by
    rw [h1]
    rfl
  obtain ⟨_, hfp, _⟩ := twoStagePackets_handed R D o ov pk1 pk2 _ hH
  have hu1 : ∀ q, Event.query q ∈ (stageRun R D o ov pk1).footprint → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (by rw [hfp]; exact List.mem_append_left _ hq)
  have hf := stageRun_det R D o o₂ ov ov₂ pk1 hu1
  rw [h1] at hf
  obtain ⟨s₁', hs₁'⟩ := StageOutcome.forget_eq_completed hf
  have hH2 : (stageRun R D o₂ ov₂ pk1).handoffResult o₂ ov₂ = some (handoff R D P hok o₂ ov₂) := by
    rw [hs₁']
    rfl
  refine ⟨hH2, ?_⟩
  obtain ⟨_, _, _, _, hF⟩ := stageRun_decoded_spec _ _ _ _ pk2 s₂ hs₂
  have hu2' : ∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state
      (stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
        (handoff R D P hok o ov).vis pk2).footprint (stageRun_footprint_lawful _ _ _ _ pk2) → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (by rw [hfp]; exact List.mem_append_right _ hq)
  have hu2 : ∀ q, Event.query q ∈ underlyingEvents R o ov (handoff R D P hok o ov).state s₂.chronological
      s₂.chronological_lawful → q.AgreesWith R o₂ ov₂ := by
    intro q hq
    apply hu2' q
    rw [underlyingEvents_congr R o ov _ _ _ hF (stageRun_footprint_lawful _ _ _ _ pk2) s₂.chronological_lawful]
    exact hq
  exact ⟨hu2, stageRun_det_inputs _ _ _ _ _ _ pk2 s₂ hs₂ (stage2_logical_agrees R o ov s₂ o₂ ov₂ hu2)⟩

end Hin


/-! ## Closure derived from the gates a run passed -/

section GateClosure
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- A ready node-(7) preparation comes from a replayed node-(6) output, which exists only when every node-(5)
receipt closed: the node-(5) closure is a consequence of the gate, not a premise. -/
theorem allClosed_of_node7_ready (b : Fin (siteListOf R D).length → Nat) (h : (node7Prepare R D o b).isReady = true) :
    AllClosed (foldSites R o (siteListOf R D) b) := by
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    obtain ⟨h6, _, _⟩ := (node7Prepare_ready_iff R D o b l rs r ctxs).mp hp
    by_cases hc : (reconstructGamma R D).outcome = .closed
    · by_cases hall : AllClosed (foldSites R o (siteListOf R D) b)
      · exact hall
      · rw [node6_of_closed_incomplete R D o b hc hall] at h6
        cases h6
    · rw [node6_of_not_closed R D o b hc] at h6
      cases h6
  | prefixIncomplete _ =>
    rw [hp] at h
    cases h
  | companionIncomplete _ =>
    rw [hp] at h
    cases h
  | replayIncomplete _ _ _ =>
    rw [hp] at h
    cases h

theorem node10Prepare_of_table (out9 src9 : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt) (dom : List Cell)
    (tbl : VisTable) (tr : List Query) (h : node10 R D ov out9 = .table (.ready src9 r rs9) dom tbl tr) :
    node10Prepare out9 = .ready src9 r rs9 := by
  cases hp : node10Prepare out9 with
  | ready s r' rs' =>
    rw [node10_ready R D ov out9 s r' rs' hp] at h
    cases h
    rfl
  | skipped s =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl), hp] at h
    cases h
  | fossilIncomplete s =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl), hp] at h
    cases h
  | payloadMissing s =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl), hp] at h
    cases h

/-- A ready node-(11) preparation comes from a ready node-(10) table, which exists only when the node-(9) output
was traced and every fossil receipt closed: the node-(9) closure is a consequence of the gate. -/
theorem allClosed9_of_node11_ready (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (h : (node11Prepare R D (node10Run R D o b ov b7 w b9)).isReady = true) :
    AllClosed (node9Run R D o b ov b7 w b9).receipts := by
  cases hp : node11Prepare R D (node10Run R D o b ov b7 w b9) with
  | notReady s =>
    rw [hp] at h
    cases h
  | ready src r rs9 dom ctxs =>
    obtain ⟨_, ⟨src9, dom10, tbl, tr, h10⟩, _, _⟩ := (node11Prepare_ready_iff R D _ src r rs9 dom ctxs).mp hp
    have hp10 := node10Prepare_of_table R D ov (node9Run R D o b ov b7 w b9) src9 r rs9 dom10 tbl tr h10
    obtain ⟨_, src8, h9, hall, _⟩ := (node10Prepare_ready_iff _ src9 r rs9).mp hp10
    rw [h9]
    exact hall

end GateClosure

section OutcomeHandoff
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- The canonical outcome hands on exactly what the reviewed `handoffOf` hands on. -/
theorem StageInputs.outcome_handoffResult (s : StageInputs R D o ov) :
    s.outcome.handoffResult o ov = s.handoffOutput.result := by
  unfold StageInputs.outcome
  cases h7 : (node7Prepare R D o s.b).isReady
  · show none = (handoffOf R D o ov (assemble R D s.run)).result
    rw [show s.run = _ from node11RunOf_of_not_ready R D o ov s.b s.b7 s.w h7 s.b9 s.b11 s.w11]
    rfl
  · cases h8 : (node8Of R D o s.b ov s.b7 s.w).isComplete
    · show none = (handoffOf R D o ov (assemble R D s.run)).result
      rw [show s.run = _ from node11RunOf_of_not_complete R D o ov s.b s.b7 s.w h8 s.b9 s.b11 s.w11]
      rfl
    · cases h11 : (node11Prepare R D s.run10).isReady
      · show none = (handoffOf R D o ov (assemble R D s.run)).result
        rw [show s.run = _ from node11RunOf_of_not_ready11 R D o ov s.b s.b7 s.w s.b9 h11 s.b11 s.w11]
        rfl
      · rfl

theorem StageInputs.outcome_state (s : StageInputs R D o ov) : s.outcome.state = s.assembled.state := by
  unfold StageInputs.outcome
  cases h7 : (node7Prepare R D o s.b).isReady
  · show none = (assemble R D s.run).state
    rw [show s.run = _ from node11RunOf_of_not_ready R D o ov s.b s.b7 s.w h7 s.b9 s.b11 s.w11]
    rfl
  · cases h8 : (node8Of R D o s.b ov s.b7 s.w).isComplete
    · show none = (assemble R D s.run).state
      rw [show s.run = _ from node11RunOf_of_not_complete R D o ov s.b s.b7 s.w h8 s.b9 s.b11 s.w11]
      rfl
    · cases h11 : (node11Prepare R D s.run10).isReady
      · show none = (assemble R D s.run).state
        rw [show s.run = _ from node11RunOf_of_not_ready11 R D o ov s.b s.b7 s.w s.b9 h11 s.b11 s.w11]
        rfl
      · rfl

end OutcomeHandoff


/-! ## Actual-history soundness of a successful two-stage packet run -/

section Sound
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Soundness of a successful composition on two packets**: whenever the two-stage packet run ends with an
interpreted second target R″, the handed state R′ realises T_{i+2} and R″ realises T_{i+4} — at the ORIGINAL σ₀,
with the ORIGINAL visited history and the absolute indices. Premises: the base hypotheses; for the inputs each
packet encodes, the node-(7) period budgets (T_i, resp. T_{i+2}) and the schedule-scoped `CompCorrect` premises of
both vectors (index i, resp. i+2). No node-(11) budget, no node-(5)/(9) closure (derived from the gates the run
passed), no structural packet premise (success implies the packets are canonical), no R′ correctness, no context
validity, no domain coverage. Derived through the reviewed `handed_actual` (R′'s realisation, its presentation,
adapter correctness, oddness of i+2) and the reviewed `targetState_realises` at index i+2. -/
theorem twoStagePackets_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk1 pk2 : InputPacket)
    (hbudget : ∀ s : StageInputs R D o ov, pk1 = s.toPacket →
      ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hw : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule7 s.w)
    (hw11 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule11 s.w11)
    (hbudget' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket →
        ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hw' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket → CompCorrect σ₀ hb (i + 2) s.schedule7 s.w)
    (hw11' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket → CompCorrect σ₀ hb (i + 2) s.schedule11 s.w11)
    (R'' : StoredArcState) (hR'' : (twoStagePackets R D o ov pk1 pk2).state = some R'') :
    ∃ h : Handoff, (stageRun R D o ov pk1).handoffResult o ov = some h ∧ RealisesArcs h.state σ₀ (i + 2) ∧
      RealisesArcs R'' σ₀ (i + 4) := by
  cases hH : (stageRun R D o ov pk1).handoffResult o ov with
  | none =>
    rw [(twoStagePackets_stopped R D o ov pk1 pk2 hH).2.2] at hR''
    cases hR''
  | some H =>
    refine ⟨H, rfl, ?_⟩
    obtain ⟨s₁, c, res, src, P, hok, h1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
    obtain ⟨hpk1, _, _, hasm1, hr7, _, hr11⟩ := stageRun_completed_inv R D o ov pk1 s₁ c res _ h1
    have hall : AllClosed (foldSites R o (siteListOf R D) s₁.b) := allClosed_of_node7_ready R D o s₁.b hr7
    have hall9 : AllClosed s₁.run9.receipts := allClosed9_of_node11_ready R D o ov s₁.b s₁.b7 s₁.w s₁.b9 hr11
    have hHo : s₁.handoffOutput.result = some (handoff R D P hok o ov) := by
      unfold StageInputs.handoffOutput
      rw [← hasm1]
      rfl
    obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov s₁ hall (hw s₁ hpk1)
      (hbudget s₁ hpk1) hall9 (hw11 s₁ hpk1) _ hHo
    refine ⟨hreal, ?_⟩
    rw [(twoStagePackets_handed R D o ov pk1 pk2 _ hH).2.2] at hR''
    generalize hout2 : stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
      (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis pk2 = out2 at hR''
    cases out2 with
    | completed s₂ c₂ res₂ asm₂ =>
      obtain ⟨hpk2, _, _, hasm2, hr7', _, hr11'⟩ := stageRun_completed_inv _ _ _ _ pk2 s₂ c₂ res₂ asm₂ hout2
      have hst : s₂.assembled.state = some R'' := by
        rw [← hasm2]
        exact hR''
      obtain ⟨P2, hok2, hpay, _, rfl⟩ := (assemble_state_some_iff _ _ s₂.run R'').mp hst
      have hall' := allClosed_of_node7_ready _ _ _ s₂.b hr7'
      have hall9' := allClosed9_of_node11_ready _ _ _ _ s₂.b s₂.b7 s₂.w s₂.b9 hr11'
      exact targetState_realises hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall' s₂.b7 s₂.w
        (hw' _ hH s₂ hpk2) (hbudget' _ hH s₂ hpk2) s₂.b9 hall9' s₂.b11 s₂.w11 (hw11' _ hH s₂ hpk2) P2 hpay hok2
    | mismatch5 _ _ => cases hR''
    | stopped7 _ => cases hR''
    | mismatch7 _ _ _ => cases hR''
    | mismatchW7 _ _ _ => cases hR''
    | stopped8 _ => cases hR''
    | mismatch9 _ _ _ => cases hR''
    | stopped11 _ => cases hR''
    | mismatch11 _ _ _ => cases hR''
    | mismatchW11 _ _ _ => cases hR''

end Sound


/-! ## Sufficient conditions for completion -/

section Complete
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Conditional completion on two packets** — kept separate from soundness. Premises, by kind:
*structural* — the first packet is canonical at (R, D, o, ov) and the second packet is canonical at whatever
hand-off the first stage produces (`PacketCanonical`: every list has the length of its generated domain; no
semantic content); *base* — the hypotheses at index i; *adequate period budgets*, for the inputs each packet
encodes — node (5) at T_{i+2} and T_{i+4}, node (7) at T_i and T_{i+2}, node (9) at T_{i+3} and T_{i+5}, node (11) at
T_i and T_{i+2}; *schedule-scoped vector correctness* — `CompCorrect` of both vectors on their own generated schedules
at index i and i+2. Conclusion: the first stage completes and hands on the hand-off of its assembled payload, the
second stage completes and assembles R″, R′ realises T_{i+2} and `RealisesArcs R″ σ₀ (i + 4)`. Closure of nodes (5)
and (9) at both stages is discharged through the reviewed `foldSites_complete_of_budgets` and
`node9_closed_of_budgets`; completion of each stage through the reviewed `assemble_actual`; R′'s realisation,
presentation and adapter correctness through the reviewed hand-off results — none is a premise. -/
theorem twoStagePackets_complete_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk1 pk2 : InputPacket)
    (hshape1 : PacketCanonical R D o ov pk1)
    (hshape2 : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      PacketCanonical h.state h.presentation h.rotor h.vis pk2)
    (hbud5 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → ∀ (k : Nat) (hk : k < (siteListOf R D).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) ⟨((siteListOf R D)[k]'hk).1, ((siteListOf R D)[k]'hk).2⟩,
        L.length ≤ s.b ⟨k, hk⟩)
    (hbudget : ∀ s : StageInputs R D o ov, pk1 = s.toPacket →
      ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hbud9 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → ∀ (k : Nat) (hk : k < s.sites9.length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) ⟨(s.sites9[k]'hk).1, (s.sites9[k]'hk).2⟩, L.length ≤ s.b9 ⟨k, hk⟩)
    (hbudget11 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket →
      ∀ x ∈ s.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hw : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule7 s.w)
    (hw11 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule11 s.w11)
    (hbud5' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket →
        ∀ (k : Nat) (hk : k < (siteListOf h.state h.presentation).length),
          ∃ L : CurvePeriod (tiling (lapIter (i + 4) σ₀))
            ⟨((siteListOf h.state h.presentation)[k]'hk).1, ((siteListOf h.state h.presentation)[k]'hk).2⟩,
            L.length ≤ s.b ⟨k, hk⟩)
    (hbudget' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket →
        ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hbud9' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket →
        ∀ (k : Nat) (hk : k < s.sites9.length),
          ∃ L : CurvePeriod (tiling (lapIter (i + 5) σ₀)) ⟨(s.sites9[k]'hk).1, (s.sites9[k]'hk).2⟩, L.length ≤ s.b9 ⟨k, hk⟩)
    (hbudget11' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket →
        ∀ x ∈ s.items11, ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hw' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket → CompCorrect σ₀ hb (i + 2) s.schedule7 s.w)
    (hw11' : ∀ h, (stageRun R D o ov pk1).handoffResult o ov = some h →
      ∀ s : StageInputs h.state h.presentation h.rotor h.vis, pk2 = s.toPacket → CompCorrect σ₀ hb (i + 2) s.schedule11 s.w11) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true) (P2 : TargetPayload)
      (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) ∧
      (twoStagePackets R D o ov pk1 pk2).state =
        some (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) ∧
      RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
      RealisesArcs (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) σ₀ (i + 4) := by
  obtain ⟨s₁, hpk1⟩ := hshape1
  have hall : AllClosed (foldSites R o (siteListOf R D) s₁.b) :=
    foldSites_complete_of_budgets hR hb hD o ho s₁.b (hbud5 s₁ hpk1)
  have hall9 : AllClosed s₁.run9.receipts :=
    node9_closed_of_budgets hR hb hi hρ hD o ho ov hov s₁.b hall s₁.b7 s₁.w (hw s₁ hpk1) (hbudget s₁ hpk1) s₁.b9
      (hbud9 s₁ hpk1)
  obtain ⟨P, hok, _, hasm, hreal⟩ := assemble_actual hR hb hi hρ hD o ho ov hov s₁.b hall s₁.b7 s₁.w (hw s₁ hpk1)
    (hbudget s₁ hpk1) s₁.b9 hall9 s₁.b11 s₁.w11 (hw11 s₁ hpk1) (hbudget11 s₁ hpk1)
  have hasm' : s₁.assembled = .assembled s₁.run P hok := hasm
  have hrun1 : stageRun R D o ov pk1 = s₁.outcome := by
    rw [hpk1]
    exact stageRun_toPacket s₁
  have hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) := by
    rw [hrun1, s₁.outcome_handoffResult]
    unfold StageInputs.handoffOutput
    rw [hasm']
    rfl
  have hHo : s₁.handoffOutput.result = some (handoff R D P hok o ov) := by
    rw [← s₁.outcome_handoffResult, ← hrun1]
    exact hH
  obtain ⟨_, hreal', hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov s₁ hall (hw s₁ hpk1)
    (hbudget s₁ hpk1) hall9 (hw11 s₁ hpk1) _ hHo
  obtain ⟨s₂, hpk2⟩ := hshape2 _ hH
  have hall' : AllClosed (foldSites (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor
      (siteListOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation) s₂.b) :=
    foldSites_complete_of_budgets hreal' hb hpres _ hrot s₂.b (hbud5' _ hH s₂ hpk2)
  have hall9' : AllClosed s₂.run9.receipts :=
    node9_closed_of_budgets hreal' hb hodd hρ hpres _ hrot _ hvis s₂.b hall' s₂.b7 s₂.w (hw' _ hH s₂ hpk2)
      (hbudget' _ hH s₂ hpk2) s₂.b9 (hbud9' _ hH s₂ hpk2)
  obtain ⟨P2, hok2, _, hasm2, hreal2⟩ := assemble_actual hreal' hb hodd hρ hpres _ hrot _ hvis s₂.b hall' s₂.b7 s₂.w
    (hw' _ hH s₂ hpk2) (hbudget' _ hH s₂ hpk2) s₂.b9 hall9' s₂.b11 s₂.w11 (hw11' _ hH s₂ hpk2) (hbudget11' _ hH s₂ hpk2)
  have hasm2' : s₂.assembled = .assembled s₂.run P2 hok2 := hasm2
  refine ⟨P, hok, P2, hok2, hH, ?_, hreal', hreal2⟩
  rw [(twoStagePackets_handed R D o ov pk1 pk2 _ hH).2.2, hpk2, stageRun_toPacket s₂, s₂.outcome_state, hasm2']
  rfl

end Complete

/-! ## Canonical packets reproduce the reviewed two-stage composition -/

section CanonicalTwo
variable {R : StoredArcState} {D : List Cell} (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **Canonical packets reproduce the reviewed composition**: for supplied first-stage data `s₁` and the reviewed
handed inputs `in2`, when the second packet is the canonical packet of `in2` at the hand-off the first stage
actually produces, the two-stage packet run retains `s₁`'s reviewed outcome, has the reviewed composed footprint
`twoStageChronological`, and has the reviewed composition's interpreted second target — on every branch. -/
theorem twoStagePackets_toPacket (s₁ : StageInputs R D o ov) (in2 : HandedInputs) (pk2 : InputPacket)
    (h2 : ∀ h, s₁.handoffOutput.result = some h → pk2 = (in2 h).toPacket) :
    (twoStagePackets R D o ov s₁.toPacket pk2).first = s₁.outcome ∧
    (twoStagePackets R D o ov s₁.toPacket pk2).footprint = twoStageChronological R D o ov s₁ in2 ∧
    (twoStagePackets R D o ov s₁.toPacket pk2).state = (twoStage R D o ov s₁ in2).state := by
  have hrun1 : stageRun R D o ov s₁.toPacket = s₁.outcome := stageRun_toPacket s₁
  refine ⟨by rw [twoStagePackets_first, hrun1], ?_⟩
  cases hasm : s₁.assembled with
  | assembled src P hok =>
    have hHo : s₁.handoffOutput.result = some (handoff R D P hok o ov) := by
      unfold StageInputs.handoffOutput
      rw [hasm]
      rfl
    have hH : (stageRun R D o ov s₁.toPacket).handoffResult o ov = some (handoff R D P hok o ov) := by
      rw [hrun1, s₁.outcome_handoffResult]
      exact hHo
    obtain ⟨_, hfp, hst⟩ := twoStagePackets_handed R D o ov s₁.toPacket pk2 _ hH
    have hpk2 := h2 _ hHo
    have hrun2 : stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
        (handoff R D P hok o ov).vis pk2 = (in2 (handoff R D P hok o ov)).outcome := by
      rw [hpk2]
      exact stageRun_toPacket _
    obtain ⟨hdisp, htwo⟩ := twoStage_of_assembled o ov s₁ in2 src P hok hasm
    refine ⟨?_, ?_⟩
    · rw [hfp, twoStageChronological_handed o ov s₁ in2 src P hok hasm, hrun1, s₁.outcome_footprint]
      congr 1
      exact underlyingEvents_congr R o ov _ _ _ (by rw [hrun2]; exact (in2 (handoff R D P hok o ov)).outcome_footprint) _ _
    · rw [hst, hrun2, (in2 (handoff R D P hok o ov)).outcome_state, htwo]
      rfl
  | noPayload src =>
    have hH : (stageRun R D o ov s₁.toPacket).handoffResult o ov = none := by
      rw [hrun1, s₁.outcome_handoffResult]
      unfold StageInputs.handoffOutput
      rw [hasm]
      rfl
    obtain ⟨_, hfp, hst⟩ := twoStagePackets_stopped R D o ov s₁.toPacket pk2 hH
    refine ⟨?_, ?_⟩
    · rw [hfp, hrun1, s₁.outcome_footprint, twoStageChronological_stopped o ov s₁ in2 (by rw [hasm]; rfl)]
    · rw [hst, (twoStage_stopped_of o ov s₁ in2 (by rw [hasm]; rfl)).2]
  | malformed src P =>
    have hH : (stageRun R D o ov s₁.toPacket).handoffResult o ov = none := by
      rw [hrun1, s₁.outcome_handoffResult]
      unfold StageInputs.handoffOutput
      rw [hasm]
      rfl
    obtain ⟨_, hfp, hst⟩ := twoStagePackets_stopped R D o ov s₁.toPacket pk2 hH
    refine ⟨?_, ?_⟩
    · rw [hfp, hrun1, s₁.outcome_footprint, twoStageChronological_stopped o ov s₁ in2 (by rw [hasm]; rfl)]
    · rw [hst, (twoStage_stopped_of o ov s₁ in2 (by rw [hasm]; rfl)).2]
  | incomplete src P mN mPi =>
    have hH : (stageRun R D o ov s₁.toPacket).handoffResult o ov = none := by
      rw [hrun1, s₁.outcome_handoffResult]
      unfold StageInputs.handoffOutput
      rw [hasm]
      rfl
    obtain ⟨_, hfp, hst⟩ := twoStagePackets_stopped R D o ov s₁.toPacket pk2 hH
    refine ⟨?_, ?_⟩
    · rw [hfp, hrun1, s₁.outcome_footprint, twoStageChronological_stopped o ov s₁ in2 (by rw [hasm]; rfl)]
    · rw [hst, (twoStage_stopped_of o ov s₁ in2 (by rw [hasm]; rfl)).2]

end CanonicalTwo


/-! ## The second stage's generated data, derived at the absolute index i+2 -/

section SecondGenerated
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **The second stage's generated data on two packets, derived**: whatever hand-off H the first stage produces,
if the second packet decodes `s₂` there, then R′ = H.state realises T_{i+2}, H.presentation presents it, the adapters
are correct at T_{i+2}; the second stage's node-(7) items are valid at i+2 and cover every node-(7) cell at i+2; with
the second stage's own node-(7) vector correct and node-(7) budgets adequate (at i+2), its node-(9) sites are sound
and complete at i+5, its visitedness domain is exactly dom(N) at i+4, its node-(11) items are valid at i+2, cover
every node-(11) cell at i+2, and its target list is exactly Π at i+4. None of these is a premise: they come from the
reviewed node results at the shifted index, with R′'s facts from `handed_actual` and the closures from the gates the
run passed. -/
theorem twoStagePackets_second_generated (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk1 pk2 : InputPacket)
    (hbudget : ∀ s : StageInputs R D o ov, pk1 = s.toPacket →
      ∀ x ∈ s.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hw : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule7 s.w)
    (hw11 : ∀ s : StageInputs R D o ov, pk1 = s.toPacket → CompCorrect σ₀ hb i s.schedule11 s.w11)
    (H : Handoff) (hH : (stageRun R D o ov pk1).handoffResult o ov = some H)
    (s₂ : StageInputs H.state H.presentation H.rotor H.vis)
    (hs₂ : (stageRun H.state H.presentation H.rotor H.vis pk2).decoded = some s₂)
    (hw' : CompCorrect σ₀ hb (i + 2) s₂.schedule7 s₂.w)
    (hbudget' : ∀ x ∈ s₂.items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise H.state H.rotor x.1.start), L.length ≤ x.2) :
    RealisesArcs H.state σ₀ (i + 2) ∧ PresentsOld H.state H.presentation ∧
    RotorOracleCorrect σ₀ hb (i + 2) H.state H.rotor ∧ VisOracleCorrect σ₀ hb (i + 2) H.state.erase H.vis ∧
    (∀ x ∈ s₂.items7, ValidContext σ₀ (i + 2) x.1) ∧
    (∀ y, Node7Domain σ₀ (i + 2) y → ∃ ctx ∈ node7ContextsOf H.state H.presentation H.rotor s₂.b, ctx.cell = y) ∧
    SitesSound σ₀ (i + 5) s₂.sites9 ∧ SitesComplete σ₀ (i + 5) s₂.sites9 ∧
    (∀ u, u ∈ s₂.run10.domain ↔ NDomain σ₀ (i + 4) u) ∧
    (∀ x ∈ s₂.items11, ValidContext σ₀ (i + 2) x.1) ∧
    (∀ z, Node11Domain σ₀ (i + 2) z → ∃ ctx ∈ node11ContextsOf H.state H.presentation s₂.run10, ctx.cell = z) ∧
    (∀ z, z ∈ piDomainList H.state H.presentation
        (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) s₂.b))
        s₂.run9.receipts ↔ PiDomain σ₀ (i + 4) z) := by
  obtain ⟨s₁, c, res, src, P, hok, h1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
  obtain ⟨hpk1, _, _, hasm1, hr7, _, hr11⟩ := stageRun_completed_inv R D o ov pk1 s₁ c res _ h1
  have hall : AllClosed (foldSites R o (siteListOf R D) s₁.b) := allClosed_of_node7_ready R D o s₁.b hr7
  have hall9 : AllClosed s₁.run9.receipts := allClosed9_of_node11_ready R D o ov s₁.b s₁.b7 s₁.w s₁.b9 hr11
  have hHo : s₁.handoffOutput.result = some (handoff R D P hok o ov) := by
    unfold StageInputs.handoffOutput
    rw [← hasm1]
    rfl
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov s₁ hall (hw s₁ hpk1)
    (hbudget s₁ hpk1) hall9 (hw11 s₁ hpk1) _ hHo
  obtain ⟨c₂, res₂, asm₂, h2⟩ := StageOutcome.decoded_eq_some _ _ _ s₂ hs₂
  obtain ⟨_, _, _, _, hr7', _, hr11'⟩ := stageRun_completed_inv _ _ _ _ pk2 s₂ c₂ res₂ asm₂ h2
  have hall2 := allClosed_of_node7_ready _ _ _ s₂.b hr7'
  have hall9' := allClosed9_of_node11_ready _ _ _ _ s₂.b s₂.b7 s₂.w s₂.b9 hr11'
  have hc7 := node7ContextsOf_actual hreal hb hpres _ hrot s₂.b hall2
  have hc9 := node9_complete_actual hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw' hbudget'
  have hs := canonicalSites_sitesSound hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw'
  have hcomp := canonicalSites_sitesComplete hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw' hbudget'
  have heq9 := node9Sites_of_complete hreal hb hpres _ hrot s₂.b hall2 _ s₂.b7 s₂.w hc9
  have hrec := node9_receipts_of_complete hreal hb hpres _ hrot s₂.b hall2 _ s₂.b7 s₂.w hc9 s₂.b9
  have h9 : AllClosed (node9Run _ _ _ s₂.b _ s₂.b7 s₂.w s₂.b9).receipts := hall9'
  rw [hrec] at h9
  have hctx := node11ContextsOf_actual hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw' hbudget' s₂.b9 hall9'
  refine ⟨hreal, hpres, hrot, hvis,
    node7_items_valid hreal hb hpres _ hrot s₂.b hall2 s₂.items7 (node7Items_carries hreal hb hpres _ hrot s₂.b hall2 s₂.b7),
    fun y hy => by rw [hc7]; exact node7Domain_represented hreal hb hpres _ hrot s₂.b hall2 y hy,
    by
      show SitesSound σ₀ (i + 5) (node9Sites _ _ _ s₂.b _ s₂.b7 s₂.w)
      rw [heq9]
      exact hs,
    by
      show SitesComplete σ₀ (i + 5) (node9Sites _ _ _ s₂.b _ s₂.b7 s₂.w)
      rw [heq9]
      exact hcomp,
    fun u => node10_domain_actual hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw' hbudget' s₂.b9 hall9' u,
    fun x hx => node11_items_valid hreal hb hpres _ hrot s₂.b hall2 _ hs hcomp _ h9 _
      (node11Items_carries hreal hb hodd hρ hpres _ hrot _ hvis s₂.b hall2 s₂.b7 s₂.w hw' hbudget' s₂.b9 hall9' s₂.b11) x hx,
    fun z hz => ?_, fun z => ?_⟩
  · have hctx' : node11ContextsOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation s₂.run10 =
        node11Contexts (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
          (replayGamma3 (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
            (foldSites (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor
              (siteListOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation) s₂.b))
          (node9Run _ _ _ s₂.b _ s₂.b7 s₂.w s₂.b9).receipts := hctx
    rw [hctx', hrec]
    exact node11Domain_represented hreal hb hpres _ hrot s₂.b hall2 _ hs hcomp _ h9 z hz
  · show z ∈ piDomainList (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
        (replayGamma3 (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
          (foldSites (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor
            (siteListOf (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation) s₂.b))
        (node9Run _ _ _ s₂.b _ s₂.b7 s₂.w s₂.b9).receipts ↔ _
    rw [hrec]
    exact piDomainList_iff hreal hb hpres _ hrot s₂.b hall2 _ hs hcomp _ h9 z

end SecondGenerated

/-! ## Inputs and timestamps of the composed footprint, separated by stage and phase -/

section ComposedInputs
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **The inputs of the composed footprint are separated by stage and phase**: an input event is either the first
stage's (a preparation zero, or a coordinate of the first packet's decoded node-(7) or node-(11) vector in its own
completed fold), or — on the handed branch, translated in position — the second stage's at the hand-off (likewise,
from the second packet). No global answer function is formed. -/
theorem twoStagePackets_footprint_inputs (pk1 pk2 : InputPacket) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ (twoStagePackets R D o ov pk1 pk2).footprint) :
    PacketInputSource R D o ov pk1 req v ∨
    (∃ H, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
      PacketInputSource H.state H.presentation H.rotor H.vis pk2 req v) := by
  cases hH : (stageRun R D o ov pk1).handoffResult o ov with
  | none =>
    rw [(twoStagePackets_stopped R D o ov pk1 pk2 hH).2.1] at h
    exact Or.inl (stageRun_footprint_inputs R D o ov pk1 req v h)
  | some H =>
    rw [(twoStagePackets_handed R D o ov pk1 pk2 H hH).2.1] at h
    rcases List.mem_append.mp h with h1 | h2
    · exact Or.inl (stageRun_footprint_inputs R D o ov pk1 req v h1)
    · have h2' := (mem_underlyingEvents_input R o ov H.state _ _ req v).mp h2
      exact Or.inr ⟨H, rfl, stageRun_footprint_inputs _ _ _ _ pk2 req v h2'⟩

end ComposedInputs

section ComposedTimestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- Timestamps of a stage run at the original record: every question carries a T_i answer. -/
theorem stageRun_query_timestamps (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk : InputPacket) :
    ∀ q, Event.query q ∈ (stageRun R D o ov pk).footprint →
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u) := by
  intro q hq
  have hl : q.Lawful R := stageRun_footprint_lawful R D o ov pk _ hq
  have ha := stageRun_footprint_agrees_self R D o ov pk q hq
  cases q with
  | rotor x r =>
    left
    refine ⟨x, r, rfl, hl, ?_⟩
    rw [← ha hl, ho ⟨x, hl⟩, W_returnTime_symbols σ₀ hb i]
  | vis u b =>
    right
    refine ⟨u, b, rfl, hl, ?_⟩
    rw [← ha hl, hov ⟨u, hl⟩]

/-- **Timestamps of every question of the composed packet footprint**, with the reconciliation explicit: a
first-stage question carries a T_i answer; a translated second-stage question is lawful in the ORIGINAL domains and
carries a T_i answer that is also the T_{i+2} value. Local hypotheses only. -/
theorem twoStagePackets_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (pk1 pk2 : InputPacket) :
    ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint →
      (Event.query q ∈ (stageRun R D o ov pk1).footprint ∧
        ((∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x)) ∨
         (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u))) ∨
      ((∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
       (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
          v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
          v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u)) := by
  intro q hq
  cases hH : (stageRun R D o ov pk1).handoffResult o ov with
  | none =>
    rw [(twoStagePackets_stopped R D o ov pk1 pk2 hH).2.1] at hq
    exact Or.inl ⟨hq, stageRun_query_timestamps hb o ho ov hov pk1 q hq⟩
  | some H =>
    rw [(twoStagePackets_handed R D o ov pk1 pk2 H hH).2.1] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact Or.inl ⟨h1, stageRun_query_timestamps hb o ho ov hov pk1 q h1⟩
    · exact Or.inr (underlyingEvents_timestamps hR hb o ho ov hov H.state _ _ q h2)

end ComposedTimestamps


/-! ## What equal observations do not say: the retained adapter closures -/

section Closures

/-- Literal equality of two hand-offs of the same payload is exactly equality of their retained adapter closures
(the states and presentations agree by construction). -/
theorem handoff_eq_iff (R : StoredArcState) (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    handoff R D P hok o₂ ov₂ = handoff R D P hok o ov ↔
      rotorAdapter R o₂ (targetState R D P hok) = rotorAdapter R o (targetState R D P hok) ∧
      visAdapter R ov₂ (targetState R D P hok) = visAdapter R ov (targetState R D P hok) := by
  constructor
  · intro h
    unfold handoff at h
    injection h with h1 h2 h3 h4
    exact ⟨h3, h4⟩
  · rintro ⟨h1, h2⟩
    unfold handoff
    rw [h1, h2]

/-- Two original rotor oracles that differ at a cell outside both the old and the new material give different
rotor adapters for the new record. -/
theorem rotorAdapter_ne_of_ne (R R' : StoredArcState) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (hx : ¬ R.Material x) (hx' : ¬ R'.Material x) (hne : o₂ ⟨x, hx⟩ ≠ o ⟨x, hx⟩) :
    rotorAdapter R o₂ R' ≠ rotorAdapter R o R' := by
  intro h
  apply hne
  have e := congrFun h ⟨x, hx'⟩
  rw [rotorAdapter_apply, rotorAdapter_apply, R.rotorLookup2_oracle o₂ x hx, R.rotorLookup2_oracle o x hx] at e
  exact e

variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **Equal observations, different closures.** Under the hypotheses of `twoStagePackets_det`, when the first stage
hands on payload `P` and the two original rotor oracles differ at a cell outside both the original material and the
handed state's material (necessarily a cell the first execution never asked about), the two executions have equal
observations — equal assembled results, stored states, failure information and footprints — while their retained
hand-offs are different: equality of the observable data does not imply equality of the oracle functions retained
inside `Handoff`. -/
theorem twoStagePackets_det_closures (pk1 pk2 : InputPacket) (s₁ : StageInputs R D o ov) (c : Capture11)
    (res src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h1 : stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok))
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂)
    (x : Cell) (hx : ¬ R.Material x) (hx' : ¬ (targetState R D P hok).Material x) (hne : o₂ ⟨x, hx⟩ ≠ o ⟨x, hx⟩) :
    (twoStagePackets R D o₂ ov₂ pk1 pk2).observe = (twoStagePackets R D o ov pk1 pk2).observe ∧
    (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) ∧
    (stageRun R D o₂ ov₂ pk1).handoffResult o₂ ov₂ = some (handoff R D P hok o₂ ov₂) ∧
    handoff R D P hok o₂ ov₂ ≠ handoff R D P hok o ov := by
  have hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) := by
    rw [h1]
    rfl
  obtain ⟨_, hfp, _⟩ := twoStagePackets_handed R D o ov pk1 pk2 _ hH
  have hu1 : ∀ q, Event.query q ∈ (stageRun R D o ov pk1).footprint → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (by rw [hfp]; exact List.mem_append_left _ hq)
  have hf := stageRun_det R D o o₂ ov ov₂ pk1 hu1
  rw [h1] at hf
  obtain ⟨s₁', hs₁'⟩ := StageOutcome.forget_eq_completed hf
  have hH2 : (stageRun R D o₂ ov₂ pk1).handoffResult o₂ ov₂ = some (handoff R D P hok o₂ ov₂) := by
    rw [hs₁']
    rfl
  refine ⟨twoStagePackets_det R D o o₂ ov ov₂ pk1 pk2 hu, hH, hH2, ?_⟩
  intro heq
  exact rotorAdapter_ne_of_ne R (targetState R D P hok) o o₂ x hx hx' hne ((handoff_eq_iff R D P hok o o₂ ov ov₂).mp heq).1

end Closures

end TurmiteLean.Parity
