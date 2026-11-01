import TurmiteLean.Parity.SecondHandoff

/-!
# Finite packet-driven iteration of the reviewed M6 pipeline: the runner, its trace and counts, the chain of
produced records, the composed account, and the correspondence with the reviewed one- and two-stage layers

The runner (`runPackets h pks`) starts at a hand-off `h` — for the original data, `Handoff.initial R D o ov`: the
ORIGINAL record, presentation and restricted rotor and visitedness oracles — and consumes an arbitrary FINITE list
of supplied data-only packets, by structural recursion on the list (termination is the list's). At each step the
next packet is decoded by the reviewed `stageRun` at the state, presentation and oracles of the hand-off actually
reached (`Handoff.stage`); the run advances only when that stage's reviewed `StageOutcome.handoffResult` yields a
hand-off (`Handoff.next`), and otherwise stops — on a packet-shape failure, a pipeline stop, or a completed stage
whose assembly is not `assembled` (`Handoff.next_none_iff`) — recording the failed stage's hand-off and packet and
every earlier hand-off, packet and transition equation (`PacketTrace`; no `StageOutcome` value is stored, see the
review correction below). The operational definitions take no start σ₀, no actual history, no semantic
correctness certificate and no supplied-input callback: their only inputs are a hand-off and a list of packets.

* **The trace and its counts** (`PacketTrace`, with constructors `nil` — the list is exhausted —, `stop` — the
  failed stage's hand-off and packet, the proof that it handed nothing on, and the unconsumed suffix — and `step` —
  the stage's hand-off and packet, the produced hand-off with the proof that it is the stage's reviewed hand-off,
  and the continuation): `attempted` (stages run), `advances` (hand-offs produced) and `unconsumed` (packets never
  decoded) are kept distinct (`PacketTrace.attempted_eq`, `runPackets_attempted_add_unconsumed`,
  `runPackets_unconsumed_eq_drop`, `PacketTrace.advances_le_attempted`, `runPackets_attempted_le`); the produced
  hand-offs, records and observed (state, presentation) pairs are retained in order (`handoffs`, `records`,
  `produced`), as are the executed stages (`stages`), the hand-off reached after k advances (`reached`) and the
  stage that stopped the run (`failedAt`).
* **The chain of produced records** (`chainHandoff`, `PacketTrace.reached_chain`, `PacketTrace.final_chain`,
  `PacketTrace.handoffs_chain`, and the pointwise forms `PacketTrace.final_rotor_chain`,
  `PacketTrace.final_vis_chain`, `PacketTrace.handoff_rotor_chain`, `PacketTrace.handoff_vis_chain`): the hand-off
  reached after k advances IS the terminal hand-off of the k-link chain of the records produced so far — its
  state `chainRecord`, its retained oracles agreeing with `chainRotor`/`chainVis` over the ORIGINAL oracles. The
  retained oracles are the ones `handoffResult` produced, i.e. the reviewed adapters of the previous hand-off's
  oracles (`Handoff.next_fields`, `PacketTrace.step_fields`); no direct adapter of the original record replaces
  them. Each next presentation is `nextPresentation` of the stage's own assembled payload
  (`Handoff.next_some_iff`, `runPackets_reached_succ`).
* **The composed account** (`PacketTrace.account`, through `PacketTrace.accountL`, which carries lawfulness at the
  starting record): the first stage's footprint, then the continuation's account translated by the reviewed
  single-level `underlyingEvents` through the produced hand-off's adapters; each footprint is evaluated as
  `(h.stage pk).footprint` from the stage's hand-off and packet. Its segment form, laws, provenance and bounds are
  in `IterationAccounting.lean`.
* **The empty list** (`runPackets_nil_spec`, `runPackets_nil_initial`): the initial hand-off, zero attempts, zero
  advances, no unconsumed packet and no event.
* **The observation** (`ExecutedStages`, `PacketObservation`, `PacketTrace.executed`, `PacketTrace.observe`): the
  forgotten outcome of every executed stage (`StageOutcome.forget`: branch, failure information, captured results,
  run, assembly and footprint), the produced state and presentation as constructor DATA, and the composed
  account — indexed only by the starting record and presentation, with no oracle function and no decoded-input
  type. Each forgotten outcome is `(h.stage pk).forget`, evaluated from the stage's hand-off and packet; "captured
  results" are the `Capture*` fields of that outcome. Its determinism is in `IterationDeterminism.lean`.
* **Correspondence** with the reviewed layers: one packet (`runPackets_single`, `runPackets_single_initial`) is
  `stageRun` and its hand-off; two packets (`runPackets_two_account`, `runPackets_two_handoffs`,
  `runPackets_two_state`, `runPackets_two_observe`, `runPackets_two_cases`) are the reviewed `twoStagePackets`
  composed footprint, its `secondHandoff`, its interpreted second target and its observation
  (`PacketObservation.toTwoStage`), on every branch, failures included.
* **Later packets after a stop are never inspected** (`runPackets_append_of_stopped`: the run on `l₁ ++ l₂` IS the
  run on `l₁` with `l₂` appended to the retained unconsumed suffix, `PacketTrace.appendRest`;
  `runPackets_append_stopped_observe`, `runPackets_suffix_not_inspected`); the unconsumed suffix is the only
  retained metadata about the unused tail and is stated separately (`runPackets_append_stopped_unconsumed`).
* **Continuation after a successful prefix** (`PacketTrace.graft`, `runPackets_append_of_complete`): the run on
  `l₁ ++ l₂` after a prefix that did not stop is the prefix's trace with the run on `l₂` FROM ITS FINAL HAND-OFF
  grafted at its leaf — an equation between pure-function values, which by itself establishes nothing about what
  an evaluation computes — and the projections add up (`PacketTrace.graft_attempted`,
  `PacketTrace.graft_advances`, `PacketTrace.graft_handoffs`, `PacketTrace.graft_records`,
  `PacketTrace.graft_stages`, `PacketTrace.graft_final`, `PacketTrace.graft_stopped`,
  `PacketTrace.graft_unconsumed`). Whatever the later packets do, the hand-offs a prefix reached are reached by the
  longer run at the same positions, and its produced hand-offs open the longer run's (`runPackets_reached_prefix`,
  `runPackets_handoffs_prefix`).

Not claimed: execution on any trajectory or construction of any packet population; infinite iteration; autonomous
stored-state evolution; a fixed finite state space; bounded memory; residual elimination; eventual highway
behaviour; joint caches or vectors; automatic budgets; executable extraction; Addendum 4.

**Review correction (2026-11-01).** `PacketTrace` stores hand-offs, packets and transition equations, but no
`StageOutcome` value: `PacketTrace.accountL` and `PacketTrace.executed` evaluate `h.stage pk` again for every
stage, and the theorems about them are theorems about these pure functions. The refinement that stores the outcome
of every attempted stage, with its provenance equation, and reads the observation and the accounting from the
stored outcomes is in `CapturedIteration.lean`, `CapturedProjections.lean` and `CapturedTransfer.lean`.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## One stage at a hand-off -/

/-- **The start of an iteration**: the original record, presentation and restricted rotor and visitedness oracles,
as a hand-off. -/
def Handoff.initial (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) : Handoff := ⟨R, D, o, ov⟩

section InitialFacts
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

theorem Handoff.initial_state : (Handoff.initial R D o ov).state = R := rfl
theorem Handoff.initial_presentation : (Handoff.initial R D o ov).presentation = D := rfl
theorem Handoff.initial_rotor : (Handoff.initial R D o ov).rotor = o := rfl
theorem Handoff.initial_vis : (Handoff.initial R D o ov).vis = ov := rfl

end InitialFacts

/-- Every hand-off is the start of the iteration from its own data. -/
theorem Handoff.initial_eta (h : Handoff) : Handoff.initial h.state h.presentation h.rotor h.vis = h := rfl

/-- **The reviewed packet stage at a hand-off**: the packet decoded by `stageRun` against the domains generated
at the hand-off's state and presentation, with the hand-off's retained oracles. -/
noncomputable def Handoff.stage (h : Handoff) (pk : InputPacket) :
    StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis) :=
  stageRun h.state h.presentation h.rotor h.vis pk

/-- **The reviewed hand-off of that stage**: `StageOutcome.handoffResult` at the hand-off's oracles. -/
noncomputable def Handoff.next (h : Handoff) (pk : InputPacket) : Option Handoff :=
  (h.stage pk).handoffResult h.rotor h.vis

section StageFacts
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk : InputPacket)

/-- At the original data the stage IS the reviewed `stageRun`. -/
theorem Handoff.stage_initial : (Handoff.initial R D o ov).stage pk = stageRun R D o ov pk := rfl

/-- At the original data the hand-off IS the reviewed `handoffResult`. -/
theorem Handoff.next_initial :
    (Handoff.initial R D o ov).next pk = (stageRun R D o ov pk).handoffResult o ov := rfl

end StageFacts

section NextFacts
variable (h : Handoff) (pk : InputPacket)

/-- **A stage hands on exactly on a completed and assembled outcome**, and what it hands on is the reviewed
hand-off of the assembled payload, with the reviewed adapters of the hand-off's own oracles. -/
theorem Handoff.next_some_iff (h' : Handoff) :
    h.next pk = some h' ↔
      ∃ (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11) (res src : Node11Result)
        (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true),
        h.stage pk = .completed s c res (.assembled src P hok) ∧
          h' = handoff h.state h.presentation P hok h.rotor h.vis :=
  StageOutcome.handoffResult_some_iff h.rotor h.vis (h.stage pk) h'

/-- **A stage hands nothing on** exactly on a packet-shape failure, a pipeline stop, or a completed outcome whose
assembly is not `assembled`. -/
theorem Handoff.next_none_iff :
    h.next pk = none ↔
      (∃ sf, (h.stage pk).shapeFailure = some sf) ∨ (∃ ps, (h.stage pk).pipelineStop = some ps) ∨
      (∃ (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11) (res : Node11Result)
        (asm : TargetOutput h.state h.presentation),
        h.stage pk = .completed s c res asm ∧ asm.isAssembled = false) := by
  unfold Handoff.next
  generalize h.stage pk = out
  cases out with
  | completed s c res asm =>
    cases asm with
    | assembled src P hok =>
      constructor
      · intro hn
        cases hn
      · rintro (⟨sf, hsf⟩ | ⟨ps, hps⟩ | ⟨s', c', res', asm', he, hasm⟩)
        · cases hsf
        · cases hps
        · cases he
          cases hasm
    | noPayload src => exact ⟨fun _ => Or.inr (Or.inr ⟨s, c, res, _, rfl, rfl⟩), fun _ => rfl⟩
    | malformed src P => exact ⟨fun _ => Or.inr (Or.inr ⟨s, c, res, _, rfl, rfl⟩), fun _ => rfl⟩
    | incomplete src P mN mPi => exact ⟨fun _ => Or.inr (Or.inr ⟨s, c, res, _, rfl, rfl⟩), fun _ => rfl⟩
  | mismatch5 e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩
  | stopped7 c => exact ⟨fun _ => Or.inr (Or.inl ⟨_, rfl⟩), fun _ => rfl⟩
  | mismatch7 c e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩
  | mismatchW7 c e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩
  | stopped8 c => exact ⟨fun _ => Or.inr (Or.inl ⟨_, rfl⟩), fun _ => rfl⟩
  | mismatch9 c e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩
  | stopped11 c => exact ⟨fun _ => Or.inr (Or.inl ⟨_, rfl⟩), fun _ => rfl⟩
  | mismatch11 c e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩
  | mismatchW11 c e g => exact ⟨fun _ => Or.inl ⟨_, rfl⟩, fun _ => rfl⟩

/-- The state handed on is the stage's interpreted state. -/
theorem Handoff.next_state : (h.next pk).map Handoff.state = (h.stage pk).state :=
  (StageOutcome.state_eq_handoffResult h.rotor h.vis (h.stage pk)).symm

/-- The observable data handed on are read off the oracle-free outcome. -/
theorem Handoff.next_observed : (h.next pk).map Handoff.observed = (h.stage pk).handoffData :=
  StageOutcome.handoffResult_observed h.rotor h.vis (h.stage pk)

/-- **The fields of a produced hand-off**: its oracles are the reviewed adapters of the previous hand-off's
retained oracles (nested, never a direct adapter of an earlier record); its state is the assembled record of the
stage's payload and its presentation that payload's own `nextPresentation`, which presents it. -/
theorem Handoff.next_fields (h' : Handoff) (hs : h.next pk = some h') :
    h'.rotor = rotorAdapter h.state h.rotor h'.state ∧ h'.vis = visAdapter h.state h.vis h'.state ∧
      PresentsOld h'.state h'.presentation ∧
      ∃ (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true),
        h' = handoff h.state h.presentation P hok h.rotor h.vis ∧
          h'.state = targetState h.state h.presentation P hok ∧ h'.presentation = nextPresentation P := by
  obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (Handoff.next_some_iff h pk h').mp hs
  exact ⟨rfl, rfl, presentsOld_targetState _ _ P hok, P, hok, rfl, rfl, rfl⟩

end NextFacts

/-! ## Hand-offs at the terminal of a record chain -/

/-- **The hand-off at the terminal of a record chain**: the chain's terminal record, a presentation, and the
chain's terminal oracles over the root oracles — the nested adapters of `AdapterChains.lean`. -/
noncomputable def chainHandoff (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell) : Handoff :=
  ⟨chainRecord R₀ Rs, D, chainRotor R₀ o₀ Rs, chainVis R₀ ov₀ Rs⟩

section ChainHandoffFacts
variable (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
  (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (Rs : List StoredArcState) (D : List Cell)

theorem chainHandoff_state : (chainHandoff R₀ o₀ ov₀ Rs D).state = chainRecord R₀ Rs := rfl
theorem chainHandoff_presentation : (chainHandoff R₀ o₀ ov₀ Rs D).presentation = D := rfl
theorem chainHandoff_rotor : (chainHandoff R₀ o₀ ov₀ Rs D).rotor = chainRotor R₀ o₀ Rs := rfl
theorem chainHandoff_vis : (chainHandoff R₀ o₀ ov₀ Rs D).vis = chainVis R₀ ov₀ Rs := rfl

/-- The stage at a chain's terminal hand-off is the reviewed packet stage at the chain's terminal record and
oracles — the stage of `chainStageRun_det`. -/
theorem chainHandoff_stage (pk : InputPacket) :
    (chainHandoff R₀ o₀ ov₀ Rs D).stage pk =
      stageRun (chainRecord R₀ Rs) D (chainRotor R₀ o₀ Rs) (chainVis R₀ ov₀ Rs) pk := rfl

end ChainHandoffFacts

/-- The depth-zero chain hand-off of a hand-off's own data is the hand-off itself. -/
theorem chainHandoff_nil (h : Handoff) : chainHandoff h.state h.rotor h.vis [] h.presentation = h := rfl

/-- **One more link from the root**: the chain hand-off of `R₁ :: rest` from a root is the chain hand-off of
`rest` from `R₁` with the root's reviewed adapters as root oracles (by `chainRotor_cons`, definitionally). -/
theorem chainHandoff_cons (R₀ : StoredArcState) (o₀ : {c : Cell // ¬ R₀.Material c} → Rotor)
    (ov₀ : {u : Cell // ¬ R₀.erase.NDom u} → Bool) (R₁ : StoredArcState) (rest : List StoredArcState) (D : List Cell) :
    chainHandoff R₀ o₀ ov₀ (R₁ :: rest) D =
      chainHandoff R₁ (rotorAdapter R₀ o₀ R₁) (visAdapter R₀ ov₀ R₁) rest D := rfl

/-- Pointwise extensionality of hand-offs: equal states and presentations and pointwise equal oracles (over the
propositionally equal domain types). -/
theorem Handoff.ext_apply (h₁ h₂ : Handoff) (es : h₁.state = h₂.state) (ep : h₁.presentation = h₂.presentation)
    (er : ∀ x (hx₁ : ¬ h₁.state.Material x) (hx₂ : ¬ h₂.state.Material x), h₁.rotor ⟨x, hx₁⟩ = h₂.rotor ⟨x, hx₂⟩)
    (ev : ∀ u (hu₁ : ¬ h₁.state.erase.NDom u) (hu₂ : ¬ h₂.state.erase.NDom u), h₁.vis ⟨u, hu₁⟩ = h₂.vis ⟨u, hu₂⟩) :
    h₁ = h₂ := by
  cases h₁ with
  | mk S₁ D₁ r₁ v₁ =>
    cases h₂ with
    | mk S₂ D₂ r₂ v₂ =>
      simp only at es ep
      subst es
      subst ep
      have er' : r₁ = r₂ := funext fun c => er c.1 c.2 c.2
      have ev' : v₁ = v₂ := funext fun u => ev u.1 u.2 u.2
      subst er'
      subst ev'
      rfl

/-- Equal hand-offs have pointwise equal rotor oracles. -/
theorem Handoff.rotor_apply_of_eq {h₁ h₂ : Handoff} (e : h₁ = h₂) (x : Cell) (hx₁ : ¬ h₁.state.Material x)
    (hx₂ : ¬ h₂.state.Material x) : h₁.rotor ⟨x, hx₁⟩ = h₂.rotor ⟨x, hx₂⟩ := by
  subst e
  rfl

/-- Equal hand-offs have pointwise equal visitedness oracles. -/
theorem Handoff.vis_apply_of_eq {h₁ h₂ : Handoff} (e : h₁ = h₂) (u : Cell) (hu₁ : ¬ h₁.state.erase.NDom u)
    (hu₂ : ¬ h₂.state.erase.NDom u) : h₁.vis ⟨u, hu₁⟩ = h₂.vis ⟨u, hu₂⟩ := by
  subst e
  rfl

/-! ## The trace and the runner -/

/-- **The trace of a finite packet-driven iteration from a hand-off.** `nil`: the packet list is exhausted at this
hand-off. `stop`: the stage at this hand-off on packet `pk` handed nothing on (the proof is retained), and `rest`
is the unconsumed suffix. `step`: the stage at this hand-off on packet `pk` handed on `h'` (the proof that `h'` IS
its reviewed hand-off is retained) and the iteration continues from `h'`. Every earlier stage's hand-off and packet
are retained by the enclosing `step`s. No stage outcome is stored: the failed stage's outcome is `h.stage pk`,
evaluated again from the `stop`'s hand-off and packet (the refinement that stores it is `CapturedTrace`). -/
inductive PacketTrace : Handoff → Type where
  | nil (h : Handoff) : PacketTrace h
  | stop (h : Handoff) (pk : InputPacket) (hn : h.next pk = none) (rest : List InputPacket) : PacketTrace h
  | step (h : Handoff) (pk : InputPacket) (h' : Handoff) (hs : h.next pk = some h') (t : PacketTrace h') :
      PacketTrace h

/-- **The runner**: structural recursion on the FINITE packet list; each packet is decoded at the hand-off the
previous stage actually produced; the run advances only on a produced hand-off and otherwise stops, keeping the
remaining packets unconsumed. No start, history, certificate or callback is an input. -/
noncomputable def runPackets : (h : Handoff) → List InputPacket → PacketTrace h
  | h, [] => .nil h
  | h, pk :: rest =>
    match hres : h.next pk with
    | none => .stop h pk hres rest
    | some h' => .step h pk h' hres (runPackets h' rest)

theorem runPackets_nil (h : Handoff) : runPackets h [] = .nil h := by
  rw [runPackets]

theorem runPackets_cons_none (h : Handoff) (pk : InputPacket) (rest : List InputPacket) (hn : h.next pk = none) :
    runPackets h (pk :: rest) = .stop h pk hn rest := by
  rw [runPackets]
  split
  · rfl
  · rename_i h' hs
    rw [hn] at hs
    cases hs

theorem runPackets_cons_some (h : Handoff) (pk : InputPacket) (rest : List InputPacket) (h' : Handoff)
    (hs : h.next pk = some h') :
    runPackets h (pk :: rest) = .step h pk h' hs (runPackets h' rest) := by
  rw [runPackets]
  split
  · rename_i hn
    rw [hs] at hn
    cases hn
  · rename_i h'' hs'
    have e : h'' = h' := Option.some.inj (hs'.symm.trans hs)
    subst e
    rfl

/-! ## Projections of a trace -/

/-- The number of stages run: one per advance, plus the failed stage of a stop. -/
def PacketTrace.attempted : {h : Handoff} → PacketTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ _ _ => 1
  | _, .step _ _ _ _ t => t.attempted + 1

/-- The number of successful advances (hand-offs produced). -/
def PacketTrace.advances : {h : Handoff} → PacketTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ _ _ => 0
  | _, .step _ _ _ _ t => t.advances + 1

/-- The packets never decoded: the suffix after the failed stage of a stop; nothing otherwise. -/
def PacketTrace.unconsumed : {h : Handoff} → PacketTrace h → List InputPacket
  | _, .nil _ => []
  | _, .stop _ _ _ rest => rest
  | _, .step _ _ _ _ t => t.unconsumed

/-- Whether the run ended at a stage that handed nothing on. -/
def PacketTrace.stopped : {h : Handoff} → PacketTrace h → Bool
  | _, .nil _ => false
  | _, .stop _ _ _ _ => true
  | _, .step _ _ _ _ t => t.stopped

/-- The produced hand-offs, in order, with their retained oracles. -/
def PacketTrace.handoffs : {h : Handoff} → PacketTrace h → List Handoff
  | _, .nil _ => []
  | _, .stop _ _ _ _ => []
  | _, .step _ _ h' _ t => h' :: t.handoffs

/-- The produced records, in order. -/
def PacketTrace.records {h : Handoff} (t : PacketTrace h) : List StoredArcState := t.handoffs.map Handoff.state

/-- The produced observable data (record and presentation), in order. -/
def PacketTrace.produced {h : Handoff} (t : PacketTrace h) : List (StoredArcState × List Cell) :=
  t.handoffs.map Handoff.observed

/-- The current hand-off at the end of the run: the last produced one, or the start. -/
def PacketTrace.final : {h : Handoff} → PacketTrace h → Handoff
  | _, .nil h => h
  | _, .stop h _ _ _ => h
  | _, .step _ _ _ _ t => t.final

/-- The last produced hand-off, if any. -/
def PacketTrace.lastHandoff {h : Handoff} (t : PacketTrace h) : Option Handoff := t.handoffs.getLast?

/-- The executed stages, in order: the hand-off at which each ran and its packet (the failed stage last). -/
def PacketTrace.stages : {h : Handoff} → PacketTrace h → List (Handoff × InputPacket)
  | _, .nil _ => []
  | _, .stop h pk _ _ => [(h, pk)]
  | _, .step h pk _ _ t => (h, pk) :: t.stages

/-- The stage that stopped the run, if any: its hand-off and packet (its outcome is `h.stage pk`). -/
def PacketTrace.failedAt : {h : Handoff} → PacketTrace h → Option (Handoff × InputPacket)
  | _, .nil _ => none
  | _, .stop h pk _ _ => some (h, pk)
  | _, .step _ _ _ _ t => t.failedAt

/-- The hand-off reached after `k` advances (`k ≤ advances`); nothing beyond. -/
def PacketTrace.reached : {h : Handoff} → PacketTrace h → Nat → Option Handoff
  | _, .nil h, 0 => some h
  | _, .nil _, _ + 1 => none
  | _, .stop h _ _ _, 0 => some h
  | _, .stop _ _ _ _, _ + 1 => none
  | _, .step h _ _ _ _, 0 => some h
  | _, .step _ _ _ _ t, k + 1 => t.reached k

/-! ## The composed account -/

/-- **The composed account of a trace, with its lawfulness at the starting record**: nothing for an exhausted
list; the failed stage's footprint for a stop; for a step, the stage's footprint, then the continuation's account
translated by the reviewed `underlyingEvents` through the produced hand-off's adapters. The hand-off itself adds
no event. Each footprint is evaluated as `(h.stage pk).footprint` (the stored-outcome form is
`CapturedTrace.accountL`). -/
noncomputable def PacketTrace.accountL : {h : Handoff} → PacketTrace h →
    {evs : List Event // ∀ ev ∈ evs, ev.Lawful h.state}
  | _, .nil _ => ⟨[], fun _ hev => by cases hev⟩
  | _, .stop h pk _ _ => ⟨(h.stage pk).footprint, stageRun_footprint_lawful h.state h.presentation h.rotor h.vis pk⟩
  | _, .step h pk h' _ t =>
    ⟨(h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.accountL.1 t.accountL.2, by
      intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact stageRun_footprint_lawful h.state h.presentation h.rotor h.vis pk ev h1
      · exact underlyingEvents_lawful h.state h.rotor h.vis h'.state _ _ ev h2⟩

/-- **The composed account at the starting record's oracles.** -/
noncomputable def PacketTrace.account {h : Handoff} (t : PacketTrace h) : List Event := t.accountL.1

/-- The account is lawful in the starting record's domains. -/
theorem PacketTrace.account_lawful {h : Handoff} (t : PacketTrace h) : ∀ ev ∈ t.account, ev.Lawful h.state :=
  t.accountL.2

section AccountUnfold
variable (h : Handoff) (pk : InputPacket)

/-- **Zero stages, no event.** -/
theorem PacketTrace.account_nil : (PacketTrace.nil h).account = [] := rfl

/-- The account of a stop IS the failed stage's whole footprint — every question asked before the failure —
evaluated as `(h.stage pk).footprint`; no outcome is stored in the trace (see `CapturedTrace.account_stop`). -/
theorem PacketTrace.account_stop (hn : h.next pk = none) (rest : List InputPacket) :
    (PacketTrace.stop h pk hn rest).account = (h.stage pk).footprint := rfl

/-- A step: the stage's footprint, then the continuation's account translated through the produced hand-off. -/
theorem PacketTrace.account_step (h' : Handoff) (hs : h.next pk = some h') (t : PacketTrace h') :
    (PacketTrace.step h pk h' hs t).account =
      (h.stage pk).footprint ++ underlyingEvents h.state h.rotor h.vis h'.state t.account t.account_lawful := rfl

end AccountUnfold

/-! ## The observation -/

/-- **The executed stages of an iteration, oracle-free**: the list was exhausted; a stage handed nothing on (its
forgotten outcome retained); or a stage handed on (its forgotten outcome, the produced record and presentation as
DATA, and the executed stages of the continuation, indexed by that record and presentation). No oracle function and
no decoded-input type occurs. -/
inductive ExecutedStages : StoredArcState → List Cell → Type where
  | exhausted {R : StoredArcState} {D : List Cell} : ExecutedStages R D
  | stopped {R : StoredArcState} {D : List Cell} (stage : StageOutcome R D Unit) : ExecutedStages R D
  | advanced {R : StoredArcState} {D : List Cell} (stage : StageOutcome R D Unit) (R' : StoredArcState)
      (D' : List Cell) (next : ExecutedStages R' D') : ExecutedStages R D

/-- **The observation of an iteration**: the executed stages and the composed account, indexed only by the starting
record and presentation. -/
structure PacketObservation (R : StoredArcState) (D : List Cell) where
  stages : ExecutedStages R D
  account : List Event

section ExecutedProjections

/-- The number of advances recorded in an observation. -/
def ExecutedStages.advances : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D → Nat
  | _, _, .exhausted => 0
  | _, _, .stopped _ => 0
  | _, _, .advanced _ _ _ next => next.advances + 1

/-- The number of stages recorded in an observation. -/
def ExecutedStages.attempted : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D → Nat
  | _, _, .exhausted => 0
  | _, _, .stopped _ => 1
  | _, _, .advanced _ _ _ next => next.attempted + 1

/-- The produced records and presentations recorded in an observation. -/
def ExecutedStages.produced : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D →
    List (StoredArcState × List Cell)
  | _, _, .exhausted => []
  | _, _, .stopped _ => []
  | _, _, .advanced _ R' D' next => (R', D') :: next.produced

/-- Whether an observation ends at a stage that handed nothing on. -/
def ExecutedStages.endsInStop : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D → Bool
  | _, _, .exhausted => false
  | _, _, .stopped _ => true
  | _, _, .advanced _ _ _ next => next.endsInStop

/-- The first stage's forgotten outcome, if a stage was run. -/
def ExecutedStages.firstStage {R : StoredArcState} {D : List Cell} : ExecutedStages R D → Option (StageOutcome R D Unit)
  | .exhausted => none
  | .stopped s => some s
  | .advanced s _ _ _ => some s

/-- The failed stage's forgotten outcome, with the record and presentation it ran at, if the run stopped. -/
def ExecutedStages.failure : {R : StoredArcState} → {D : List Cell} → ExecutedStages R D →
    Option ((p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit)
  | _, _, .exhausted => none
  | R, D, .stopped s => some ⟨(R, D), s⟩
  | _, _, .advanced _ _ _ next => next.failure

end ExecutedProjections

/-- The executed stages of a trace: every outcome forgotten, every produced record and presentation kept. Each
outcome is `h.stage pk`, evaluated again (the stored-outcome form is `CapturedTrace.executed`). -/
noncomputable def PacketTrace.executed : {h : Handoff} → PacketTrace h → ExecutedStages h.state h.presentation
  | _, .nil _ => .exhausted
  | _, .stop h pk _ _ => .stopped (h.stage pk).forget
  | _, .step h pk h' _ t => .advanced (h.stage pk).forget h'.state h'.presentation t.executed

/-- **The observation of a trace**: its executed stages and its composed account. -/
noncomputable def PacketTrace.observe {h : Handoff} (t : PacketTrace h) : PacketObservation h.state h.presentation :=
  ⟨t.executed, t.account⟩

section ObservationFacts

theorem PacketTrace.observe_account {h : Handoff} (t : PacketTrace h) : t.observe.account = t.account := rfl

theorem PacketTrace.observe_stages {h : Handoff} (t : PacketTrace h) : t.observe.stages = t.executed := rfl

theorem PacketTrace.executed_advances : ∀ {h : Handoff} (t : PacketTrace h), t.executed.advances = t.advances
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => congrArg (· + 1) t.executed_advances

theorem PacketTrace.executed_attempted : ∀ {h : Handoff} (t : PacketTrace h), t.executed.attempted = t.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => congrArg (· + 1) t.executed_attempted

theorem PacketTrace.executed_produced : ∀ {h : Handoff} (t : PacketTrace h), t.executed.produced = t.produced
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ h' _ t => congrArg (h'.observed :: ·) t.executed_produced

theorem PacketTrace.executed_stopped : ∀ {h : Handoff} (t : PacketTrace h), t.executed.endsInStop = t.stopped
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => t.executed_stopped

end ObservationFacts

/-! ## Counts -/

section Counts

/-- **Attempted stages are the advances plus the failed stage of a stop.** -/
theorem PacketTrace.attempted_eq : ∀ {h : Handoff} (t : PacketTrace h),
    t.attempted = t.advances + t.stopped.toNat
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => by
    show t.attempted + 1 = t.advances + 1 + t.stopped.toNat
    rw [t.attempted_eq]
    omega

theorem PacketTrace.advances_le_attempted {h : Handoff} (t : PacketTrace h) : t.advances ≤ t.attempted := by
  rw [t.attempted_eq]
  exact Nat.le_add_right _ _

theorem PacketTrace.handoffs_length : ∀ {h : Handoff} (t : PacketTrace h), t.handoffs.length = t.advances
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => congrArg (· + 1) t.handoffs_length

theorem PacketTrace.records_length {h : Handoff} (t : PacketTrace h) : t.records.length = t.advances := by
  unfold PacketTrace.records
  rw [List.length_map, t.handoffs_length]

theorem PacketTrace.produced_length {h : Handoff} (t : PacketTrace h) : t.produced.length = t.advances := by
  unfold PacketTrace.produced
  rw [List.length_map, t.handoffs_length]

theorem PacketTrace.stages_length : ∀ {h : Handoff} (t : PacketTrace h), t.stages.length = t.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => congrArg (· + 1) t.stages_length

/-- A run that did not stop leaves nothing unconsumed. -/
theorem PacketTrace.unconsumed_of_not_stopped : ∀ {h : Handoff} (t : PacketTrace h), t.stopped = false →
    t.unconsumed = []
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, hst => by cases hst
  | _, .step _ _ _ _ t, hst => t.unconsumed_of_not_stopped hst

/-- A stopped run has a failed stage, and conversely. -/
theorem PacketTrace.failedAt_isSome : ∀ {h : Handoff} (t : PacketTrace h), t.failedAt.isSome = t.stopped
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => t.failedAt_isSome

/-- No advance, no last produced hand-off. -/
theorem PacketTrace.lastHandoff_of_advances_zero {h : Handoff} (t : PacketTrace h) (h0 : t.advances = 0) :
    t.lastHandoff = none := by
  unfold PacketTrace.lastHandoff
  have hl : t.handoffs = [] := List.eq_nil_of_length_eq_zero (t.handoffs_length.trans h0)
  rw [hl]
  rfl

/-- **The last produced hand-off is the final hand-off** of a run that advanced at least once. -/
theorem PacketTrace.lastHandoff_of_advances_pos : ∀ {h : Handoff} (t : PacketTrace h), t.advances ≠ 0 →
    t.lastHandoff = some t.final
  | _, .nil _, h0 => absurd rfl h0
  | _, .stop _ _ _ _, h0 => absurd rfl h0
  | _, .step _ _ h' _ t, _ => by
    unfold PacketTrace.lastHandoff
    show (h' :: t.handoffs).getLast? = some t.final
    by_cases h0 : t.advances = 0
    · have hl : t.handoffs = [] := List.eq_nil_of_length_eq_zero (t.handoffs_length.trans h0)
      rw [hl]
      have hf : t.final = h' := by
        cases t with
        | nil _ => rfl
        | stop _ _ _ _ => rfl
        | step _ _ _ _ t' => exact absurd h0 (Nat.succ_ne_zero _)
      rw [hf]
      rfl
    · have ih := t.lastHandoff_of_advances_pos h0
      unfold PacketTrace.lastHandoff at ih
      cases hl : t.handoffs with
      | nil => exact absurd (t.handoffs_length.symm.trans (by rw [hl]; rfl)) h0
      | cons x xs =>
        rw [hl] at ih
        rw [List.getLast?_cons_cons]
        exact ih

end Counts

section RunCounts

/-- **Every packet is either attempted or unconsumed.** -/
theorem runPackets_attempted_add_unconsumed : ∀ (pks : List InputPacket) (h : Handoff),
    (runPackets h pks).attempted + (runPackets h pks).unconsumed.length = pks.length := by
  intro pks
  induction pks with
  | nil => intro h; rfl
  | cons pk rest ih =>
    intro h
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn]
      show 1 + rest.length = rest.length + 1
      omega
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn]
      show (runPackets h' rest).attempted + 1 + (runPackets h' rest).unconsumed.length = rest.length + 1
      have := ih h'
      omega

theorem runPackets_attempted_le (pks : List InputPacket) (h : Handoff) :
    (runPackets h pks).attempted ≤ pks.length := by
  have := runPackets_attempted_add_unconsumed pks h
  omega

/-- **The unconsumed packets are exactly the suffix after the attempted stages.** -/
theorem runPackets_unconsumed_eq_drop : ∀ (pks : List InputPacket) (h : Handoff),
    (runPackets h pks).unconsumed = pks.drop (runPackets h pks).attempted := by
  intro pks
  induction pks with
  | nil => intro h; rfl
  | cons pk rest ih =>
    intro h
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn]
      rfl
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn]
      exact ih h'

/-- **The executed packets are exactly the attempted prefix**, in order. -/
theorem runPackets_stages_packets : ∀ (pks : List InputPacket) (h : Handoff),
    (runPackets h pks).stages.map Prod.snd = pks.take (runPackets h pks).attempted := by
  intro pks
  induction pks with
  | nil => intro h; rfl
  | cons pk rest ih =>
    intro h
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn]
      rfl
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn]
      show pk :: (runPackets h' rest).stages.map Prod.snd = pk :: rest.take (runPackets h' rest).attempted
      rw [ih h']

/-- **A run that did not stop consumed every packet with a hand-off**: n packets, n advances, n attempts. -/
theorem runPackets_not_stopped (pks : List InputPacket) (h : Handoff) (hst : (runPackets h pks).stopped = false) :
    (runPackets h pks).advances = pks.length ∧ (runPackets h pks).attempted = pks.length ∧
      (runPackets h pks).unconsumed = [] := by
  have hu := (runPackets h pks).unconsumed_of_not_stopped hst
  have hc := runPackets_attempted_add_unconsumed pks h
  have ha := (runPackets h pks).attempted_eq
  rw [hu] at hc
  rw [hst] at ha
  have hc' : (runPackets h pks).attempted = pks.length := hc
  have ha' : (runPackets h pks).attempted = (runPackets h pks).advances := ha
  exact ⟨ha'.symm.trans hc', hc', hu⟩

end RunCounts

/-! ## The chain of produced records -/

section Chain

/-- **The hand-off reached after k advances is the terminal hand-off of the k-link chain of the records produced
so far**, from the starting hand-off's record and oracles: its state is `chainRecord`, its oracles are
`chainRotor`/`chainVis` — the nested adapters. -/
theorem PacketTrace.reached_chain : ∀ {h : Handoff} (t : PacketTrace h) (k : Nat) (h' : Handoff),
    t.reached k = some h' → h' = chainHandoff h.state h.rotor h.vis (t.records.take k) h'.presentation
  | _, .nil _, 0, _, he => by cases he; rfl
  | _, .nil _, _ + 1, _, he => by cases he
  | _, .stop _ _ _ _, 0, _, he => by cases he; rfl
  | _, .stop _ _ _ _, _ + 1, _, he => by cases he
  | _, .step _ _ _ _ _, 0, _, he => by cases he; rfl
  | h, .step _ pk h₁ hs t, k + 1, h', he => by
    obtain ⟨_, _, _, _, P, hok, _, rfl⟩ := (Handoff.next_some_iff h pk h₁).mp hs
    exact t.reached_chain k h' he

/-- The start is reached after zero advances. -/
theorem PacketTrace.reached_zero : ∀ {h : Handoff} (t : PacketTrace h), t.reached 0 = some h
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ _ => rfl

/-- A hand-off is reached after k advances exactly for k ≤ advances. -/
theorem PacketTrace.reached_isSome : ∀ {h : Handoff} (t : PacketTrace h) (k : Nat),
    (t.reached k).isSome = true ↔ k ≤ t.advances
  | _, .nil _, 0 => ⟨fun _ => Nat.le_refl 0, fun _ => rfl⟩
  | _, .nil _, k + 1 => ⟨fun hk => (by cases hk), fun hk => absurd hk (Nat.not_succ_le_zero k)⟩
  | _, .stop _ _ _ _, 0 => ⟨fun _ => Nat.le_refl 0, fun _ => rfl⟩
  | _, .stop _ _ _ _, k + 1 => ⟨fun hk => (by cases hk), fun hk => absurd hk (Nat.not_succ_le_zero k)⟩
  | _, .step _ _ _ _ t, 0 => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _, .step _ _ _ _ t, k + 1 => by
    show (t.reached k).isSome = true ↔ k + 1 ≤ t.advances + 1
    rw [t.reached_isSome k]
    omega

/-- The final hand-off is the one reached after all the advances. -/
theorem PacketTrace.reached_advances : ∀ {h : Handoff} (t : PacketTrace h), t.reached t.advances = some t.final
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ => rfl
  | _, .step _ _ _ _ t => t.reached_advances

/-- The k-th produced hand-off is the one reached after k + 1 advances. -/
theorem PacketTrace.reached_succ_handoffs : ∀ {h : Handoff} (t : PacketTrace h) (k : Nat) (hk : k < t.handoffs.length),
    t.reached (k + 1) = some t.handoffs[k]
  | _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .stop _ _ _ _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .step _ _ h' _ t, 0, _ => by
    show t.reached 0 = some h'
    exact t.reached_zero
  | _, .step _ _ _ _ t, k + 1, hk => t.reached_succ_handoffs k (by
    have : k + 1 < t.handoffs.length + 1 := hk
    omega)

/-- **The final hand-off is the terminal hand-off of the whole chain of produced records.** -/
theorem PacketTrace.final_chain {h : Handoff} (t : PacketTrace h) :
    t.final = chainHandoff h.state h.rotor h.vis t.records t.final.presentation := by
  have e := t.reached_chain t.advances t.final t.reached_advances
  rw [← t.records_length, List.take_length] at e
  exact e

/-- The final state is the chain's terminal record. -/
theorem PacketTrace.final_state_chain {h : Handoff} (t : PacketTrace h) :
    t.final.state = chainRecord h.state t.records := by
  have e := congrArg Handoff.state t.final_chain
  exact e

/-- **The final rotor oracle agrees with `chainRotor` over the produced chain**, pointwise. -/
theorem PacketTrace.final_rotor_chain {h : Handoff} (t : PacketTrace h) (x : Cell) (hx₁ : ¬ t.final.state.Material x)
    (hx₂ : ¬ (chainRecord h.state t.records).Material x) :
    t.final.rotor ⟨x, hx₁⟩ = chainRotor h.state h.rotor t.records ⟨x, hx₂⟩ :=
  Handoff.rotor_apply_of_eq t.final_chain x hx₁ hx₂

/-- **The final visitedness oracle agrees with `chainVis` over the produced chain**, pointwise. -/
theorem PacketTrace.final_vis_chain {h : Handoff} (t : PacketTrace h) (u : Cell)
    (hu₁ : ¬ t.final.state.erase.NDom u) (hu₂ : ¬ (chainRecord h.state t.records).erase.NDom u) :
    t.final.vis ⟨u, hu₁⟩ = chainVis h.state h.vis t.records ⟨u, hu₂⟩ :=
  Handoff.vis_apply_of_eq t.final_chain u hu₁ hu₂

/-- **Every produced hand-off is the terminal hand-off of the chain of the records produced up to it.** -/
theorem PacketTrace.handoffs_chain {h : Handoff} (t : PacketTrace h) (k : Nat) (hk : k < t.handoffs.length) :
    t.handoffs[k] = chainHandoff h.state h.rotor h.vis (t.records.take (k + 1)) t.handoffs[k].presentation :=
  t.reached_chain (k + 1) _ (t.reached_succ_handoffs k hk)

/-- The k-th produced hand-off's rotor oracle agrees with `chainRotor` over the first k + 1 records, pointwise. -/
theorem PacketTrace.handoff_rotor_chain {h : Handoff} (t : PacketTrace h) (k : Nat) (hk : k < t.handoffs.length)
    (x : Cell) (hx₁ : ¬ (t.handoffs[k]).state.Material x)
    (hx₂ : ¬ (chainRecord h.state (t.records.take (k + 1))).Material x) :
    (t.handoffs[k]).rotor ⟨x, hx₁⟩ = chainRotor h.state h.rotor (t.records.take (k + 1)) ⟨x, hx₂⟩ :=
  Handoff.rotor_apply_of_eq (t.handoffs_chain k hk) x hx₁ hx₂

/-- The k-th produced hand-off's visitedness oracle agrees with `chainVis` over the first k + 1 records,
pointwise. -/
theorem PacketTrace.handoff_vis_chain {h : Handoff} (t : PacketTrace h) (k : Nat) (hk : k < t.handoffs.length)
    (u : Cell) (hu₁ : ¬ (t.handoffs[k]).state.erase.NDom u)
    (hu₂ : ¬ (chainRecord h.state (t.records.take (k + 1))).erase.NDom u) :
    (t.handoffs[k]).vis ⟨u, hu₁⟩ = chainVis h.state h.vis (t.records.take (k + 1)) ⟨u, hu₂⟩ :=
  Handoff.vis_apply_of_eq (t.handoffs_chain k hk) u hu₁ hu₂

/-- **The fields of each step of a trace**: the produced hand-off's oracles are the reviewed adapters of the
current hand-off's retained oracles, and it is the reviewed hand-off of the stage's own assembled payload. -/
theorem PacketTrace.step_fields (h : Handoff) (pk : InputPacket) (h' : Handoff) (hs : h.next pk = some h') :
    h'.rotor = rotorAdapter h.state h.rotor h'.state ∧ h'.vis = visAdapter h.state h.vis h'.state ∧
      ∃ (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true),
        h' = handoff h.state h.presentation P hok h.rotor h.vis :=
  by
  obtain ⟨hr, hv, _, P, hok, he, _, _⟩ := Handoff.next_fields h pk h' hs
  exact ⟨hr, hv, P, hok, he⟩

end Chain

section RunChain

/-- **Each advance of a run**: the hand-off reached after k + 1 advances was produced by the stage at the
hand-off reached after k advances on the k-th packet — the reviewed hand-off of that stage's own assembled
payload, with the nested adapters of the previous hand-off's oracles. -/
theorem runPackets_reached_succ : ∀ (pks : List InputPacket) (h : Handoff) (k : Nat) (h₂ : Handoff),
    (runPackets h pks).reached (k + 1) = some h₂ →
      ∃ (hk : k < pks.length) (h₁ : Handoff), (runPackets h pks).reached k = some h₁ ∧
        h₁.next (pks[k]'hk) = some h₂ := by
  intro pks
  induction pks with
  | nil => intro h k h₂ he; rw [runPackets_nil] at he; cases he
  | cons pk rest ih =>
    intro h k h₂ he
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn] at he
      cases he
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn] at he ⊢
      cases k with
      | zero =>
        have e : h' = h₂ := by
          have : (runPackets h' rest).reached 0 = some h₂ := he
          rw [PacketTrace.reached_zero] at this
          exact Option.some.inj this
        subst e
        exact ⟨by simp, h, rfl, hn⟩
      | succ k =>
        obtain ⟨hk, h₁, hr, hnx⟩ := ih h' k h₂ he
        exact ⟨by simp; omega, h₁, hr, hnx⟩

/-- A run's stages are run at the hand-offs reached: the k-th executed stage ran at the hand-off reached after
k advances on the k-th packet. -/
theorem runPackets_stage_reached : ∀ (pks : List InputPacket) (h : Handoff) (k : Nat) (hk : k < pks.length)
    (h₁ : Handoff), (runPackets h pks).reached k = some h₁ → k < (runPackets h pks).attempted ∧
      ((runPackets h pks).stages[k]? = some (h₁, pks[k]'hk)) := by
  intro pks
  induction pks with
  | nil => intro h k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons pk rest ih =>
    intro h k hk h₁ he
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn] at he ⊢
      cases k with
      | zero =>
        cases he
        exact ⟨Nat.zero_lt_one, rfl⟩
      | succ k => cases he
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn] at he ⊢
      cases k with
      | zero =>
        cases he
        exact ⟨Nat.succ_pos _, rfl⟩
      | succ k =>
        have hk' : k < rest.length := by
          have : k + 1 < rest.length + 1 := hk
          omega
        obtain ⟨hlt, hget⟩ := ih h' k hk' h₁ he
        exact ⟨Nat.succ_lt_succ hlt, hget⟩

end RunChain

/-! ## The empty list -/

/-- **The empty packet list**: the starting hand-off, zero attempts, zero advances, nothing unconsumed, no
produced hand-off, no event. -/
theorem runPackets_nil_spec (h : Handoff) :
    (runPackets h []).final = h ∧ (runPackets h []).attempted = 0 ∧ (runPackets h []).advances = 0 ∧
      (runPackets h []).unconsumed = [] ∧ (runPackets h []).handoffs = [] ∧ (runPackets h []).stopped = false ∧
      (runPackets h []).stages = [] ∧ (runPackets h []).account = [] := by
  rw [runPackets_nil]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The empty packet list at the original data returns the original record and presentation, with no event and an
empty observation. -/
theorem runPackets_nil_initial (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    (runPackets (Handoff.initial R D o ov) []).final.state = R ∧
      (runPackets (Handoff.initial R D o ov) []).final.presentation = D ∧
      (runPackets (Handoff.initial R D o ov) []).advances = 0 ∧ (runPackets (Handoff.initial R D o ov) []).account = [] ∧
      (runPackets (Handoff.initial R D o ov) []).observe = ⟨.exhausted, []⟩ := by
  rw [runPackets_nil]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## One packet: the reviewed stage and its hand-off -/

/-- **One packet**: one attempt, nothing unconsumed; the stage is `h.stage pk` (the reviewed `stageRun` at the
hand-off); the run hands on exactly what the stage hands on; the account is the stage's footprint. -/
theorem runPackets_single (h : Handoff) (pk : InputPacket) :
    (runPackets h [pk]).stages = [(h, pk)] ∧ (runPackets h [pk]).attempted = 1 ∧ (runPackets h [pk]).unconsumed = [] ∧
      (runPackets h [pk]).handoffs = (h.next pk).toList ∧ (runPackets h [pk]).final = (h.next pk).getD h ∧
      (runPackets h [pk]).advances = (h.next pk).toList.length ∧ (runPackets h [pk]).stopped = (h.next pk).isNone ∧
      (runPackets h [pk]).account = (h.stage pk).footprint ∧
      (runPackets h [pk]).observe.stages.firstStage = some (h.stage pk).forget := by
  cases hn : h.next pk with
  | none =>
    rw [runPackets_cons_none h pk [] hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some h' =>
    rw [runPackets_cons_some h pk [] h' hn, runPackets_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.append_nil _, rfl⟩

/-- **One packet at the original data** is the reviewed `stageRun` and its reviewed `handoffResult`. -/
theorem runPackets_single_initial (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk : InputPacket) :
    (Handoff.initial R D o ov).stage pk = stageRun R D o ov pk ∧
      (runPackets (Handoff.initial R D o ov) [pk]).handoffs = ((stageRun R D o ov pk).handoffResult o ov).toList ∧
      (runPackets (Handoff.initial R D o ov) [pk]).account = (stageRun R D o ov pk).footprint ∧
      (runPackets (Handoff.initial R D o ov) [pk]).attempted = 1 ∧
      (runPackets (Handoff.initial R D o ov) [pk]).unconsumed = [] ∧
      (runPackets (Handoff.initial R D o ov) [pk]).observe.stages.firstStage = some (stageRun R D o ov pk).forget := by
  obtain ⟨_, ha, hu, hh, _, _, _, hacc, hfirst⟩ := runPackets_single (Handoff.initial R D o ov) pk
  exact ⟨rfl, hh, hacc, ha, hu, hfirst⟩

/-! ## Two packets: the reviewed two-stage composition -/

/-- **The projection of an observation to the reviewed two-stage observation**: a stop at the first stage, or the
first stage, its produced record and presentation and the second stage; nothing when fewer than two stages would
have to be read (an exhausted list, or a first advance followed by an exhausted list). -/
def PacketObservation.toTwoStage {R : StoredArcState} {D : List Cell} (ob : PacketObservation R D) :
    Option (TwoStageObservation R D) :=
  match ob.stages with
  | .exhausted => none
  | .stopped s => some (.stopped s ob.account)
  | .advanced s R' D' next =>
    match next with
    | .exhausted => none
    | .stopped s2 => some (.continued s R' D' s2 ob.account)
    | .advanced s2 _ _ _ => some (.continued s R' D' s2 ob.account)

section Two
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket)

/-- **The shape of a two-packet run**, branch by branch: the first stage hands nothing on (one attempt, the second
packet unconsumed); or it hands on H and the second stage at H hands nothing on (two attempts, one advance); or
both hand on (two attempts, two advances). -/
theorem runPackets_two_cases :
    ((stageRun R D o ov pk1).handoffResult o ov = none ∧
        ∃ hn, runPackets (Handoff.initial R D o ov) [pk1, pk2] = .stop (Handoff.initial R D o ov) pk1 hn [pk2]) ∨
      (∃ H, (stageRun R D o ov pk1).handoffResult o ov = some H ∧ H.next pk2 = none ∧
        ∃ hs hn, runPackets (Handoff.initial R D o ov) [pk1, pk2] =
          .step (Handoff.initial R D o ov) pk1 H hs (.stop H pk2 hn [])) ∨
      (∃ H H₂, (stageRun R D o ov pk1).handoffResult o ov = some H ∧ H.next pk2 = some H₂ ∧
        ∃ hs hs₂, runPackets (Handoff.initial R D o ov) [pk1, pk2] =
          .step (Handoff.initial R D o ov) pk1 H hs (.step H pk2 H₂ hs₂ (.nil H₂))) := by
  rcases Option.eq_none_or_eq_some ((Handoff.initial R D o ov).next pk1) with hn | ⟨H, hn⟩
  · exact Or.inl ⟨hn, hn, runPackets_cons_none _ pk1 [pk2] hn⟩
  · rcases Option.eq_none_or_eq_some (H.next pk2) with hn2 | ⟨H₂, hn2⟩
    · refine Or.inr (Or.inl ⟨H, hn, hn2, hn, hn2, ?_⟩)
      rw [runPackets_cons_some _ pk1 [pk2] H hn, runPackets_cons_none H pk2 [] hn2]
    · refine Or.inr (Or.inr ⟨H, H₂, hn, hn2, hn, hn2, ?_⟩)
      rw [runPackets_cons_some _ pk1 [pk2] H hn, runPackets_cons_some H pk2 [] H₂ hn2, runPackets_nil]

/-- **The composed account of two packets IS the reviewed two-stage composed footprint**, on every branch. -/
theorem runPackets_two_account :
    (runPackets (Handoff.initial R D o ov) [pk1, pk2]).account = (twoStagePackets R D o ov pk1 pk2).footprint := by
  rcases runPackets_two_cases R D o ov pk1 pk2 with ⟨h1, _, hr⟩ | ⟨H, h1, h2, hs, hn, hr⟩ | ⟨H, H₂, h1, h2, hs, hs₂, hr⟩
  · rw [hr, (twoStagePackets_stopped R D o ov pk1 pk2 h1).2.1]
    rfl
  · rw [hr, (twoStagePackets_handed R D o ov pk1 pk2 H h1).2.1]
    rfl
  · rw [hr, (twoStagePackets_handed R D o ov pk1 pk2 H h1).2.1]
    show (stageRun R D o ov pk1).footprint ++ underlyingEvents R o ov H.state
        ((H.stage pk2).footprint ++ underlyingEvents H.state H.rotor H.vis H₂.state [] _) _ = _
    congr 1
    exact underlyingEvents_congr R o ov H.state _ _ (List.append_nil _) _ _

/-- **The produced hand-offs of two packets are the reviewed first hand-off and the reviewed `secondHandoff`**, as
hand-offs with their retained closures, on every branch. -/
theorem runPackets_two_handoffs :
    (runPackets (Handoff.initial R D o ov) [pk1, pk2]).handoffs[0]? = (stageRun R D o ov pk1).handoffResult o ov ∧
      (runPackets (Handoff.initial R D o ov) [pk1, pk2]).handoffs[1]? = secondHandoff R D o ov pk1 pk2 := by
  rcases runPackets_two_cases R D o ov pk1 pk2 with ⟨h1, _, hr⟩ | ⟨H, h1, h2, hs, hn, hr⟩ | ⟨H, H₂, h1, h2, hs, hs₂, hr⟩
  · rw [hr, secondHandoff_of_stopped R D o ov pk1 pk2 h1, h1]
    exact ⟨rfl, rfl⟩
  · rw [hr, secondHandoff_of_handed R D o ov pk1 pk2 H h1, h1]
    exact ⟨rfl, h2.symm⟩
  · rw [hr, secondHandoff_of_handed R D o ov pk1 pk2 H h1, h1]
    exact ⟨rfl, h2.symm⟩

/-- **The interpreted second target of the reviewed composition is the state of the second produced hand-off.** -/
theorem runPackets_two_state :
    (twoStagePackets R D o ov pk1 pk2).state =
      ((runPackets (Handoff.initial R D o ov) [pk1, pk2]).handoffs[1]?).map Handoff.state := by
  rw [(runPackets_two_handoffs R D o ov pk1 pk2).2]
  exact twoStagePackets_state_secondHandoff R D o ov pk1 pk2

/-- **The observation of two packets projects to the reviewed two-stage observation**, on every branch: the
forgotten first-stage outcome, the handed record and presentation, the forgotten second-stage outcome and the
composed footprint. -/
theorem runPackets_two_observe :
    (runPackets (Handoff.initial R D o ov) [pk1, pk2]).observe.toTwoStage = some (twoStagePackets R D o ov pk1 pk2).observe := by
  rcases runPackets_two_cases R D o ov pk1 pk2 with ⟨h1, _, hr⟩ | ⟨H, h1, h2, hs, hn, hr⟩ | ⟨H, H₂, h1, h2, hs, hs₂, hr⟩
  · have hacc := runPackets_two_account R D o ov pk1 pk2
    rw [hr] at hacc ⊢
    rw [(twoStagePackets_stopped R D o ov pk1 pk2 h1).1]
    show some (TwoStageObservation.stopped (stageRun R D o ov pk1).forget (PacketTrace.stop _ pk1 _ [pk2]).account) =
      some (TwoStageObservation.stopped (stageRun R D o ov pk1).forget (stageRun R D o ov pk1).footprint)
    rfl
  · have hacc := runPackets_two_account R D o ov pk1 pk2
    rw [hr] at hacc ⊢
    rw [(twoStagePackets_handed R D o ov pk1 pk2 H h1).1]
    show some (TwoStageObservation.continued (stageRun R D o ov pk1).forget H.state H.presentation
        (H.stage pk2).forget (PacketTrace.step _ pk1 H hs (.stop H pk2 hn [])).account) = _
    rw [hacc, (twoStagePackets_handed R D o ov pk1 pk2 H h1).2.1]
    rfl
  · have hacc := runPackets_two_account R D o ov pk1 pk2
    rw [hr] at hacc ⊢
    rw [(twoStagePackets_handed R D o ov pk1 pk2 H h1).1]
    show some (TwoStageObservation.continued (stageRun R D o ov pk1).forget H.state H.presentation
        (H.stage pk2).forget (PacketTrace.step _ pk1 H hs (.step H pk2 H₂ hs₂ (.nil H₂))).account) = _
    rw [hacc, (twoStagePackets_handed R D o ov pk1 pk2 H h1).2.1]
    rfl

/-- The first stage of two packets is the reviewed first stage, on every branch. -/
theorem runPackets_two_first :
    (runPackets (Handoff.initial R D o ov) [pk1, pk2]).observe.stages.firstStage =
      some (twoStagePackets R D o ov pk1 pk2).observe.first := by
  rw [TwoStagePacketOutput.observe_first, twoStagePackets_first]
  rcases runPackets_two_cases R D o ov pk1 pk2 with ⟨h1, _, hr⟩ | ⟨H, h1, h2, hs, hn, hr⟩ | ⟨H, H₂, h1, h2, hs, hs₂, hr⟩
  · rw [hr]; rfl
  · rw [hr]; rfl
  · rw [hr]; rfl

end Two

/-! ## Later packets after a stop are never inspected -/

/-- Append packets to the retained unconsumed suffix of a stopped trace (nothing else changes). -/
def PacketTrace.appendRest : {h : Handoff} → PacketTrace h → List InputPacket → PacketTrace h
  | _, .nil h, _ => .nil h
  | _, .stop h pk hn rest, l => .stop h pk hn (rest ++ l)
  | _, .step h pk h' hs t, l => .step h pk h' hs (t.appendRest l)

/-- **Later packets are not inspected after a stop**: when the run on `l₁` stops, the run on `l₁ ++ l₂` is the run
on `l₁`, with `l₂` appended to the unconsumed suffix — no packet of `l₂` reaches `stageRun`. -/
theorem runPackets_append_of_stopped : ∀ (l₁ l₂ : List InputPacket) (h : Handoff),
    (runPackets h l₁).stopped = true → runPackets h (l₁ ++ l₂) = (runPackets h l₁).appendRest l₂ := by
  intro l₁ l₂
  induction l₁ with
  | nil => intro h hst; rw [runPackets_nil] at hst; cases hst
  | cons pk rest ih =>
    intro h hst
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn]
      show runPackets h (pk :: (rest ++ l₂)) = _
      rw [runPackets_cons_none h pk (rest ++ l₂) hn]
      rfl
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn] at hst ⊢
      show runPackets h (pk :: (rest ++ l₂)) = _
      rw [runPackets_cons_some h pk (rest ++ l₂) h' hn, ih h' hst]
      rfl

section AppendRest
variable {h : Handoff}

theorem PacketTrace.appendRest_executed : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).executed = t.executed
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => by
    show ExecutedStages.advanced _ _ _ (t.appendRest l).executed = ExecutedStages.advanced _ _ _ t.executed
    rw [t.appendRest_executed l]

theorem PacketTrace.appendRest_account : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).account = t.account
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step h pk h' _ t, l =>
    congrArg ((h.stage pk).footprint ++ ·)
      (underlyingEvents_congr h.state h.rotor h.vis h'.state _ _ (t.appendRest_account l) _ _)

/-- Appending to the unconsumed suffix leaves the executed observation unchanged. -/
theorem PacketTrace.appendRest_observe (t : PacketTrace h) (l : List InputPacket) : (t.appendRest l).observe = t.observe := by
  show PacketObservation.mk (t.appendRest l).executed (t.appendRest l).account = PacketObservation.mk t.executed t.account
  rw [t.appendRest_executed l, t.appendRest_account l]

theorem PacketTrace.appendRest_stages : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).stages = t.stages
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => congrArg (_ :: ·) (t.appendRest_stages l)

theorem PacketTrace.appendRest_handoffs : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).handoffs = t.handoffs
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => congrArg (_ :: ·) (t.appendRest_handoffs l)

theorem PacketTrace.appendRest_final : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).final = t.final
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => t.appendRest_final l

theorem PacketTrace.appendRest_attempted : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).attempted = t.attempted
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => congrArg (· + 1) (t.appendRest_attempted l)

theorem PacketTrace.appendRest_advances : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    (t.appendRest l).advances = t.advances
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _, _ => rfl
  | _, .step _ _ _ _ t, l => congrArg (· + 1) (t.appendRest_advances l)

/-- The only retained metadata about the unused tail: the unconsumed suffix grows by it. -/
theorem PacketTrace.appendRest_unconsumed : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket),
    t.stopped = true → (t.appendRest l).unconsumed = t.unconsumed ++ l
  | _, .nil _, _, hst => by cases hst
  | _, .stop _ _ _ _, _, _ => rfl
  | _, .step _ _ _ _ t, l, hst => t.appendRest_unconsumed l hst

end AppendRest

/-- **Unused-tail noninterference for the executed observation**: after a stop, the executed observation —
executed stages, produced records and presentations, account — does not depend on the packets after it. -/
theorem runPackets_append_stopped_observe (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runPackets h l₁).stopped = true) : (runPackets h (l₁ ++ l₂)).observe = (runPackets h l₁).observe := by
  rw [runPackets_append_of_stopped l₁ l₂ h hst]
  exact (runPackets h l₁).appendRest_observe l₂

/-- The retained metadata about the unused tail, stated separately: the unconsumed suffix. -/
theorem runPackets_append_stopped_unconsumed (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runPackets h l₁).stopped = true) :
    (runPackets h (l₁ ++ l₂)).unconsumed = (runPackets h l₁).unconsumed ++ l₂ := by
  rw [runPackets_append_of_stopped l₁ l₂ h hst]
  exact (runPackets h l₁).appendRest_unconsumed l₂ hst

/-- **Two different tails after a stop give the same executed observation, the same executed stages and the same
produced hand-offs.** -/
theorem runPackets_suffix_not_inspected (l₁ l₂ l₂' : List InputPacket) (h : Handoff)
    (hst : (runPackets h l₁).stopped = true) :
    (runPackets h (l₁ ++ l₂)).observe = (runPackets h (l₁ ++ l₂')).observe ∧
      (runPackets h (l₁ ++ l₂)).stages = (runPackets h (l₁ ++ l₂')).stages ∧
      (runPackets h (l₁ ++ l₂)).handoffs = (runPackets h (l₁ ++ l₂')).handoffs := by
  rw [runPackets_append_of_stopped l₁ l₂ h hst, runPackets_append_of_stopped l₁ l₂' h hst,
    PacketTrace.appendRest_observe, PacketTrace.appendRest_observe, PacketTrace.appendRest_stages,
    PacketTrace.appendRest_stages, PacketTrace.appendRest_handoffs, PacketTrace.appendRest_handoffs]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Continuation after a successful prefix -/

/-- **Graft a continuation at the leaf of a trace**: the continuation is a trace from the trace's FINAL hand-off;
a stopped trace is not extended. -/
def PacketTrace.graft : {h : Handoff} → (t : PacketTrace h) → PacketTrace t.final → PacketTrace h
  | _, .nil _, t' => t'
  | _, .stop h pk hn rest, _ => .stop h pk hn rest
  | _, .step h pk h' hs t, t' => .step h pk h' hs (t.graft t')

/-- **The prefix law**: after a prefix whose run did not stop, the run on `l₁ ++ l₂` is the prefix's trace with the
run on `l₂` FROM THE PREFIX'S FINAL HAND-OFF grafted at its leaf. As an equation between pure-function values it
says nothing about evaluation; its content is that the continuation starts at the prefix's final hand-off, with
its retained nested oracles (the captured form, which keeps the prefix's stored outcomes, is
`runCaptured_append_of_complete`). -/
theorem runPackets_append_of_complete : ∀ (l₁ l₂ : List InputPacket) (h : Handoff),
    (runPackets h l₁).stopped = false →
    runPackets h (l₁ ++ l₂) = (runPackets h l₁).graft (runPackets (runPackets h l₁).final l₂) := by
  intro l₁ l₂
  induction l₁ with
  | nil => intro h _; rfl
  | cons pk rest ih =>
    intro h hst
    cases hn : h.next pk with
    | none =>
      rw [runPackets_cons_none h pk rest hn] at hst
      cases hst
    | some h' =>
      rw [runPackets_cons_some h pk rest h' hn] at hst
      show runPackets h (pk :: (rest ++ l₂)) = _
      rw [runPackets_cons_some h pk (rest ++ l₂) h' hn, ih h' hst, runPackets_cons_some h pk rest h' hn]
      rfl

section Graft

theorem PacketTrace.graft_attempted : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').attempted = t.attempted + t'.attempted
  | _, .nil _, t', _ => (Nat.zero_add _).symm
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => by
    show (t.graft t').attempted + 1 = t.attempted + 1 + t'.attempted
    rw [t.graft_attempted t' hst]
    exact Nat.add_right_comm _ _ _

theorem PacketTrace.graft_advances : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').advances = t.advances + t'.advances
  | _, .nil _, t', _ => (Nat.zero_add _).symm
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => by
    show (t.graft t').advances + 1 = t.advances + 1 + t'.advances
    rw [t.graft_advances t' hst]
    exact Nat.add_right_comm _ _ _

theorem PacketTrace.graft_handoffs : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').handoffs = t.handoffs ++ t'.handoffs
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ h' _ t, t', hst => congrArg (h' :: ·) (t.graft_handoffs t' hst)

theorem PacketTrace.graft_records {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final) (hst : t.stopped = false) :
    (t.graft t').records = t.records ++ t'.records := by
  unfold PacketTrace.records
  rw [t.graft_handoffs t' hst, List.map_append]

theorem PacketTrace.graft_stages : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').stages = t.stages ++ t'.stages
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => congrArg (_ :: ·) (t.graft_stages t' hst)

theorem PacketTrace.graft_final : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').final = t'.final
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => t.graft_final t' hst

theorem PacketTrace.graft_stopped : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').stopped = t'.stopped
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => t.graft_stopped t' hst

theorem PacketTrace.graft_unconsumed : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final),
    t.stopped = false → (t.graft t').unconsumed = t'.unconsumed
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ t, t', hst => t.graft_unconsumed t' hst

end Graft

/-! ## The prefix's hand-offs are the longer run's first hand-offs -/

theorem PacketTrace.appendRest_reached : ∀ {h : Handoff} (t : PacketTrace h) (l : List InputPacket) (k : Nat),
    (t.appendRest l).reached k = t.reached k
  | _, .nil _, _, 0 => rfl
  | _, .nil _, _, _ + 1 => rfl
  | _, .stop _ _ _ _, _, 0 => rfl
  | _, .stop _ _ _ _, _, _ + 1 => rfl
  | _, .step _ _ _ _ _, _, 0 => rfl
  | _, .step _ _ _ _ t, l, k + 1 => t.appendRest_reached l k

theorem PacketTrace.graft_reached : ∀ {h : Handoff} (t : PacketTrace h) (t' : PacketTrace t.final) (k : Nat),
    t.stopped = false → k ≤ t.advances → (t.graft t').reached k = t.reached k
  | _, .nil _, t', 0, _, _ => t'.reached_zero
  | _, .nil _, _, _ + 1, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | _, .stop _ _ _ _, _, _, hst, _ => by cases hst
  | _, .step _ _ _ _ _, _, 0, _, _ => rfl
  | _, .step _ _ _ _ t, t', k + 1, hst, hk => t.graft_reached t' k hst (Nat.le_of_succ_le_succ hk)

/-- **Whatever the later packets do, the hand-offs a prefix reached are reached by the longer run, at the same
positions** — later failures included. -/
theorem runPackets_reached_prefix (l₁ l₂ : List InputPacket) (h : Handoff) (k : Nat) (h' : Handoff)
    (he : (runPackets h l₁).reached k = some h') : (runPackets h (l₁ ++ l₂)).reached k = some h' := by
  cases hst : (runPackets h l₁).stopped with
  | true =>
    rw [runPackets_append_of_stopped l₁ l₂ h hst, PacketTrace.appendRest_reached]
    exact he
  | false =>
    have hk : k ≤ (runPackets h l₁).advances := ((runPackets h l₁).reached_isSome k).mp (by rw [he]; rfl)
    rw [runPackets_append_of_complete l₁ l₂ h hst, PacketTrace.graft_reached _ _ k hst hk]
    exact he

/-- The hand-offs produced by a prefix open the hand-offs produced by the longer run. -/
theorem runPackets_handoffs_prefix (l₁ l₂ : List InputPacket) (h : Handoff) :
    (runPackets h l₁).handoffs <+: (runPackets h (l₁ ++ l₂)).handoffs := by
  cases hst : (runPackets h l₁).stopped with
  | true =>
    rw [runPackets_append_of_stopped l₁ l₂ h hst, PacketTrace.appendRest_handoffs]
    exact List.prefix_refl _
  | false =>
    rw [runPackets_append_of_complete l₁ l₂ h hst, PacketTrace.graft_handoffs _ _ hst]
    exact List.prefix_append _ _

end TurmiteLean.Parity
