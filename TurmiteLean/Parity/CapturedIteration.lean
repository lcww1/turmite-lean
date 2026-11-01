import TurmiteLean.Parity.PacketIteration

/-!
# Captured stage outcomes in the finite packet-driven iteration: the captured trace and its runner, receipts with
execution provenance, the structural projections, and the erasure to the reviewed `PacketTrace`

Review correction of `PacketIteration.lean`. Its `PacketTrace` stores, for each attempted stage, the hand-off, the
packet and the transition equation (`h.next pk = none` or `h.next pk = some h'`), but no `StageOutcome` value; its
accounting projections evaluate `h.stage pk` again. This module adds a refinement layer under NEW names; no existing
definition or statement is changed.

* **The captured trace** (`CapturedTrace`): `nil` (the list is exhausted), `stop` (the hand-off, the packet, the
  STORED outcome `out`, the provenance `hout : h.stage pk = out`, the proof that `out` hands nothing on, and the
  unconsumed suffix) and `step` (the hand-off, the packet, the stored outcome, its provenance, the produced hand-off
  with the proof that it is the stored outcome's reviewed `handoffResult`, and the continuation). The provenance is a
  record of the runner's own computation, not a semantic correctness premise.
* **The runner** (`runCaptured`): structural recursion on the finite packet list. At each packet the stage outcome
  is computed ONCE and bound (`match hout : h.stage pk with | out => …`), the reviewed `handoffResult` is computed
  from the BOUND value, and the bound value is stored in the `stop` or the `step` constructor; the recursion on the
  remaining packets happens only in the branch that produced a hand-off. It is not defined through `runPackets`.
  Unfolding lemmas: `runCaptured_nil`, `runCaptured_cons_none`, `runCaptured_cons_some`, `runCaptured_cons`.
* **Every branch**: a packet-shape failure, a pipeline stop and a completed outcome whose assembly is not
  `assembled` stop the run with that outcome stored (`runCaptured_cons_shapeFailure`,
  `runCaptured_cons_pipelineStop`, `runCaptured_cons_not_assembled`); a completed and assembled outcome advances to
  the reviewed hand-off of its own payload (`runCaptured_cons_assembled`); the stored outcome of every stop is one
  of the three failure kinds (`CapturedTrace.stop_cases`, through the new `StageOutcome.handoffResult_none_iff`),
  and the stored outcome of every step carries the produced payload, presentation and nested oracles
  (`CapturedTrace.step_fields`, `CapturedTrace.payloads_presentations`).
* **Receipts** (`StageReceipt`: the hand-off, the packet, the stored outcome and its provenance;
  `CapturedTrace.receipts`, `CapturedTrace.failure`, `CapturedTrace.firstReceipt`): every attempted stage, failed
  stages included, in order (`CapturedTrace.receipts_length`).
* **Projections and counts** (`CapturedTrace.attempted`, `advances`, `unconsumed`, `stopped`, `handoffs`, `records`,
  `produced`, `final`, `lastHandoff`, `stages`, `failedAt`, `reached`, `payloads`), kept distinct
  (`CapturedTrace.attempted_eq`, `runCaptured_attempted_add_unconsumed`, `runCaptured_unconsumed_eq_drop`).
* **Erasure** (`CapturedTrace.erase`): the reviewed `PacketTrace` with the same hand-offs, packets and suffixes, its
  transition equations obtained from the stored provenance by `Handoff.next_eq_of_captured` (a proof transport;
  no stage is evaluated). `erase_runCaptured`: erasing the captured runner IS `runPackets` on the same hand-off and
  packet list. Every structural projection agrees with the erased trace's (`CapturedTrace.attempted_erase`, …
  `CapturedTrace.reached_erase`), and every stored outcome is the reviewed stage at its hand-off and packet
  (`CapturedTrace.receipts_eq_stages`, `runCaptured_receipts`).
* **The chain of produced records**, unused tails and continuation (`CapturedTrace.reached_chain`,
  `CapturedTrace.final_chain`, `CapturedTrace.appendRest`, `runCaptured_append_of_stopped`, `CapturedTrace.graft`,
  `runCaptured_append_of_complete`, `CapturedTrace.graft_receipts`): the continuation starts from the prefix's
  actual final hand-off and the prefix's stored outcomes are retained.

The accounting and observation projections read from the stored outcomes are in `CapturedProjections.lean`; the
transferred guarantees are in `CapturedTransfer.lean`. Not claimed: executable extraction, machine-level
evaluation counts or runtime costs; execution on any trajectory or any packet population; infinite iteration;
automatic budgets; joint caches or vectors; residual elimination; Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The reviewed hand-off of a stored outcome -/

/-- **Execution provenance gives the reviewed transition**: when `out` IS the stage at `h` on `pk`, the reviewed
`Handoff.next` is the `handoffResult` of `out`. A proof transport only. -/
theorem Handoff.next_eq_of_captured {h : Handoff} {pk : InputPacket}
    {out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)}
    (hout : h.stage pk = out) : h.next pk = out.handoffResult h.rotor h.vis := by
  subst hout
  rfl

/-- **An outcome hands nothing on** exactly on a packet-shape failure, a pipeline stop, or a completed outcome whose
assembly is not `assembled` (for any outcome, at any oracles). -/
theorem StageOutcome.handoffResult_none_iff {R : StoredArcState} {D : List Cell} {α : Type}
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (out : StageOutcome R D α) :
    out.handoffResult o ov = none ↔
      (∃ sf, out.shapeFailure = some sf) ∨ (∃ ps, out.pipelineStop = some ps) ∨
      (∃ (s : α) (c : Capture11) (res : Node11Result) (asm : TargetOutput R D),
        out = .completed s c res asm ∧ asm.isAssembled = false) := by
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

/-- The assembled payload of a completed outcome, read off its stored assembly (pattern matching only). -/
def StageOutcome.payload {R : StoredArcState} {D : List Cell} {α : Type} : StageOutcome R D α → Option TargetPayload
  | .completed _ _ _ (.assembled _ P _) => some P
  | _ => none

/-! ## The captured trace -/

/-- **The trace of a finite packet-driven iteration with every stage outcome stored.** `nil`: the packet list is
exhausted at this hand-off. `stop`: the stage at this hand-off on `pk` produced the stored outcome `out` (with the
provenance `hout : h.stage pk = out`), which hands nothing on, and `rest` is the unconsumed suffix. `step`: the stage
produced the stored outcome `out` (with its provenance), whose reviewed `handoffResult` is `h'`, and the iteration
continues from `h'`. -/
inductive CapturedTrace : Handoff → Type where
  | nil (h : Handoff) : CapturedTrace h
  | stop (h : Handoff) (pk : InputPacket)
      (out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis))
      (hout : h.stage pk = out) (hn : out.handoffResult h.rotor h.vis = none) (rest : List InputPacket) :
      CapturedTrace h
  | step (h : Handoff) (pk : InputPacket)
      (out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis))
      (hout : h.stage pk = out) (h' : Handoff) (hs : out.handoffResult h.rotor h.vis = some h')
      (t : CapturedTrace h') : CapturedTrace h

/-- **The captured runner.** Structural recursion on the finite packet list. The stage outcome at the current
hand-off is bound once, with its provenance equation; the reviewed `handoffResult` is computed from that bound
value; the bound value is stored in the `stop` or the `step` constructor; the remaining packets are consumed only
after a produced hand-off. -/
noncomputable def runCaptured : (h : Handoff) → List InputPacket → CapturedTrace h
  | h, [] => .nil h
  | h, pk :: rest =>
    match hout : h.stage pk with
    | out =>
      match hres : out.handoffResult h.rotor h.vis with
      | none => .stop h pk out hout hres rest
      | some h' => .step h pk out hout h' hres (runCaptured h' rest)

theorem runCaptured_nil (h : Handoff) : runCaptured h [] = .nil h := by
  rw [runCaptured]

/-- A stage that hands nothing on stops the captured run, storing its outcome. -/
theorem runCaptured_cons_none (h : Handoff) (pk : InputPacket) (rest : List InputPacket)
    (hn : (h.stage pk).handoffResult h.rotor h.vis = none) :
    runCaptured h (pk :: rest) = .stop h pk (h.stage pk) rfl hn rest := by
  rw [runCaptured]
  split
  split
  · rfl
  · rename_i h' hs
    rw [hn] at hs
    cases hs

/-- A stage that hands on `h'` advances the captured run to `h'`, storing its outcome. -/
theorem runCaptured_cons_some (h : Handoff) (pk : InputPacket) (rest : List InputPacket) (h' : Handoff)
    (hs : (h.stage pk).handoffResult h.rotor h.vis = some h') :
    runCaptured h (pk :: rest) = .step h pk (h.stage pk) rfl h' hs (runCaptured h' rest) := by
  rw [runCaptured]
  split
  split
  · rename_i hn
    rw [hs] at hn
    cases hn
  · rename_i h'' hs'
    have e : h'' = h' := Option.some.inj (hs'.symm.trans hs)
    subst e
    rfl

/-- **The two shapes of a non-empty captured run**: a stop storing the stage outcome, or an advance storing it. -/
theorem runCaptured_cons (h : Handoff) (pk : InputPacket) (rest : List InputPacket) :
    (∃ hn, runCaptured h (pk :: rest) = .stop h pk (h.stage pk) rfl hn rest) ∨
      ∃ h' hs, runCaptured h (pk :: rest) = .step h pk (h.stage pk) rfl h' hs (runCaptured h' rest) := by
  rcases Option.eq_none_or_eq_some ((h.stage pk).handoffResult h.rotor h.vis) with hn | ⟨h', hs⟩
  · exact Or.inl ⟨hn, runCaptured_cons_none h pk rest hn⟩
  · exact Or.inr ⟨h', hs, runCaptured_cons_some h pk rest h' hs⟩

/-! ## Every branch of a stage -/

section Branches
variable (h : Handoff) (pk : InputPacket) (rest : List InputPacket)

/-- **A packet-shape failure** (at any of the six phases) stops the captured run; the failed outcome is stored. -/
theorem runCaptured_cons_shapeFailure (sf : ShapeFailure) (hsf : (h.stage pk).shapeFailure = some sf) :
    ∃ hn, runCaptured h (pk :: rest) = .stop h pk (h.stage pk) rfl hn rest :=
  ⟨_, runCaptured_cons_none h pk rest
    ((StageOutcome.handoffResult_none_iff h.rotor h.vis (h.stage pk)).mpr (Or.inl ⟨sf, hsf⟩))⟩

/-- **A pipeline stop** (at any of the three reviewed gates) stops the captured run; the outcome is stored. -/
theorem runCaptured_cons_pipelineStop (ps : PipelineStop) (hps : (h.stage pk).pipelineStop = some ps) :
    ∃ hn, runCaptured h (pk :: rest) = .stop h pk (h.stage pk) rfl hn rest :=
  ⟨_, runCaptured_cons_none h pk rest
    ((StageOutcome.handoffResult_none_iff h.rotor h.vis (h.stage pk)).mpr (Or.inr (Or.inl ⟨ps, hps⟩)))⟩

/-- **A completed outcome whose assembly is not `assembled`** stops the captured run; the outcome is stored. -/
theorem runCaptured_cons_not_assembled (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11)
    (res : Node11Result) (asm : TargetOutput h.state h.presentation) (hc : h.stage pk = .completed s c res asm)
    (hasm : asm.isAssembled = false) :
    ∃ hn, runCaptured h (pk :: rest) = .stop h pk (h.stage pk) rfl hn rest :=
  ⟨_, runCaptured_cons_none h pk rest
    ((StageOutcome.handoffResult_none_iff h.rotor h.vis (h.stage pk)).mpr (Or.inr (Or.inr ⟨s, c, res, asm, hc, hasm⟩)))⟩

/-- **A completed and assembled outcome** advances the captured run to the reviewed hand-off of its own payload,
with the reviewed adapters of the current hand-off's oracles; the outcome is stored. -/
theorem runCaptured_cons_assembled (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11)
    (res src : Node11Result) (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true)
    (hc : h.stage pk = .completed s c res (.assembled src P hok)) :
    ∃ hs, runCaptured h (pk :: rest) =
      .step h pk (h.stage pk) rfl (handoff h.state h.presentation P hok h.rotor h.vis) hs
        (runCaptured (handoff h.state h.presentation P hok h.rotor h.vis) rest) :=
  ⟨_, runCaptured_cons_some h pk rest _
    ((StageOutcome.handoffResult_some_iff h.rotor h.vis (h.stage pk) _).mpr ⟨s, c, res, src, P, hok, hc, rfl⟩)⟩

end Branches

/-- **The stored outcome of a stop is one of the three failure kinds**: a packet-shape failure, a pipeline stop, or
a completed outcome whose assembly is not `assembled`. -/
theorem CapturedTrace.stop_cases (h : Handoff)
    (out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis))
    (hn : out.handoffResult h.rotor h.vis = none) :
    (∃ sf, out.shapeFailure = some sf) ∨ (∃ ps, out.pipelineStop = some ps) ∨
      (∃ (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11) (res : Node11Result)
        (asm : TargetOutput h.state h.presentation), out = .completed s c res asm ∧ asm.isAssembled = false) :=
  (StageOutcome.handoffResult_none_iff h.rotor h.vis out).mp hn

/-- **The stored outcome of a step and the produced hand-off**: the outcome is completed and assembled with a
payload `P`; the produced hand-off is the reviewed `handoff` of that payload — its state the assembled record, its
presentation `nextPresentation P` (which presents it), its oracles the reviewed adapters of the current hand-off's
retained oracles (nested, never a direct adapter of an earlier record). -/
theorem CapturedTrace.step_fields (h : Handoff)
    (out : StageOutcome h.state h.presentation (StageInputs h.state h.presentation h.rotor h.vis)) (h' : Handoff)
    (hs : out.handoffResult h.rotor h.vis = some h') :
    ∃ (s : StageInputs h.state h.presentation h.rotor h.vis) (c : Capture11) (res src : Node11Result)
      (P : TargetPayload) (hok : targetAvailable h.state h.presentation P = true),
      out = .completed s c res (.assembled src P hok) ∧ out.payload = some P ∧
        h' = handoff h.state h.presentation P hok h.rotor h.vis ∧
        h'.state = targetState h.state h.presentation P hok ∧ h'.presentation = nextPresentation P ∧
        h'.rotor = rotorAdapter h.state h.rotor h'.state ∧ h'.vis = visAdapter h.state h.vis h'.state ∧
        PresentsOld h'.state h'.presentation := by
  obtain ⟨s, c, res, src, P, hok, rfl, rfl⟩ := (StageOutcome.handoffResult_some_iff h.rotor h.vis out h').mp hs
  exact ⟨s, c, res, src, P, hok, rfl, rfl, rfl, rfl, rfl, rfl, rfl, presentsOld_targetState _ _ P hok⟩

/-! ## Receipts -/

/-- **The receipt of an attempted stage**: the hand-off it ran at, its packet, the STORED outcome and the
provenance equation identifying the stored outcome with the reviewed stage at that hand-off and packet. -/
structure StageReceipt where
  start : Handoff
  packet : InputPacket
  outcome : StageOutcome start.state start.presentation (StageInputs start.state start.presentation start.rotor start.vis)
  provenance : start.stage packet = outcome

/-- The stage of a receipt: its hand-off and its packet. -/
def StageReceipt.stage (r : StageReceipt) : Handoff × InputPacket := (r.start, r.packet)

/-- The oracle-free data of a receipt: the record and presentation it ran at, and the stored outcome with its
decoded inputs forgotten. -/
def StageReceipt.observed (r : StageReceipt) : (p : StoredArcState × List Cell) × StageOutcome p.1 p.2 Unit :=
  ⟨r.start.observed, r.outcome.forget⟩

/-- A receipt is determined by its stage: the stored outcome IS the reviewed stage at its hand-off and packet. -/
theorem StageReceipt.eq_stage (r : StageReceipt) : r = ⟨r.start, r.packet, r.start.stage r.packet, rfl⟩ := by
  cases r with
  | mk start packet outcome provenance =>
    subst provenance
    rfl

/-! ## Projections of a captured trace -/

/-- The number of stages run: one per advance, plus the failed stage of a stop. -/
def CapturedTrace.attempted : {h : Handoff} → CapturedTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ _ _ _ _ => 1
  | _, .step _ _ _ _ _ _ t => t.attempted + 1

/-- The number of successful advances (hand-offs produced). -/
def CapturedTrace.advances : {h : Handoff} → CapturedTrace h → Nat
  | _, .nil _ => 0
  | _, .stop _ _ _ _ _ _ => 0
  | _, .step _ _ _ _ _ _ t => t.advances + 1

/-- The packets never decoded: the suffix after the failed stage of a stop; nothing otherwise. -/
def CapturedTrace.unconsumed : {h : Handoff} → CapturedTrace h → List InputPacket
  | _, .nil _ => []
  | _, .stop _ _ _ _ _ rest => rest
  | _, .step _ _ _ _ _ _ t => t.unconsumed

/-- Whether the run ended at a stage that handed nothing on. -/
def CapturedTrace.stopped : {h : Handoff} → CapturedTrace h → Bool
  | _, .nil _ => false
  | _, .stop _ _ _ _ _ _ => true
  | _, .step _ _ _ _ _ _ t => t.stopped

/-- The produced hand-offs, in order, with their retained oracles. -/
def CapturedTrace.handoffs : {h : Handoff} → CapturedTrace h → List Handoff
  | _, .nil _ => []
  | _, .stop _ _ _ _ _ _ => []
  | _, .step _ _ _ _ h' _ t => h' :: t.handoffs

/-- The produced records, in order. -/
def CapturedTrace.records {h : Handoff} (t : CapturedTrace h) : List StoredArcState := t.handoffs.map Handoff.state

/-- The produced observable data (record and presentation), in order. -/
def CapturedTrace.produced {h : Handoff} (t : CapturedTrace h) : List (StoredArcState × List Cell) :=
  t.handoffs.map Handoff.observed

/-- The current hand-off at the end of the run: the last produced one, or the start. -/
def CapturedTrace.final : {h : Handoff} → CapturedTrace h → Handoff
  | _, .nil h => h
  | _, .stop h _ _ _ _ _ => h
  | _, .step _ _ _ _ _ _ t => t.final

/-- The last produced hand-off, if any. -/
def CapturedTrace.lastHandoff {h : Handoff} (t : CapturedTrace h) : Option Handoff := t.handoffs.getLast?

/-- The attempted stages, in order: the hand-off at which each ran and its packet (the failed stage last). -/
def CapturedTrace.stages : {h : Handoff} → CapturedTrace h → List (Handoff × InputPacket)
  | _, .nil _ => []
  | _, .stop h pk _ _ _ _ => [(h, pk)]
  | _, .step h pk _ _ _ _ t => (h, pk) :: t.stages

/-- The stage that stopped the run, if any: its hand-off and packet. -/
def CapturedTrace.failedAt : {h : Handoff} → CapturedTrace h → Option (Handoff × InputPacket)
  | _, .nil _ => none
  | _, .stop h pk _ _ _ _ => some (h, pk)
  | _, .step _ _ _ _ _ _ t => t.failedAt

/-- The hand-off reached after `k` advances (`k ≤ advances`); nothing beyond. -/
def CapturedTrace.reached : {h : Handoff} → CapturedTrace h → Nat → Option Handoff
  | _, .nil h, 0 => some h
  | _, .nil _, _ + 1 => none
  | _, .stop h _ _ _ _ _, 0 => some h
  | _, .stop _ _ _ _ _ _, _ + 1 => none
  | _, .step h _ _ _ _ _ _, 0 => some h
  | _, .step _ _ _ _ _ _ t, k + 1 => t.reached k

/-- **The receipts of the attempted stages**, in order — the stored outcomes with their provenance, the failed
stage's included. -/
def CapturedTrace.receipts : {h : Handoff} → CapturedTrace h → List StageReceipt
  | _, .nil _ => []
  | _, .stop h pk out hout _ _ => [⟨h, pk, out, hout⟩]
  | _, .step h pk out hout _ _ t => ⟨h, pk, out, hout⟩ :: t.receipts

/-- **The failed stage, if the run stopped**: its receipt — the stored failed outcome with its provenance. -/
def CapturedTrace.failure : {h : Handoff} → CapturedTrace h → Option StageReceipt
  | _, .nil _ => none
  | _, .stop h pk out hout _ _ => some ⟨h, pk, out, hout⟩
  | _, .step _ _ _ _ _ _ t => t.failure

/-- The receipt of the first attempted stage, if a stage was run. -/
def CapturedTrace.firstReceipt {h : Handoff} (t : CapturedTrace h) : Option StageReceipt := t.receipts.head?

/-- **The produced payloads**, in order: the assembled payload stored in each advancing stage's outcome. -/
def CapturedTrace.payloads : {h : Handoff} → CapturedTrace h → List TargetPayload
  | _, .nil _ => []
  | _, .stop _ _ _ _ _ _ => []
  | _, .step _ _ out _ _ _ t => out.payload.toList ++ t.payloads

/-! ## Erasure to the reviewed trace -/

/-- **Erasure**: the reviewed `PacketTrace` with the same hand-offs, packets and suffixes; its transition equations
are the stored ones transported through the stored provenance (`Handoff.next_eq_of_captured`). No stage is
evaluated. -/
def CapturedTrace.erase : {h : Handoff} → CapturedTrace h → PacketTrace h
  | _, .nil h => .nil h
  | _, .stop h pk _ hout hn rest => .stop h pk ((Handoff.next_eq_of_captured hout).trans hn) rest
  | _, .step h pk _ hout h' hs t => .step h pk h' ((Handoff.next_eq_of_captured hout).trans hs) t.erase

/-- **Erasing the captured runner gives the reviewed runner** on the same hand-off and packet list. -/
theorem erase_runCaptured : ∀ (pks : List InputPacket) (h : Handoff), (runCaptured h pks).erase = runPackets h pks := by
  intro pks
  induction pks with
  | nil => intro h; rw [runCaptured_nil, runPackets_nil]; rfl
  | cons pk rest ih =>
    intro h
    rcases Option.eq_none_or_eq_some ((h.stage pk).handoffResult h.rotor h.vis) with hn | ⟨h', hs⟩
    · rw [runCaptured_cons_none h pk rest hn, runPackets_cons_none h pk rest hn]
      rfl
    · rw [runCaptured_cons_some h pk rest h' hs, runPackets_cons_some h pk rest h' hs]
      exact congrArg (PacketTrace.step h pk h' hs) (ih h')

section EraseFacts

theorem CapturedTrace.attempted_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.attempted = t.erase.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => congrArg (· + 1) t.attempted_erase

theorem CapturedTrace.advances_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.advances = t.erase.advances
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => congrArg (· + 1) t.advances_erase

theorem CapturedTrace.unconsumed_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.unconsumed = t.erase.unconsumed
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.unconsumed_erase

theorem CapturedTrace.stopped_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.stopped = t.erase.stopped
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.stopped_erase

theorem CapturedTrace.handoffs_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.handoffs = t.erase.handoffs
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ h' _ t => congrArg (h' :: ·) t.handoffs_erase

theorem CapturedTrace.records_erase {h : Handoff} (t : CapturedTrace h) : t.records = t.erase.records :=
  congrArg (List.map Handoff.state) t.handoffs_erase

theorem CapturedTrace.produced_erase {h : Handoff} (t : CapturedTrace h) : t.produced = t.erase.produced :=
  congrArg (List.map Handoff.observed) t.handoffs_erase

/-- The produced presentations agree with the erased trace's. -/
theorem CapturedTrace.presentations_erase {h : Handoff} (t : CapturedTrace h) :
    t.handoffs.map Handoff.presentation = t.erase.handoffs.map Handoff.presentation :=
  congrArg (List.map Handoff.presentation) t.handoffs_erase

theorem CapturedTrace.final_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.final = t.erase.final
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.final_erase

theorem CapturedTrace.lastHandoff_erase {h : Handoff} (t : CapturedTrace h) : t.lastHandoff = t.erase.lastHandoff :=
  congrArg List.getLast? t.handoffs_erase

theorem CapturedTrace.stages_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.stages = t.erase.stages
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step h pk _ _ _ _ t => congrArg ((h, pk) :: ·) t.stages_erase

theorem CapturedTrace.failedAt_erase : ∀ {h : Handoff} (t : CapturedTrace h), t.failedAt = t.erase.failedAt
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.failedAt_erase

theorem CapturedTrace.reached_erase : ∀ {h : Handoff} (t : CapturedTrace h) (k : Nat), t.reached k = t.erase.reached k
  | _, .nil _, 0 => rfl
  | _, .nil _, _ + 1 => rfl
  | _, .stop _ _ _ _ _ _, 0 => rfl
  | _, .stop _ _ _ _ _ _, _ + 1 => rfl
  | _, .step _ _ _ _ _ _ _, 0 => rfl
  | _, .step _ _ _ _ _ _ t, k + 1 => t.reached_erase k

/-- The reached hand-offs as a function of the number of advances. -/
theorem CapturedTrace.reached_eq_erase {h : Handoff} (t : CapturedTrace h) : t.reached = t.erase.reached :=
  funext t.reached_erase

/-- The receipts are the attempted stages with their stored outcomes. -/
theorem CapturedTrace.receipts_stages : ∀ {h : Handoff} (t : CapturedTrace h), t.receipts.map StageReceipt.stage = t.stages
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step h pk _ _ _ _ t => congrArg ((h, pk) :: ·) t.receipts_stages

/-- **Every stored outcome is the reviewed stage at its hand-off and packet**: the receipts are the erased trace's
executed stages with the reviewed stage outcomes (the stored provenance, as one equation of lists). -/
theorem CapturedTrace.receipts_eq_stages : ∀ {h : Handoff} (t : CapturedTrace h),
    t.receipts = t.erase.stages.map (fun s => (⟨s.1, s.2, s.1.stage s.2, rfl⟩ : StageReceipt))
  | _, .nil _ => rfl
  | _, .stop h pk out hout _ _ => by
    subst hout
    rfl
  | _, .step h pk out hout _ _ t => by
    have ih := t.receipts_eq_stages
    subst hout
    exact congrArg ((⟨h, pk, h.stage pk, rfl⟩ : StageReceipt) :: ·) ih

/-- The retained provenance of every stored outcome. -/
theorem CapturedTrace.receipts_provenance {h : Handoff} (t : CapturedTrace h) :
    ∀ r ∈ t.receipts, r.start.stage r.packet = r.outcome :=
  fun r _ => r.provenance

/-- The failed stage's receipt is the erased trace's failed stage with its stored outcome. -/
theorem CapturedTrace.failure_erase : ∀ {h : Handoff} (t : CapturedTrace h),
    t.failure.map StageReceipt.stage = t.erase.failedAt
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.failure_erase

theorem CapturedTrace.erase_nil (h : Handoff) : (CapturedTrace.nil h).erase = .nil h := rfl

end EraseFacts

/-! ## Counts -/

section Counts

theorem CapturedTrace.receipts_length : ∀ {h : Handoff} (t : CapturedTrace h), t.receipts.length = t.attempted
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => congrArg (· + 1) t.receipts_length

theorem CapturedTrace.stages_length {h : Handoff} (t : CapturedTrace h) : t.stages.length = t.attempted := by
  rw [← t.receipts_stages, List.length_map, t.receipts_length]

/-- **Attempted stages are the advances plus the failed stage of a stop.** -/
theorem CapturedTrace.attempted_eq {h : Handoff} (t : CapturedTrace h) : t.attempted = t.advances + t.stopped.toNat := by
  rw [t.attempted_erase, t.advances_erase, t.stopped_erase]
  exact t.erase.attempted_eq

theorem CapturedTrace.advances_le_attempted {h : Handoff} (t : CapturedTrace h) : t.advances ≤ t.attempted := by
  rw [t.attempted_eq]
  exact Nat.le_add_right _ _

theorem CapturedTrace.handoffs_length {h : Handoff} (t : CapturedTrace h) : t.handoffs.length = t.advances := by
  rw [t.handoffs_erase, t.advances_erase]
  exact t.erase.handoffs_length

theorem CapturedTrace.records_length {h : Handoff} (t : CapturedTrace h) : t.records.length = t.advances := by
  unfold CapturedTrace.records
  rw [List.length_map, t.handoffs_length]

theorem CapturedTrace.produced_length {h : Handoff} (t : CapturedTrace h) : t.produced.length = t.advances := by
  unfold CapturedTrace.produced
  rw [List.length_map, t.handoffs_length]

/-- A run that did not stop leaves nothing unconsumed. -/
theorem CapturedTrace.unconsumed_of_not_stopped {h : Handoff} (t : CapturedTrace h) (hst : t.stopped = false) :
    t.unconsumed = [] := by
  rw [t.unconsumed_erase]
  exact t.erase.unconsumed_of_not_stopped (by rw [← t.stopped_erase]; exact hst)

/-- A stopped run has a failed stage, and conversely. -/
theorem CapturedTrace.failure_isSome : ∀ {h : Handoff} (t : CapturedTrace h), t.failure.isSome = t.stopped
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step _ _ _ _ _ _ t => t.failure_isSome

/-- The failed stage's receipt is one of the receipts. -/
theorem CapturedTrace.failure_mem : ∀ {h : Handoff} (t : CapturedTrace h) (r : StageReceipt), t.failure = some r →
    r ∈ t.receipts
  | _, .nil _, _, he => by cases he
  | _, .stop _ _ _ _ _ _, _, he => by
    cases he
    exact List.mem_singleton_self _
  | _, .step _ _ _ _ _ _ t, r, he => List.mem_cons_of_mem _ (t.failure_mem r he)

/-- The stored failed outcome hands nothing on. -/
theorem CapturedTrace.failure_handoffResult : ∀ {h : Handoff} (t : CapturedTrace h) (r : StageReceipt),
    t.failure = some r → r.outcome.handoffResult r.start.rotor r.start.vis = none
  | _, .nil _, _, he => by cases he
  | _, .stop _ _ _ _ hn _, _, he => by
    cases he
    exact hn
  | _, .step _ _ _ _ _ _ t, r, he => t.failure_handoffResult r he

/-- **The stored failed outcome is one of the three failure kinds**: a packet-shape failure, a pipeline stop, or a
completed outcome whose assembly is not `assembled`. -/
theorem CapturedTrace.failure_cases {h : Handoff} (t : CapturedTrace h) (r : StageReceipt) (he : t.failure = some r) :
    (∃ sf, r.outcome.shapeFailure = some sf) ∨ (∃ ps, r.outcome.pipelineStop = some ps) ∨
      (∃ (s : StageInputs r.start.state r.start.presentation r.start.rotor r.start.vis) (c : Capture11)
        (res : Node11Result) (asm : TargetOutput r.start.state r.start.presentation),
        r.outcome = .completed s c res asm ∧ asm.isAssembled = false) :=
  CapturedTrace.stop_cases r.start r.outcome (t.failure_handoffResult r he)

/-- **In a run that did not stop, every stored outcome hands on.** -/
theorem CapturedTrace.receipts_of_not_stopped : ∀ {h : Handoff} (t : CapturedTrace h), t.stopped = false →
    ∀ r ∈ t.receipts, ∃ h', r.outcome.handoffResult r.start.rotor r.start.vis = some h'
  | _, .nil _, _, _, hr => by cases hr
  | _, .stop _ _ _ _ _ _, hst, _, _ => by cases hst
  | _, .step _ _ _ _ h' hs t, hst, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨h', hs⟩
    · exact t.receipts_of_not_stopped hst r hr

theorem CapturedTrace.payloads_length : ∀ {h : Handoff} (t : CapturedTrace h), t.payloads.length = t.advances
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step h _ out _ h' hs t => by
    have ih := t.payloads_length
    obtain ⟨_, _, _, _, P, _, _, hp, _⟩ := CapturedTrace.step_fields h out h' hs
    show (out.payload.toList ++ t.payloads).length = t.advances + 1
    rw [hp, List.length_append, ih]
    exact Nat.add_comm _ _

/-- **The produced presentations are the next presentations of the stored payloads**, in order. -/
theorem CapturedTrace.payloads_presentations : ∀ {h : Handoff} (t : CapturedTrace h),
    t.handoffs.map Handoff.presentation = t.payloads.map nextPresentation
  | _, .nil _ => rfl
  | _, .stop _ _ _ _ _ _ => rfl
  | _, .step h _ out _ h' hs t => by
    have ih := t.payloads_presentations
    obtain ⟨_, _, _, _, P, _, _, hp, _, _, hpres, _⟩ := CapturedTrace.step_fields h out h' hs
    show h'.presentation :: t.handoffs.map Handoff.presentation = (out.payload.toList ++ t.payloads).map nextPresentation
    rw [hp, ih, hpres]
    rfl

end Counts

section RunCounts

/-- **Every packet is either attempted or unconsumed.** -/
theorem runCaptured_attempted_add_unconsumed (pks : List InputPacket) (h : Handoff) :
    (runCaptured h pks).attempted + (runCaptured h pks).unconsumed.length = pks.length := by
  rw [CapturedTrace.attempted_erase, CapturedTrace.unconsumed_erase, erase_runCaptured]
  exact runPackets_attempted_add_unconsumed pks h

theorem runCaptured_attempted_le (pks : List InputPacket) (h : Handoff) : (runCaptured h pks).attempted ≤ pks.length := by
  have := runCaptured_attempted_add_unconsumed pks h
  omega

/-- **The unconsumed packets are exactly the suffix after the attempted stages.** -/
theorem runCaptured_unconsumed_eq_drop (pks : List InputPacket) (h : Handoff) :
    (runCaptured h pks).unconsumed = pks.drop (runCaptured h pks).attempted := by
  rw [CapturedTrace.attempted_erase, CapturedTrace.unconsumed_erase, erase_runCaptured]
  exact runPackets_unconsumed_eq_drop pks h

/-- **The receipts' packets are exactly the attempted prefix**, in order. -/
theorem runCaptured_receipts_packets (pks : List InputPacket) (h : Handoff) :
    (runCaptured h pks).receipts.map StageReceipt.packet = pks.take (runCaptured h pks).attempted := by
  have e : (runCaptured h pks).receipts.map StageReceipt.packet =
      ((runCaptured h pks).receipts.map StageReceipt.stage).map Prod.snd := by
    rw [List.map_map]
    rfl
  rw [e, CapturedTrace.receipts_stages, CapturedTrace.stages_erase, CapturedTrace.attempted_erase, erase_runCaptured]
  exact runPackets_stages_packets pks h

/-- **The stored outcomes of a run are the reviewed stage outcomes at its executed stages.** -/
theorem runCaptured_receipts (pks : List InputPacket) (h : Handoff) :
    (runCaptured h pks).receipts =
      (runPackets h pks).stages.map (fun s => (⟨s.1, s.2, s.1.stage s.2, rfl⟩ : StageReceipt)) := by
  rw [CapturedTrace.receipts_eq_stages, erase_runCaptured]

/-- **A run that did not stop consumed every packet with a hand-off**: n packets, n advances, n attempts. -/
theorem runCaptured_not_stopped (pks : List InputPacket) (h : Handoff) (hst : (runCaptured h pks).stopped = false) :
    (runCaptured h pks).advances = pks.length ∧ (runCaptured h pks).attempted = pks.length ∧
      (runCaptured h pks).unconsumed = [] := by
  rw [CapturedTrace.stopped_erase, erase_runCaptured] at hst
  rw [CapturedTrace.advances_erase, CapturedTrace.attempted_erase, CapturedTrace.unconsumed_erase, erase_runCaptured]
  exact runPackets_not_stopped pks h hst

end RunCounts

/-! ## The chain of produced records -/

section Chain

/-- **The hand-off reached after k advances is the terminal hand-off of the k-link chain of the records produced so
far** (transferred from `PacketTrace.reached_chain` through the erasure). -/
theorem CapturedTrace.reached_chain {h : Handoff} (t : CapturedTrace h) (k : Nat) (h' : Handoff)
    (he : t.reached k = some h') : h' = chainHandoff h.state h.rotor h.vis (t.records.take k) h'.presentation := by
  rw [t.records_erase]
  exact t.erase.reached_chain k h' (by rw [← t.reached_erase]; exact he)

theorem CapturedTrace.reached_zero {h : Handoff} (t : CapturedTrace h) : t.reached 0 = some h := by
  rw [t.reached_erase]
  exact t.erase.reached_zero

theorem CapturedTrace.reached_isSome {h : Handoff} (t : CapturedTrace h) (k : Nat) :
    (t.reached k).isSome = true ↔ k ≤ t.advances := by
  rw [t.reached_erase, t.advances_erase]
  exact t.erase.reached_isSome k

theorem CapturedTrace.reached_advances {h : Handoff} (t : CapturedTrace h) : t.reached t.advances = some t.final := by
  rw [t.reached_erase, t.advances_erase, t.final_erase]
  exact t.erase.reached_advances

/-- The k-th produced hand-off is the one reached after k + 1 advances. -/
theorem CapturedTrace.reached_succ_handoffs : ∀ {h : Handoff} (t : CapturedTrace h) (k : Nat)
    (hk : k < t.handoffs.length), t.reached (k + 1) = some t.handoffs[k]
  | _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .stop _ _ _ _ _ _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .step _ _ _ _ h' _ t, 0, _ => by
    show t.reached 0 = some h'
    exact t.reached_zero
  | _, .step _ _ _ _ _ _ t, k + 1, hk => t.reached_succ_handoffs k (by
    have : k + 1 < t.handoffs.length + 1 := hk
    omega)

/-- **The k-th stored outcome ran at the hand-off reached after k advances.** -/
theorem CapturedTrace.reached_receipts : ∀ {h : Handoff} (t : CapturedTrace h) (k : Nat)
    (hk : k < t.receipts.length), t.reached k = some (t.receipts[k]).start
  | _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, .stop _ _ _ _ _ _, 0, _ => rfl
  | _, .stop _ _ _ _ _ _, _ + 1, hk => absurd hk (by simp [CapturedTrace.receipts])
  | _, .step _ _ _ _ _ _ _, 0, _ => rfl
  | _, .step _ _ _ _ _ _ t, k + 1, hk => t.reached_receipts k (Nat.lt_of_succ_lt_succ hk)

/-- **The k-th stored outcome of a captured run, indexed**: it ran at the hand-off reached after k advances, on the
k-th packet, and its retained provenance identifies it with the reviewed stage there. -/
theorem runCaptured_receipt_getElem (pks : List InputPacket) (h : Handoff) (k : Nat)
    (hk : k < (runCaptured h pks).receipts.length) :
    ∃ hk' : k < pks.length, ((runCaptured h pks).receipts[k]).packet = pks[k]'hk' ∧
      (runCaptured h pks).reached k = some ((runCaptured h pks).receipts[k]).start ∧
      ((runCaptured h pks).receipts[k]).start.stage (pks[k]'hk') = ((runCaptured h pks).receipts[k]).outcome := by
  have hlen : (runCaptured h pks).receipts.length ≤ pks.length := by
    rw [CapturedTrace.receipts_length]
    exact runCaptured_attempted_le pks h
  have hk' : k < pks.length := Nat.lt_of_lt_of_le hk hlen
  have hpk : ((runCaptured h pks).receipts[k]).packet = pks[k]'hk' := by
    have e := List.getElem_of_eq (runCaptured_receipts_packets pks h) (by rw [List.length_map]; exact hk)
    rw [List.getElem_map, List.getElem_take] at e
    exact e
  refine ⟨hk', hpk, (runCaptured h pks).reached_receipts k hk, ?_⟩
  rw [← hpk]
  exact ((runCaptured h pks).receipts[k]).provenance

theorem CapturedTrace.reached_state_chain {h : Handoff} (t : CapturedTrace h) (k : Nat) (h' : Handoff)
    (he : t.reached k = some h') : h'.state = chainRecord h.state (t.records.take k) :=
  congrArg Handoff.state (t.reached_chain k h' he)

/-- **The final hand-off is the terminal hand-off of the whole chain of produced records.** -/
theorem CapturedTrace.final_chain {h : Handoff} (t : CapturedTrace h) :
    t.final = chainHandoff h.state h.rotor h.vis t.records t.final.presentation := by
  have e := t.reached_chain t.advances t.final t.reached_advances
  rw [← t.records_length, List.take_length] at e
  exact e

theorem CapturedTrace.final_state_chain {h : Handoff} (t : CapturedTrace h) :
    t.final.state = chainRecord h.state t.records :=
  congrArg Handoff.state t.final_chain

/-- The final rotor oracle agrees with `chainRotor` over the produced chain, pointwise. -/
theorem CapturedTrace.final_rotor_chain {h : Handoff} (t : CapturedTrace h) (x : Cell)
    (hx₁ : ¬ t.final.state.Material x) (hx₂ : ¬ (chainRecord h.state t.records).Material x) :
    t.final.rotor ⟨x, hx₁⟩ = chainRotor h.state h.rotor t.records ⟨x, hx₂⟩ :=
  Handoff.rotor_apply_of_eq t.final_chain x hx₁ hx₂

/-- The final visitedness oracle agrees with `chainVis` over the produced chain, pointwise. -/
theorem CapturedTrace.final_vis_chain {h : Handoff} (t : CapturedTrace h) (u : Cell)
    (hu₁ : ¬ t.final.state.erase.NDom u) (hu₂ : ¬ (chainRecord h.state t.records).erase.NDom u) :
    t.final.vis ⟨u, hu₁⟩ = chainVis h.state h.vis t.records ⟨u, hu₂⟩ :=
  Handoff.vis_apply_of_eq t.final_chain u hu₁ hu₂

/-- Every produced hand-off is the terminal hand-off of the chain of the records produced up to it. -/
theorem CapturedTrace.handoffs_chain {h : Handoff} (t : CapturedTrace h) (k : Nat) (hk : k < t.handoffs.length) :
    t.handoffs[k] = chainHandoff h.state h.rotor h.vis (t.records.take (k + 1)) t.handoffs[k].presentation :=
  t.reached_chain (k + 1) _ (t.reached_succ_handoffs k hk)

/-- The k-th produced hand-off's rotor oracle agrees with `chainRotor` over the first k + 1 records, pointwise. -/
theorem CapturedTrace.handoff_rotor_chain {h : Handoff} (t : CapturedTrace h) (k : Nat) (hk : k < t.handoffs.length)
    (x : Cell) (hx₁ : ¬ (t.handoffs[k]).state.Material x)
    (hx₂ : ¬ (chainRecord h.state (t.records.take (k + 1))).Material x) :
    (t.handoffs[k]).rotor ⟨x, hx₁⟩ = chainRotor h.state h.rotor (t.records.take (k + 1)) ⟨x, hx₂⟩ :=
  Handoff.rotor_apply_of_eq (t.handoffs_chain k hk) x hx₁ hx₂

/-- The k-th produced hand-off's visitedness oracle agrees with `chainVis` over the first k + 1 records,
pointwise. -/
theorem CapturedTrace.handoff_vis_chain {h : Handoff} (t : CapturedTrace h) (k : Nat) (hk : k < t.handoffs.length)
    (u : Cell) (hu₁ : ¬ (t.handoffs[k]).state.erase.NDom u)
    (hu₂ : ¬ (chainRecord h.state (t.records.take (k + 1))).erase.NDom u) :
    (t.handoffs[k]).vis ⟨u, hu₁⟩ = chainVis h.state h.vis (t.records.take (k + 1)) ⟨u, hu₂⟩ :=
  Handoff.vis_apply_of_eq (t.handoffs_chain k hk) u hu₁ hu₂

end Chain

/-! ## Later packets after a stop are never inspected -/

/-- Append packets to the unconsumed suffix of a stopped captured trace; every stored outcome is unchanged. -/
def CapturedTrace.appendRest : {h : Handoff} → CapturedTrace h → List InputPacket → CapturedTrace h
  | _, .nil h, _ => .nil h
  | _, .stop h pk out hout hn rest, l => .stop h pk out hout hn (rest ++ l)
  | _, .step h pk out hout h' hs t, l => .step h pk out hout h' hs (t.appendRest l)

/-- **Later packets are not inspected after a stop**: when the captured run on `l₁` stops, the captured run on
`l₁ ++ l₂` is the run on `l₁` with `l₂` appended to the unconsumed suffix. -/
theorem runCaptured_append_of_stopped : ∀ (l₁ l₂ : List InputPacket) (h : Handoff),
    (runCaptured h l₁).stopped = true → runCaptured h (l₁ ++ l₂) = (runCaptured h l₁).appendRest l₂ := by
  intro l₁ l₂
  induction l₁ with
  | nil => intro h hst; rw [runCaptured_nil] at hst; cases hst
  | cons pk rest ih =>
    intro h hst
    rcases Option.eq_none_or_eq_some ((h.stage pk).handoffResult h.rotor h.vis) with hn | ⟨h', hs⟩
    · rw [runCaptured_cons_none h pk rest hn]
      show runCaptured h (pk :: (rest ++ l₂)) = _
      rw [runCaptured_cons_none h pk (rest ++ l₂) hn]
      rfl
    · rw [runCaptured_cons_some h pk rest h' hs] at hst ⊢
      show runCaptured h (pk :: (rest ++ l₂)) = _
      rw [runCaptured_cons_some h pk (rest ++ l₂) h' hs, ih h' hst]
      rfl

section AppendRest

theorem CapturedTrace.appendRest_receipts : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).receipts = t.receipts
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => congrArg (_ :: ·) (t.appendRest_receipts l)

theorem CapturedTrace.appendRest_failure : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).failure = t.failure
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => t.appendRest_failure l

theorem CapturedTrace.appendRest_handoffs : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).handoffs = t.handoffs
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => congrArg (_ :: ·) (t.appendRest_handoffs l)

theorem CapturedTrace.appendRest_stages : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).stages = t.stages
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => congrArg (_ :: ·) (t.appendRest_stages l)

theorem CapturedTrace.appendRest_final : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).final = t.final
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => t.appendRest_final l

theorem CapturedTrace.appendRest_attempted : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).attempted = t.attempted
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => congrArg (· + 1) (t.appendRest_attempted l)

theorem CapturedTrace.appendRest_advances : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).advances = t.advances
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => congrArg (· + 1) (t.appendRest_advances l)

theorem CapturedTrace.appendRest_stopped : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).stopped = t.stopped
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l => t.appendRest_stopped l

theorem CapturedTrace.appendRest_reached : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket) (k : Nat),
    (t.appendRest l).reached k = t.reached k
  | _, .nil _, _, 0 => rfl
  | _, .nil _, _, _ + 1 => rfl
  | _, .stop _ _ _ _ _ _, _, 0 => rfl
  | _, .stop _ _ _ _ _ _, _, _ + 1 => rfl
  | _, .step _ _ _ _ _ _ _, _, 0 => rfl
  | _, .step _ _ _ _ _ _ t, l, k + 1 => t.appendRest_reached l k

/-- The only retained metadata about the unused tail: the unconsumed suffix grows by it. -/
theorem CapturedTrace.appendRest_unconsumed : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    t.stopped = true → (t.appendRest l).unconsumed = t.unconsumed ++ l
  | _, .nil _, _, hst => by cases hst
  | _, .stop _ _ _ _ _ _, _, _ => rfl
  | _, .step _ _ _ _ _ _ t, l, hst => t.appendRest_unconsumed l hst

/-- Erasure commutes with appending to the unconsumed suffix. -/
theorem CapturedTrace.erase_appendRest : ∀ {h : Handoff} (t : CapturedTrace h) (l : List InputPacket),
    (t.appendRest l).erase = t.erase.appendRest l
  | _, .nil _, _ => rfl
  | _, .stop _ _ _ _ _ _, _ => rfl
  | _, .step h pk _ _ h' _ t, l => congrArg (PacketTrace.step h pk h' _) (t.erase_appendRest l)

end AppendRest

/-- **Unused-tail noninterference for the stored outcomes**: after a stop, the receipts — every stored outcome with
its provenance, the failed one included — do not depend on the packets after it. -/
theorem runCaptured_append_stopped_receipts (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runCaptured h l₁).stopped = true) : (runCaptured h (l₁ ++ l₂)).receipts = (runCaptured h l₁).receipts := by
  rw [runCaptured_append_of_stopped l₁ l₂ h hst]
  exact (runCaptured h l₁).appendRest_receipts l₂

/-- The retained metadata about the unused tail, stated separately: the unconsumed suffix. -/
theorem runCaptured_append_stopped_unconsumed (l₁ l₂ : List InputPacket) (h : Handoff)
    (hst : (runCaptured h l₁).stopped = true) :
    (runCaptured h (l₁ ++ l₂)).unconsumed = (runCaptured h l₁).unconsumed ++ l₂ := by
  rw [runCaptured_append_of_stopped l₁ l₂ h hst]
  exact (runCaptured h l₁).appendRest_unconsumed l₂ hst

/-! ## Continuation after a successful prefix -/

/-- **Graft a continuation at the leaf of a captured trace**: the continuation is a captured trace from the trace's
FINAL hand-off; a stopped trace is not extended; the prefix's stored outcomes are kept as they are. -/
def CapturedTrace.graft : {h : Handoff} → (t : CapturedTrace h) → CapturedTrace t.final → CapturedTrace h
  | _, .nil _, t' => t'
  | _, .stop h pk out hout hn rest, _ => .stop h pk out hout hn rest
  | _, .step h pk out hout h' hs t, t' => .step h pk out hout h' hs (t.graft t')

/-- **The prefix law**: after a prefix whose captured run did not stop, the captured run on `l₁ ++ l₂` is the
prefix's captured trace with the captured run on `l₂` FROM THE PREFIX'S ACTUAL FINAL HAND-OFF grafted at its leaf. -/
theorem runCaptured_append_of_complete : ∀ (l₁ l₂ : List InputPacket) (h : Handoff),
    (runCaptured h l₁).stopped = false →
    runCaptured h (l₁ ++ l₂) = (runCaptured h l₁).graft (runCaptured (runCaptured h l₁).final l₂) := by
  intro l₁ l₂
  induction l₁ with
  | nil => intro h _; rw [runCaptured_nil]; rfl
  | cons pk rest ih =>
    intro h hst
    rcases Option.eq_none_or_eq_some ((h.stage pk).handoffResult h.rotor h.vis) with hn | ⟨h', hs⟩
    · rw [runCaptured_cons_none h pk rest hn] at hst
      cases hst
    · rw [runCaptured_cons_some h pk rest h' hs] at hst
      show runCaptured h (pk :: (rest ++ l₂)) = _
      rw [runCaptured_cons_some h pk (rest ++ l₂) h' hs, ih h' hst, runCaptured_cons_some h pk rest h' hs]
      rfl

section Graft

/-- **The continuation retains the prefix's stored outcomes**: the receipts of a graft are the prefix's receipts
followed by the continuation's. -/
theorem CapturedTrace.graft_receipts : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').receipts = t.receipts ++ t'.receipts
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => congrArg (_ :: ·) (t.graft_receipts t' hst)

theorem CapturedTrace.graft_failure : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').failure = t'.failure
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => t.graft_failure t' hst

theorem CapturedTrace.graft_attempted : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').attempted = t.attempted + t'.attempted
  | _, .nil _, _, _ => (Nat.zero_add _).symm
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => by
    show (t.graft t').attempted + 1 = t.attempted + 1 + t'.attempted
    rw [t.graft_attempted t' hst]
    exact Nat.add_right_comm _ _ _

theorem CapturedTrace.graft_advances : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').advances = t.advances + t'.advances
  | _, .nil _, _, _ => (Nat.zero_add _).symm
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => by
    show (t.graft t').advances + 1 = t.advances + 1 + t'.advances
    rw [t.graft_advances t' hst]
    exact Nat.add_right_comm _ _ _

theorem CapturedTrace.graft_handoffs : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').handoffs = t.handoffs ++ t'.handoffs
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ h' _ t, t', hst => congrArg (h' :: ·) (t.graft_handoffs t' hst)

theorem CapturedTrace.graft_records {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final)
    (hst : t.stopped = false) : (t.graft t').records = t.records ++ t'.records := by
  unfold CapturedTrace.records
  rw [t.graft_handoffs t' hst, List.map_append]

theorem CapturedTrace.graft_stages : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').stages = t.stages ++ t'.stages
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => congrArg (_ :: ·) (t.graft_stages t' hst)

theorem CapturedTrace.graft_final : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').final = t'.final
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => t.graft_final t' hst

theorem CapturedTrace.graft_stopped : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').stopped = t'.stopped
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => t.graft_stopped t' hst

theorem CapturedTrace.graft_unconsumed : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final),
    t.stopped = false → (t.graft t').unconsumed = t'.unconsumed
  | _, .nil _, _, _ => rfl
  | _, .stop _ _ _ _ _ _, _, hst => by cases hst
  | _, .step _ _ _ _ _ _ t, t', hst => t.graft_unconsumed t' hst

theorem CapturedTrace.graft_reached : ∀ {h : Handoff} (t : CapturedTrace h) (t' : CapturedTrace t.final) (k : Nat),
    t.stopped = false → k ≤ t.advances → (t.graft t').reached k = t.reached k
  | _, .nil _, t', 0, _, _ => t'.reached_zero
  | _, .nil _, _, _ + 1, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | _, .stop _ _ _ _ _ _, _, _, hst, _ => by cases hst
  | _, .step _ _ _ _ _ _ _, _, 0, _, _ => rfl
  | _, .step _ _ _ _ _ _ t, t', k + 1, hst, hk => t.graft_reached t' k hst (Nat.le_of_succ_le_succ hk)

end Graft

/-- **Whatever the later packets do, the hand-offs a prefix reached are reached by the longer captured run, at the
same positions.** -/
theorem runCaptured_reached_prefix (l₁ l₂ : List InputPacket) (h : Handoff) (k : Nat) (h' : Handoff)
    (he : (runCaptured h l₁).reached k = some h') : (runCaptured h (l₁ ++ l₂)).reached k = some h' := by
  cases hst : (runCaptured h l₁).stopped with
  | true =>
    rw [runCaptured_append_of_stopped l₁ l₂ h hst, CapturedTrace.appendRest_reached]
    exact he
  | false =>
    have hk : k ≤ (runCaptured h l₁).advances := ((runCaptured h l₁).reached_isSome k).mp (by rw [he]; rfl)
    rw [runCaptured_append_of_complete l₁ l₂ h hst, CapturedTrace.graft_reached _ _ k hst hk]
    exact he

/-- **The stored outcomes of a prefix open the stored outcomes of the longer captured run**, whatever the later
packets do. -/
theorem runCaptured_receipts_prefix (l₁ l₂ : List InputPacket) (h : Handoff) :
    (runCaptured h l₁).receipts <+: (runCaptured h (l₁ ++ l₂)).receipts := by
  cases hst : (runCaptured h l₁).stopped with
  | true =>
    rw [runCaptured_append_of_stopped l₁ l₂ h hst, CapturedTrace.appendRest_receipts]
    exact List.prefix_refl _
  | false =>
    rw [runCaptured_append_of_complete l₁ l₂ h hst, CapturedTrace.graft_receipts _ _ hst]
    exact List.prefix_append _ _

/-- **The continuation retains the prefix's stored outcomes and starts from its actual final hand-off**: after a
prefix that did not stop, the receipts of the longer captured run are the prefix's receipts followed by the receipts
of the captured run on `l₂` from the prefix's final hand-off. -/
theorem runCaptured_append_receipts (l₁ l₂ : List InputPacket) (h : Handoff) (hst : (runCaptured h l₁).stopped = false) :
    (runCaptured h (l₁ ++ l₂)).receipts =
      (runCaptured h l₁).receipts ++ (runCaptured (runCaptured h l₁).final l₂).receipts := by
  rw [runCaptured_append_of_complete l₁ l₂ h hst]
  exact (runCaptured h l₁).graft_receipts _ hst

/-- The hand-offs produced by a prefix open the hand-offs produced by the longer captured run. -/
theorem runCaptured_handoffs_prefix (l₁ l₂ : List InputPacket) (h : Handoff) :
    (runCaptured h l₁).handoffs <+: (runCaptured h (l₁ ++ l₂)).handoffs := by
  cases hst : (runCaptured h l₁).stopped with
  | true =>
    rw [runCaptured_append_of_stopped l₁ l₂ h hst, CapturedTrace.appendRest_handoffs]
    exact List.prefix_refl _
  | false =>
    rw [runCaptured_append_of_complete l₁ l₂ h hst, CapturedTrace.graft_handoffs _ _ hst]
    exact List.prefix_append _ _

end TurmiteLean.Parity
