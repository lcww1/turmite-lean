import TurmiteLean.Parity.ChainHistory

/-!
# The authentic second hand-off of R″ after the reviewed two-stage packet run

The reviewed two-stage composition on two packets (`twoStagePackets R D o ov pk1 pk2`) ends, on success, with a
second assembled record R″ (`twoStagePacketsOf_some`, `TwoStagePacketOutput.state`). This module hands R″ on, and
stops there: no third pipeline stage is constructed or run, and no new packet population is introduced.

* **The second hand-off** (`TwoStagePacketOutput.secondHandoff`, `secondHandoff`): on the handed branch, the
  reviewed `StageOutcome.handoffResult` of the SECOND stage at the FIRST hand-off's oracles — i.e. the reviewed
  `handoff` of the second stage's actual assembled payload P2, at the first hand-off's state R′ and presentation,
  with the first hand-off's oracles as its "original" oracles; nothing otherwise. Its fields
  (`secondHandoff_fields`): the state R″ = `targetState R′ D′ P2 hok2`, R″'s own `nextPresentation P2`, and the
  nested adapters R″ → R′ → R over the ORIGINAL external oracles `o`, `ov` — literally
  `rotorAdapter R′ (rotorAdapter R o R′) R″`, the terminal oracles of the depth-two chain `[R′, R″]`
  (`chainRotor R o [R′, R″]`, `chainVis R ov [R′, R″]`). It exists exactly when the composition interprets a
  second target, and its state IS that target (`twoStagePackets_state_secondHandoff`, `secondHandoff_of_state`);
  the actual first and second payloads with their availability proofs are extracted from the run
  (`secondHandoff_some_iff`, `twoStagePackets_payloads`). The construction asks nothing: its own transcript is
  empty and the composition's accounting is the reviewed composed footprint, unchanged (`secondHandoffQ_snd`,
  `secondHandoffChronological_eq`).
* **The authentic corollary** (`secondHandoff_actual`, `secondHandoff_base`), under EXACTLY the hypotheses of the
  reviewed `twoStagePackets_sound` — nothing is assumed about R′ or R″: R′ realises T_{i+2} and R″ realises T_{i+4}
  (derived from `twoStagePackets_sound`), so the chain `R, [R′, R″]` realises T_i, T_{i+2}, T_{i+4}
  (`ChainRealises`); R″'s next presentation presents it; its restricted oracles are correct at T_{i+4} (the
  generic `chainRotor_correct`, `chainVis_correct` at depth two); i + 4 is odd; `BlockAligned σ₀` and
  `ReflInvariant σ₀` are inherited unchanged — the original σ₀, its visited history and the absolute index.
* **Instantiations at the authentic hand-off**: the two-link translation (`secondHandoff_translation`: first the
  link R″ → R′ through the reviewed single-level translation of the second hand-off's own adapters, then R′ → R),
  the timestamps (`secondHandoff_timestamps`: recorded logical answers at R″ are T_{i+4} values; every question
  reaching the original oracles is a T_i value reconciled to T_{i+2} and T_{i+4}), and the nested evaluator
  (`secondHandoff_eval`).
* **Observable data under the reviewed agreement** (`secondHandoff_det`, `secondHandoff_det_explicit`): agreement
  of a second ORIGINAL oracle pair with the first execution's composed footprint gives equal observable hand-off
  data — the same R″ and presentation — and the second execution's second hand-off is the reviewed hand-off of the
  same payload P2 with ITS OWN nested adapters over the second pair. Equality of the retained oracle closures is
  NOT claimed; they differ whenever the two original oracles differ at a cell outside the material of R, R′ and R″
  (`secondHandoff_det_closures`, through `chainRotor_ne_of_ne`).

These corollaries derive the intermediate and final records' correctness from the actual produced outputs; the
generic chain theorems of `AdapterChains.lean`, `ChainDeterminism.lean` and `ChainHistory.lean` assume correctly
timed records instead. Not claimed: arbitrary pipeline iteration, automatic completion, autonomous stored-state
evolution, fixed-domain closure, elimination of residual inputs, joint caches or vectors, automatic budgets,
executable extraction, Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Observable data of a hand-off -/

/-- The observable data of a hand-off: its stored state and presentation, without its oracle closures. -/
def Handoff.observed (h : Handoff) : StoredArcState × List Cell := (h.state, h.presentation)

section StageHandoffData
variable {R : StoredArcState} {D : List Cell} {α : Type}

/-- The observable data of a stage's hand-off, read off the outcome without oracles: the assembled record and its
next presentation on a completed and assembled stage; nothing otherwise. -/
noncomputable def StageOutcome.handoffData : StageOutcome R D α → Option (StoredArcState × List Cell)
  | .completed _ _ _ (.assembled _ P hok) => some (targetState R D P hok, nextPresentation P)
  | _ => none

theorem StageOutcome.handoffData_forget (out : StageOutcome R D α) : out.forget.handoffData = out.handoffData := by
  cases out with
  | completed s c res asm => cases asm <;> rfl
  | mismatch5 _ _ => rfl
  | stopped7 _ => rfl
  | mismatch7 _ _ _ => rfl
  | mismatchW7 _ _ _ => rfl
  | stopped8 _ => rfl
  | mismatch9 _ _ _ => rfl
  | stopped11 _ => rfl
  | mismatch11 _ _ _ => rfl
  | mismatchW11 _ _ _ => rfl

/-- The observable data of the reviewed hand-off of a stage, whatever oracles it retains. -/
theorem StageOutcome.handoffResult_observed (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out : StageOutcome R D α) :
    (out.handoffResult o ov).map Handoff.observed = out.handoffData := by
  cases out with
  | completed s c res asm => cases asm <;> rfl
  | mismatch5 _ _ => rfl
  | stopped7 _ => rfl
  | mismatch7 _ _ _ => rfl
  | mismatchW7 _ _ _ => rfl
  | stopped8 _ => rfl
  | mismatch9 _ _ _ => rfl
  | stopped11 _ => rfl
  | mismatch11 _ _ _ => rfl
  | mismatchW11 _ _ _ => rfl

/-- The interpreted state of a stage is the state of its reviewed hand-off. -/
theorem StageOutcome.state_eq_handoffResult (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out : StageOutcome R D α) :
    out.state = (out.handoffResult o ov).map Handoff.state := by
  cases out with
  | completed s c res asm => cases asm <;> rfl
  | mismatch5 _ _ => rfl
  | stopped7 _ => rfl
  | mismatch7 _ _ _ => rfl
  | mismatchW7 _ _ _ => rfl
  | stopped8 _ => rfl
  | mismatch9 _ _ _ => rfl
  | stopped11 _ => rfl
  | mismatch11 _ _ _ => rfl
  | mismatchW11 _ _ _ => rfl

end StageHandoffData

/-! ## The second hand-off -/

section SecondDef
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- **The second hand-off of a two-stage packet output**: on the handed branch, the reviewed hand-off of the
SECOND stage at the first hand-off's state, presentation and oracles; nothing on a stopped first stage. It applies
no oracle and asks no question. -/
noncomputable def TwoStagePacketOutput.secondHandoff : TwoStagePacketOutput R D o ov → Option Handoff
  | .stopped _ => none
  | .continued _ h s _ => s.handoffResult h.rotor h.vis

/-- The observable data of the second hand-off, read off the oracle-free observation. -/
noncomputable def TwoStageObservation.secondHandoffData : TwoStageObservation R D → Option (StoredArcState × List Cell)
  | .stopped _ _ => none
  | .continued _ _ _ s _ => s.handoffData

theorem TwoStagePacketOutput.observe_secondHandoffData (out : TwoStagePacketOutput R D o ov) :
    out.observe.secondHandoffData = out.secondHandoff.map Handoff.observed := by
  cases out with
  | stopped f => rfl
  | continued f h s hl =>
    show s.forget.handoffData = (s.handoffResult h.rotor h.vis).map Handoff.observed
    rw [StageOutcome.handoffData_forget, StageOutcome.handoffResult_observed]

/-- The interpreted second target of an output is the state of its second hand-off. -/
theorem TwoStagePacketOutput.state_eq_secondHandoff (out : TwoStagePacketOutput R D o ov) :
    out.state = out.secondHandoff.map Handoff.state := by
  cases out with
  | stopped f => rfl
  | continued f h s hl => exact StageOutcome.state_eq_handoffResult h.rotor h.vis s

end SecondDef

/-- **The authentic second hand-off** of the two-stage composition on two packets. -/
noncomputable def secondHandoff (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket) : Option Handoff :=
  (twoStagePackets R D o ov pk1 pk2).secondHandoff

/-- The instrumented second hand-off: the construction's own transcript is empty — questions arise only when its
nested adapters are evaluated (`chainEvalRequests`), never in the construction. -/
noncomputable def secondHandoffQ (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket) : Option Handoff × List Query :=
  (secondHandoff R D o ov pk1 pk2, [])

/-- **Accounting**: the chronological account of the composition with its second hand-off is the reviewed
composed footprint of the two-stage run, unchanged — the second hand-off adds no event. -/
noncomputable def secondHandoffChronological (R : StoredArcState) (D : List Cell)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket) :
    List Event :=
  (twoStagePackets R D o ov pk1 pk2).footprint

section SecondFacts
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket)

theorem secondHandoffQ_fst : (secondHandoffQ R D o ov pk1 pk2).1 = secondHandoff R D o ov pk1 pk2 := rfl

/-- **The second hand-off asks no question.** -/
theorem secondHandoffQ_snd : (secondHandoffQ R D o ov pk1 pk2).2 = [] := rfl

theorem secondHandoffChronological_eq :
    secondHandoffChronological R D o ov pk1 pk2 = (twoStagePackets R D o ov pk1 pk2).footprint := rfl

/-- A first stage that hands nothing on has no second hand-off. -/
theorem secondHandoff_of_stopped (h : (stageRun R D o ov pk1).handoffResult o ov = none) :
    secondHandoff R D o ov pk1 pk2 = none :=
  (congrArg TwoStagePacketOutput.secondHandoff (twoStagePackets_stopped R D o ov pk1 pk2 h).1).trans rfl

/-- On a first hand-off H, the second hand-off is the reviewed hand-off of the second stage at H's state,
presentation and oracles. -/
theorem secondHandoff_of_handed (H : Handoff) (hH : (stageRun R D o ov pk1).handoffResult o ov = some H) :
    secondHandoff R D o ov pk1 pk2 =
      (stageRun H.state H.presentation H.rotor H.vis pk2).handoffResult H.rotor H.vis :=
  (congrArg TwoStagePacketOutput.secondHandoff (twoStagePackets_handed R D o ov pk1 pk2 H hH).1).trans rfl

/-- **The interpreted second target is exactly the state of the second hand-off.** -/
theorem twoStagePackets_state_secondHandoff :
    (twoStagePackets R D o ov pk1 pk2).state = (secondHandoff R D o ov pk1 pk2).map Handoff.state :=
  TwoStagePacketOutput.state_eq_secondHandoff _

/-- A successful composition has a second hand-off, whose state is the interpreted second target. -/
theorem secondHandoff_of_state (R'' : StoredArcState) (hR'' : (twoStagePackets R D o ov pk1 pk2).state = some R'') :
    ∃ H₂ : Handoff, secondHandoff R D o ov pk1 pk2 = some H₂ ∧ H₂.state = R'' := by
  rw [twoStagePackets_state_secondHandoff] at hR''
  exact Option.map_eq_some_iff.mp hR''

/-- **Extraction of the actual payloads**: the second hand-off is `H₂` exactly when the first stage completed with
an assembled payload P (with its availability proof), the second stage — run on the second packet at the hand-off
of P — completed with an assembled payload P2 (with its availability proof), and `H₂` is the reviewed hand-off of
P2 at the first hand-off's state, presentation and oracles. -/
theorem secondHandoff_some_iff (H₂ : Handoff) :
    secondHandoff R D o ov pk1 pk2 = some H₂ ↔
      ∃ (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result) (P : TargetPayload)
        (hok : targetAvailable R D P = true)
        (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
          (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis)
        (c₂ : Capture11) (res₂ src₂ : Node11Result) (P2 : TargetPayload)
        (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
        stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok) ∧
        stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
          (handoff R D P hok o ov).vis pk2 = .completed s₂ c₂ res₂ (.assembled src₂ P2 hok2) ∧
        H₂ = handoff (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2
          (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis := by
  constructor
  · intro hs
    cases hH : (stageRun R D o ov pk1).handoffResult o ov with
    | none =>
      rw [secondHandoff_of_stopped R D o ov pk1 pk2 hH] at hs
      cases hs
    | some H =>
      obtain ⟨s₁, c, res, src, P, hok, h1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
      rw [secondHandoff_of_handed R D o ov pk1 pk2 _ hH] at hs
      obtain ⟨s₂, c₂, res₂, src₂, P2, hok2, h2, rfl⟩ := (StageOutcome.handoffResult_some_iff _ _ _ H₂).mp hs
      exact ⟨s₁, c, res, src, P, hok, s₂, c₂, res₂, src₂, P2, hok2, h1, h2, rfl⟩
  · rintro ⟨s₁, c, res, src, P, hok, s₂, c₂, res₂, src₂, P2, hok2, h1, h2, rfl⟩
    have hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) := by
      rw [h1]
      rfl
    rw [secondHandoff_of_handed R D o ov pk1 pk2 _ hH, h2]
    rfl

/-- **The fields of the second hand-off**: the first hand-off's oracles are the reviewed adapters of the original
ones; the second hand-off's oracles are the reviewed adapters of the first hand-off's — the nested adapters
R″ → R′ → R over the ORIGINAL external oracles, i.e. the terminal oracles of the depth-two chain `[R′, R″]`; its
state is the assembled record of the second stage's payload P2 and its presentation is R″'s own
`nextPresentation P2`, which presents it. -/
theorem secondHandoff_fields (H H₂ : Handoff) (hH : (stageRun R D o ov pk1).handoffResult o ov = some H)
    (hH₂ : secondHandoff R D o ov pk1 pk2 = some H₂) :
    H.rotor = rotorAdapter R o H.state ∧ H.vis = visAdapter R ov H.state ∧
      H₂.rotor = rotorAdapter H.state H.rotor H₂.state ∧ H₂.vis = visAdapter H.state H.vis H₂.state ∧
      H₂.rotor = chainRotor R o [H.state, H₂.state] ∧ H₂.vis = chainVis R ov [H.state, H₂.state] ∧
      PresentsOld H₂.state H₂.presentation ∧
      ∃ (P2 : TargetPayload) (hok2 : targetAvailable H.state H.presentation P2 = true),
        H₂ = handoff H.state H.presentation P2 hok2 H.rotor H.vis ∧
        H₂.state = targetState H.state H.presentation P2 hok2 ∧ H₂.presentation = nextPresentation P2 := by
  obtain ⟨s₁, c, res, src, P, hok, h1, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
  rw [secondHandoff_of_handed R D o ov pk1 pk2 _ hH] at hH₂
  obtain ⟨s₂, c₂, res₂, src₂, P2, hok2, h2, rfl⟩ := (StageOutcome.handoffResult_some_iff _ _ _ H₂).mp hH₂
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, presentsOld_targetState _ _ P2 hok2, P2, hok2, rfl, rfl, rfl⟩

/-- **The actual first and second payloads of a successful run**, with their availability proofs: each is the
payload of its own reviewed node-(11) run, and the interpreted second target R″ is the assembled record of the
second payload; the second hand-off is the reviewed hand-off of that payload. -/
theorem twoStagePackets_payloads (R'' : StoredArcState) (hR'' : (twoStagePackets R D o ov pk1 pk2).state = some R'') :
    ∃ (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result) (P : TargetPayload)
      (hok : targetAvailable R D P = true)
      (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
        (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis)
      (c₂ : Capture11) (res₂ src₂ : Node11Result) (P2 : TargetPayload)
      (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok) ∧ s₁.run.payload = some P ∧
      stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
        (handoff R D P hok o ov).vis pk2 = .completed s₂ c₂ res₂ (.assembled src₂ P2 hok2) ∧ s₂.run.payload = some P2 ∧
      R'' = targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2 ∧
      secondHandoff R D o ov pk1 pk2 = some (handoff (handoff R D P hok o ov).state
        (handoff R D P hok o ov).presentation P2 hok2 (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis) := by
  obtain ⟨H₂, hH₂, hst⟩ := secondHandoff_of_state R D o ov pk1 pk2 R'' hR''
  obtain ⟨s₁, c, res, src, P, hok, s₂, c₂, res₂, src₂, P2, hok2, h1, h2, rfl⟩ :=
    (secondHandoff_some_iff R D o ov pk1 pk2 H₂).mp hH₂
  obtain ⟨_, _, _, hasm1, _⟩ := stageRun_completed_inv R D o ov pk1 s₁ c res _ h1
  obtain ⟨_, hpay1, _⟩ := assemble_assembled_inv R D s₁.run src P hok hasm1.symm
  obtain ⟨_, _, _, hasm2, _⟩ := stageRun_completed_inv _ _ _ _ pk2 s₂ c₂ res₂ _ h2
  obtain ⟨_, hpay2, _⟩ := assemble_assembled_inv _ _ s₂.run src₂ P2 hok2 hasm2.symm
  exact ⟨s₁, c, res, src, P, hok, s₂, c₂, res₂, src₂, P2, hok2, h1, hpay1, h2, hpay2, hst.symm, hH₂⟩

end SecondFacts

/-! ## The authentic corollary: R′ and R″ realised, R″ presented, its oracles correct at T_{i+4} -/

section Authentic
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **The authentic second hand-off.** Under EXACTLY the hypotheses of the reviewed `twoStagePackets_sound` (the
base hypotheses at index i; for the inputs each packet encodes, the node-(7) period budgets and the
schedule-scoped `CompCorrect` premises at i and at i+2) — and nothing about R′ or R″ — a successful composition
with interpreted second target R″ has a first hand-off H and a second hand-off H₂ with: H₂.state = R″; H₂'s
oracles the nested adapters of the depth-two chain `[H.state, R″]` over the ORIGINAL oracles; the chain realising
T_i, T_{i+2}, T_{i+4} (`RealisesArcs H.state σ₀ (i + 2)` and `RealisesArcs R″ σ₀ (i + 4)` derived from
`twoStagePackets_sound`); H₂'s presentation presenting R″; H₂'s restricted oracles correct at T_{i+4}; and
i + 4 odd. -/
theorem secondHandoff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    ∃ H H₂ : Handoff, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
      secondHandoff R D o ov pk1 pk2 = some H₂ ∧ H₂.state = R'' ∧
      H₂.rotor = chainRotor R o [H.state, H₂.state] ∧ H₂.vis = chainVis R ov [H.state, H₂.state] ∧
      ChainRealises σ₀ i R [H.state, H₂.state] ∧
      RealisesArcs H.state σ₀ (i + 2) ∧ RealisesArcs H₂.state σ₀ (i + 4) ∧
      PresentsOld H₂.state H₂.presentation ∧
      RotorOracleCorrect σ₀ hb (i + 4) H₂.state H₂.rotor ∧
      VisOracleCorrect σ₀ hb (i + 4) H₂.state.erase H₂.vis ∧
      (i + 4) % 2 = 1 := by
  obtain ⟨H₂, hH₂, hst⟩ := secondHandoff_of_state R D o ov pk1 pk2 R'' hR''
  obtain ⟨H, hH, hreal1, hreal2⟩ :=
    twoStagePackets_sound hR hb hi hρ hD o ho ov hov pk1 pk2 hbudget hw hw11 hbudget' hw' hw11' R'' hR''
  obtain ⟨_, _, _, _, hrot2, hvis2, hpres, _⟩ := secondHandoff_fields R D o ov pk1 pk2 H H₂ hH hH₂
  have hreal2' : RealisesArcs H₂.state σ₀ (i + 4) := by
    rw [hst]
    exact hreal2
  have hcr : ChainRealises σ₀ i R [H.state, H₂.state] :=
    (chainRealises_pair σ₀ i R H.state H₂.state).mpr ⟨hR, hreal1, hreal2'⟩
  have hcorR := chainRotor_correct hb [H.state, H₂.state] i R o hcr.1 ho
  have hcorV := chainVis_correct hb [H.state, H₂.state] i R ov hcr.1 hov
  refine ⟨H, H₂, hH, hH₂, hst, hrot2, hvis2, hcr, hreal1, hreal2', hpres, ?_, ?_, by omega⟩
  · intro c
    exact (congrFun hrot2 c).trans (hcorR c)
  · intro u
    exact (congrFun hvis2 u).trans (hcorV u)

/-- **The base hypotheses at index i + 4 for the second hand-off**, stated explicitly: R″ realises T_{i+4}; σ₀ is
block-aligned and reflection-invariant (inherited unchanged: the same σ₀); i + 4 is odd; R″'s next presentation
presents it; its restricted oracles are correct at T_{i+4}. Under the hypotheses of `twoStagePackets_sound`. This
is a statement about the hand-off; no further stage is constructed or run. -/
theorem secondHandoff_base (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    ∃ H₂ : Handoff, secondHandoff R D o ov pk1 pk2 = some H₂ ∧ H₂.state = R'' ∧
      RealisesArcs H₂.state σ₀ (i + 4) ∧ BlockAligned σ₀ ∧ (i + 4) % 2 = 1 ∧ ReflInvariant σ₀ ∧
      PresentsOld H₂.state H₂.presentation ∧ RotorOracleCorrect σ₀ hb (i + 4) H₂.state H₂.rotor ∧
      VisOracleCorrect σ₀ hb (i + 4) H₂.state.erase H₂.vis := by
  obtain ⟨_, H₂, _, hH₂, hst, _, _, _, _, hreal2, hpres, hrot, hvis, hodd⟩ :=
    secondHandoff_actual hR hb hi hρ hD o ho ov hov pk1 pk2 hbudget hw hw11 hbudget' hw' hw11' R'' hR''
  exact ⟨H₂, hH₂, hst, hreal2, hb, hodd, hρ, hpres, hrot, hvis⟩

end Authentic

/-! ## Instantiations at the authentic hand-off: two-link translation, timestamps, evaluator -/

section Instances
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket)

/-- **The two-link translation at the second hand-off.** For a transcript lawful at R″ = H₂.state: the depth-two
chain translation through `[H.state, H₂.state]` from the original record and oracles IS first the reviewed
single-level translation for the second hand-off's own adapters (link R″ → R′, over H's state and oracles), then
the reviewed single-level translation R′ → R; the intermediate transcript is lawful at R′ and carries H's oracle
answers; the result is lawful at R, carries the original oracles' own answers, and is no longer than the
transcript. Structural: no semantic premise. -/
theorem secondHandoff_translation (H H₂ : Handoff) (hH : (stageRun R D o ov pk1).handoffResult o ov = some H)
    (hH₂ : secondHandoff R D o ov pk1 pk2 = some H₂) (ts : List Query) (h : ∀ q ∈ ts, q.Lawful H₂.state) :
    H₂.rotor = rotorAdapter H.state H.rotor H₂.state ∧ H₂.vis = visAdapter H.state H.vis H₂.state ∧
      chainUnderlying R o ov [H.state, H₂.state] ts h =
        underlyingList R o ov H.state (underlyingList H.state H.rotor H.vis H₂.state ts h)
          (underlyingList_lawful H.state H.rotor H.vis H₂.state ts h) ∧
      (∀ q ∈ underlyingList H.state H.rotor H.vis H₂.state ts h,
        q.Lawful H.state ∧ q.AgreesWith H.state H.rotor H.vis) ∧
      (∀ q ∈ chainUnderlying R o ov [H.state, H₂.state] ts h, q.Lawful R ∧ q.AgreesWith R o ov) ∧
      (chainUnderlying R o ov [H.state, H₂.state] ts h).length ≤ ts.length := by
  obtain ⟨_, _, hrot, hvis, _⟩ := secondHandoff_fields R D o ov pk1 pk2 H H₂ hH hH₂
  have hlaw := chainUnderlying_lawful R o ov [H.state, H₂.state] ts h
  have hagr := chainUnderlying_agrees_root R o ov H.state [H₂.state] ts h
  have hlen := chainUnderlying_length_le R o ov [H.state, H₂.state] ts h
  obtain ⟨s₁, c, res, src, P, hok, _, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
  exact ⟨hrot, hvis, rfl,
    fun q hq => ⟨underlyingList_lawful _ _ _ _ ts h q hq, underlyingList_agrees_self _ _ _ _ ts h q hq⟩,
    fun q hq => ⟨hlaw q hq, hagr q hq⟩, hlen⟩

/-- The event-list form of the two-link translation at the second hand-off: parity inputs are carried unchanged. -/
theorem secondHandoff_translation_events (H : Handoff) (hH : (stageRun R D o ov pk1).handoffResult o ov = some H)
    (R'' : StoredArcState) (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R'') :
    chainUnderlyingEvents R o ov [H.state, R''] evs h =
        underlyingEvents R o ov H.state (underlyingEvents H.state H.rotor H.vis R'' evs h)
          (underlyingEvents_lawful H.state H.rotor H.vis R'' evs h) ∧
      eventInputs (chainUnderlyingEvents R o ov [H.state, R''] evs h) = eventInputs evs := by
  have hin := chainUnderlyingEvents_inputs R o ov [H.state, R''] evs h
  obtain ⟨s₁, c, res, src, P, hok, _, rfl⟩ := (StageOutcome.handoffResult_some_iff o ov _ H).mp hH
  exact ⟨rfl, hin⟩

end Instances

section AuthenticInstances
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Timestamps at the authentic second hand-off**, under the hypotheses of `twoStagePackets_sound`: for a
transcript lawful at R″ whose recorded answers are H₂'s own oracle values, every recorded logical answer is the
T_{i+4} value; every question the two-link translation sends to the original oracles lies outside the domains of
R and R′ (and the terminal one), and carries the T_i value, which is also the T_{i+2} and the T_{i+4} value. -/
theorem secondHandoff_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    ∃ H H₂ : Handoff, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
      secondHandoff R D o ov pk1 pk2 = some H₂ ∧ H₂.state = R'' ∧
      ∀ (ts : List Query) (h : ∀ q ∈ ts, q.Lawful H₂.state), (∀ q ∈ ts, q.AgreesWith H₂.state H₂.rotor H₂.vis) →
        (∀ q ∈ ts, (∃ x r, q = .rotor x r ∧ ¬ H₂.state.Material x ∧
            r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols x)) ∨
          (∃ u b, q = .vis u b ∧ ¬ H₂.state.erase.NDom u ∧
            b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).visited u)) ∧
        ∀ q ∈ chainUnderlying R o ov [H.state, H₂.state] ts h,
          (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ ¬ H.state.Material x ∧ ¬ H₂.state.Material x ∧
            r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x) ∧ r = rotorOf (lapIter (i + 4) σ₀ x)) ∨
          (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧ ¬ H.state.erase.NDom u ∧
            ¬ ForcedVisited H.state u ∧ ¬ H₂.state.erase.NDom u ∧
            v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
            v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u ∧
            v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).visited u) := by
  obtain ⟨H, H₂, hH, hH₂, hst, hrot2, hvis2, hcr, _, _, _, _, _, _⟩ :=
    secondHandoff_actual hR hb hi hρ hD o ho ov hov pk1 pk2 hbudget hw hw11 hbudget' hw' hw11' R'' hR''
  refine ⟨H, H₂, hH, hH₂, hst, ?_⟩
  intro ts h hprov
  have hprov' : ∀ q ∈ ts, q.AgreesWith (chainRecord R [H.state, H₂.state]) (chainRotor R o [H.state, H₂.state])
      (chainVis R ov [H.state, H₂.state]) := by
    intro q hq
    have hp := hprov q hq
    cases q with
    | rotor x r =>
      intro hx
      exact (congrFun hrot2 ⟨x, hx⟩).symm.trans (hp hx)
    | vis u b =>
      intro hu
      exact (congrFun hvis2 ⟨u, hu⟩).symm.trans (hp hu)
  refine ⟨chainLogical_timestamps hb [H.state, H₂.state] i R o ov hcr.1 ho hov ts h hprov', ?_⟩
  intro q hq
  rcases chainUnderlying_timestamps_link hb H.state [H₂.state] i R o ov hcr.1 ho hov ts h q hq with
    ⟨x, r, rfl, hx, hr⟩ | ⟨u, v, rfl, hu, hterm, hv⟩
  · exact Or.inl ⟨x, r, rfl, hx 0 (by simp), hx 1 (by simp), hx 2 (by simp), hr 0 (by simp), hr 1 (by simp),
      hr 2 (by simp)⟩
  · exact Or.inr ⟨u, v, rfl, (hu 0 (by simp)).1, (hu 0 (by simp)).2, (hu 1 (by simp)).1, (hu 1 (by simp)).2, hterm,
      hv 0 (by simp), hv 1 (by simp), hv 2 (by simp)⟩

/-- **The finite evaluator of the nested adapter calls at the authentic second hand-off**: on R″'s requests it
returns the actual T_{i+4} values, and every question it sends is a lawful question to the ORIGINAL oracles,
carrying their own answer. Under the hypotheses of `twoStagePackets_sound`. -/
theorem secondHandoff_eval (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    ∃ H H₂ : Handoff, (stageRun R D o ov pk1).handoffResult o ov = some H ∧
      secondHandoff R D o ov pk1 pk2 = some H₂ ∧ H₂.state = R'' ∧
      ∀ rs : List (OracleRequest H₂.state),
        (chainEvalRequests R o ov [H.state, H₂.state] rs).1 = rs.map (OracleRequest.actual σ₀ hb (i + 4)) ∧
        ∀ q ∈ (chainEvalRequests R o ov [H.state, H₂.state] rs).2, q.Lawful R ∧ q.AgreesWith R o ov := by
  obtain ⟨H, H₂, hH, hH₂, hst, _, _, hcr, _, _, _, _, _, _⟩ :=
    secondHandoff_actual hR hb hi hρ hD o ho ov hov pk1 pk2 hbudget hw hw11 hbudget' hw' hw11' R'' hR''
  refine ⟨H, H₂, hH, hH₂, hst, fun rs => ⟨?_, fun q hq => ⟨chainEvalRequests_lawful R o ov [H.state, H₂.state] rs q hq,
    chainEvalRequests_agrees_self R o ov [H.state, H₂.state] rs q hq⟩⟩⟩
  exact chainEvalRequests_correct hb [H.state, H₂.state] i R o ov hcr.1 ho hov rs

end AuthenticInstances

/-! ## Observable hand-off data under the reviewed two-stage footprint agreement -/

section Det
variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk1 pk2 : InputPacket)

/-- **Equal observable hand-off data.** Agreement of a second ORIGINAL oracle pair with the first execution's
composed footprint (the reviewed `twoStagePackets_det` premise) gives the same second hand-off data — the same R″
and the same presentation, or no second hand-off for both. The retained oracle closures are not compared. -/
theorem secondHandoff_det
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂) :
    (secondHandoff R D o₂ ov₂ pk1 pk2).map Handoff.observed = (secondHandoff R D o ov pk1 pk2).map Handoff.observed := by
  unfold secondHandoff
  rw [← TwoStagePacketOutput.observe_secondHandoffData, ← TwoStagePacketOutput.observe_secondHandoffData,
    twoStagePackets_det R D o o₂ ov ov₂ pk1 pk2 hu]

/-- The first execution's second hand-off, read back from its two runs. -/
theorem secondHandoff_eq_of_runs (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result)
    (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h1 : stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok))
    (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
      (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis)
    (c₂ : Capture11) (res₂ src₂ : Node11Result) (P2 : TargetPayload)
    (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true)
    (h2 : stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
      (handoff R D P hok o ov).vis pk2 = .completed s₂ c₂ res₂ (.assembled src₂ P2 hok2)) :
    secondHandoff R D o ov pk1 pk2 = some (handoff (targetState R D P hok) (nextPresentation P) P2 hok2
      (rotorAdapter R o (targetState R D P hok)) (visAdapter R ov (targetState R D P hok))) :=
  (secondHandoff_some_iff R D o ov pk1 pk2 _).mpr ⟨s₁, c, res, src, P, hok, s₂, c₂, res₂, src₂, P2, hok2, h1, h2, rfl⟩

/-- **The second execution's second hand-off, explicitly.** Under the same agreement, when the first execution's
two stages complete with assembled payloads P and P2, the second execution hands on the reviewed hand-off of the
SAME payload P2 at the SAME state and presentation, with its OWN nested adapters over the second original pair —
the terminal oracles of the same record chain `[R′, R″]` from the second root. -/
theorem secondHandoff_det_explicit (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result)
    (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h1 : stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok))
    (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
      (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis)
    (c₂ : Capture11) (res₂ src₂ : Node11Result) (P2 : TargetPayload)
    (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true)
    (h2 : stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
      (handoff R D P hok o ov).vis pk2 = .completed s₂ c₂ res₂ (.assembled src₂ P2 hok2))
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂) :
    secondHandoff R D o₂ ov₂ pk1 pk2 = some (handoff (targetState R D P hok) (nextPresentation P) P2 hok2
      (rotorAdapter R o₂ (targetState R D P hok)) (visAdapter R ov₂ (targetState R D P hok))) := by
  have hH : (stageRun R D o ov pk1).handoffResult o ov = some (handoff R D P hok o ov) := by
    rw [h1]
    rfl
  have hfp := (twoStagePackets_handed R D o ov pk1 pk2 _ hH).2.1
  have hu1 : ∀ q, Event.query q ∈ (stageRun R D o ov pk1).footprint → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (by rw [hfp]; exact List.mem_append_left _ hq)
  have hf := stageRun_det R D o o₂ ov ov₂ pk1 hu1
  rw [h1] at hf
  obtain ⟨s₁', hs₁'⟩ := StageOutcome.forget_eq_completed hf
  have hH2 : (stageRun R D o₂ ov₂ pk1).handoffResult o₂ ov₂ = some (handoff R D P hok o₂ ov₂) := by
    rw [hs₁']
    rfl
  -- the second stage: the depth-one instance of the generic packet-stage lift
  have hu2 : ∀ q, Event.query q ∈ chainUnderlyingEvents R o ov [targetState R D P hok]
      (stageRun (chainRecord R [targetState R D P hok]) (nextPresentation P) (chainRotor R o [targetState R D P hok])
        (chainVis R ov [targetState R D P hok]) pk2).footprint
      (stageRun_footprint_lawful (chainRecord R [targetState R D P hok]) (nextPresentation P)
        (chainRotor R o [targetState R D P hok]) (chainVis R ov [targetState R D P hok]) pk2) →
      q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (by rw [hfp]; exact List.mem_append_right _ hq)
  have hf2 : (stageRun (handoff R D P hok o₂ ov₂).state (handoff R D P hok o₂ ov₂).presentation
      (handoff R D P hok o₂ ov₂).rotor (handoff R D P hok o₂ ov₂).vis pk2).forget =
      (stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
        (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis pk2).forget :=
    (chainStageRun_det R o o₂ ov ov₂ [targetState R D P hok] (nextPresentation P) pk2 hu2).1
  rw [h2] at hf2
  have hf2' : (stageRun (handoff R D P hok o₂ ov₂).state (handoff R D P hok o₂ ov₂).presentation
      (handoff R D P hok o₂ ov₂).rotor (handoff R D P hok o₂ ov₂).vis pk2).forget =
      .completed () c₂ res₂ (.assembled src₂ P2 hok2) := hf2
  obtain ⟨s₂', hs₂'⟩ := StageOutcome.forget_eq_completed hf2'
  rw [secondHandoff_of_handed R D o₂ ov₂ pk1 pk2 _ hH2, hs₂']
  rfl

/-- **Equal observable data, different retained closures**: under the same agreement, if the two original rotor
oracles differ at a cell outside the material of R, R′ and R″ (necessarily a cell the first execution never asked
about), the two second hand-offs have equal observable data and are nevertheless different — equality of the
retained oracle closures is not implied, and is not claimed. -/
theorem secondHandoff_det_closures (s₁ : StageInputs R D o ov) (c : Capture11) (res src : Node11Result)
    (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h1 : stageRun R D o ov pk1 = .completed s₁ c res (.assembled src P hok))
    (s₂ : StageInputs (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation
      (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis)
    (c₂ : Capture11) (res₂ src₂ : Node11Result) (P2 : TargetPayload)
    (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true)
    (h2 : stageRun (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation (handoff R D P hok o ov).rotor
      (handoff R D P hok o ov).vis pk2 = .completed s₂ c₂ res₂ (.assembled src₂ P2 hok2))
    (hu : ∀ q, Event.query q ∈ (twoStagePackets R D o ov pk1 pk2).footprint → q.AgreesWith R o₂ ov₂)
    (x : Cell)
    (hx : ∀ S ∈ [R, targetState R D P hok, targetState (targetState R D P hok) (nextPresentation P) P2 hok2],
      ¬ S.Material x)
    (hne : o₂ ⟨x, hx R List.mem_cons_self⟩ ≠ o ⟨x, hx R List.mem_cons_self⟩) :
    (secondHandoff R D o₂ ov₂ pk1 pk2).map Handoff.observed = (secondHandoff R D o ov pk1 pk2).map Handoff.observed ∧
      secondHandoff R D o₂ ov₂ pk1 pk2 ≠ secondHandoff R D o ov pk1 pk2 := by
  refine ⟨secondHandoff_det R D o o₂ ov ov₂ pk1 pk2 hu, ?_⟩
  rw [secondHandoff_det_explicit R D o o₂ ov ov₂ pk1 pk2 s₁ c res src P hok h1 s₂ c₂ res₂ src₂ P2 hok2 h2 hu,
    secondHandoff_eq_of_runs R D o ov pk1 pk2 s₁ c res src P hok h1 s₂ c₂ res₂ src₂ P2 hok2 h2]
  intro heq
  have hrot := ((handoff_eq_iff (targetState R D P hok) (nextPresentation P) P2 hok2
    (rotorAdapter R o (targetState R D P hok)) (rotorAdapter R o₂ (targetState R D P hok))
    (visAdapter R ov (targetState R D P hok)) (visAdapter R ov₂ (targetState R D P hok))).mp (Option.some.inj heq)).1
  exact chainRotor_ne_of_ne R o o₂ [targetState R D P hok, targetState (targetState R D P hok) (nextPresentation P) P2 hok2]
    x hx hne hrot

end Det

end TurmiteLean.Parity
