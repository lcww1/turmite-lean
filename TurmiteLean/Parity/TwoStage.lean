import TurmiteLean.Parity.StageProvenance

/-!
# The conditional two-stage composition S_i → S_{i+2} → S_{i+4}

The reviewed pipeline (nodes (1)–(11), `node11RunOf`), the target-state assembly (`assemble`, `targetState`) and
the re-entry hand-off (`handoffOf`, `handoff`) are generic in the record, the presentation and the restricted
oracles. This module runs the SAME pipeline a second time, at the authentically handed state: R′ = the
assembled `targetState R D P hok`, D′ = its `nextPresentation P`, and the T_{i+2} oracles `rotorAdapter R o R′`,
`visAdapter R ov R′`, which retain the ORIGINAL record and the ORIGINAL external oracles. Nothing is duplicated:
every node-(5)–(11) construction of the second stage is the reviewed one.

* **Supplied inputs** (`StageInputs`): one stage's fresh budgets and vectors as a dependent record — node-(5)
  budgets by position in the site list, node-(7) budgets by position in the GENERATED contexts, the node-(7)
  compressed vector on its OWN generated schedule, node-(9) budgets by position in the generated sites, node-(11)
  budgets and the node-(11) vector likewise. Data only: no correctness assumption, nothing chosen from an
  existence proof. The second stage's inputs are a supplied function `HandedInputs` of the hand-off, so they are
  indexed by the second stage's own generated contexts, sites and schedules at the handed state.
* **The composition** (`twoStageOf`, `twoStage`): the first stage runs and assembles; `handoffOf` hands on the
  assembled record; a handed record is consumed — the reviewed pipeline runs at its state, presentation and
  adapters and its output is assembled by the reviewed `assemble`; a non-handed first-stage output is propagated
  as `stopped` with NO second-stage run and no placeholder geometry (`twoStage_stopped_of`); on the handed branch the
  second stage's readiness gates are the reviewed ones — no payload, malformed, incomplete with the unresolved
  cells listed, or assembled (`twoStage_second_gates`, `twoStage_continued_inv`). The first-stage
  output — and through it the first-stage assembly output and node-(11) result — is retained on every branch,
  a later second-stage failure included (`twoStage_first`, `twoStage_first_src`). The operational definitions
  take no σ₀, return index, history, semantic tiling or correctness certificate.
* **The authentic first hand-off** (`handed_actual`, soundness form; `twoStage_handoff_actual`, completion form):
  whatever hand-off the first stage actually produces is the hand-off of the pipeline's own payload; its state
  realises T_{i+2}, its next presentation presents it, its adapters are correct at T_{i+2} and i+2 is odd — all
  DERIVED (through `targetState_realises` and `handoff_actual`), never assumed.
* **The second stage's generated data at the absolute index i+2** (`stage2_node7_actual`, `stage2_node9_actual`,
  `stage2_node10_actual`, `stage2_node11_actual`): contexts, sites and domains are generated from the second
  stage's own captured outputs by the reviewed factories, and provenance, validity and coverage come from the
  reviewed theorems at the shifted index — none is a premise. **Timestamps** (`stage2_geometry_timestamps`,
  `stage2_parity_traces`): the second stage's parity traces return T_{i+2} crossing labels; its prefix and node-(5)
  geometry describe T_{i+4}; its Γ_{i+5} replay and fossil geometry describe T_{i+5}; its N and π describe T_{i+4}.
* **Residual inputs and caches** (`stage_folds_from_empty`): each preparation and completed parity fold of either
  stage is threaded from the prescribed EMPTY cache — never from a dummy preparation cache, a first-stage cache or
  another phase's labels; the second stage's vectors carry their own `CompCorrect` premises at i+2.
* **Composition**: soundness of a successful composition (`twoStage_sound`: no node-(11) budget at either stage) is
  kept separate from completion (`twoStage_realises`: under adequate node-(11) budgets at both stages the
  composition reaches the assembled second target R″ with `RealisesArcs R″ σ₀ (i + 4)`); the field-by-field
  correspondence against the actual walker states at T_{i+4} and T_{i+5} (`twoStage_fields`); the closure premises
  of nodes (5) and (9) at BOTH stages discharged through the reviewed adequate-fuel theorems
  (`foldSites_complete_of_budgets`, `foldFossils_complete_of_budgets`, via `node9_closed_of_budgets`) in
  `twoStage_realises_of_budgets` — the remaining premises are then period budgets and vector correctness only.

Not claimed: arbitrary iteration or a third stage, joint caches or vectors, automatic budgets, executable
extraction, autonomy of the stored state or a fixed-domain closure (the adapters keep the ORIGINAL record and
oracles), or an answer-independent joint schedule (the second stage's items depend on the first stage's
answers through the handed payload).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## A stage's supplied inputs -/

/-- **One stage's supplied budgets and vectors**, organised as a dependent record: every field is indexed by the
stage's own site list, generated contexts, generated sites or generated schedules. Data only. -/
structure StageInputs (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) where
  b : Fin (siteListOf R D).length → Nat
  b7 : Fin (node7ContextsOf R D o b).length → Nat
  w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity
  b9 : Fin (node9Sites R D o b ov b7 w).length → Nat
  b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat
  w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity

/-- The second stage's supplied inputs: a record for each hand-off, indexed by that hand-off's own state,
presentation and adapters. -/
abbrev HandedInputs : Type := (h : Handoff) → StageInputs h.state h.presentation h.rotor h.vis

section Stage
variable {R : StoredArcState} {D : List Cell} {o : {c : Cell // ¬ R.Material c} → Rotor}
  {ov : {u : Cell // ¬ R.erase.NDom u} → Bool}

/-- The stage's node-(7) items: the generated contexts with their supplied budgets. -/
noncomputable def StageInputs.items7 (inp : StageInputs R D o ov) : List (DecisionContext × Nat) := node7Items R D o inp.b inp.b7
/-- The stage's node-(7) schedule. -/
noncomputable def StageInputs.schedule7 (inp : StageInputs R D o ov) : List ParityRequest := scheduleD R o ov inp.items7
/-- The stage's generated node-(9) sites. -/
noncomputable def StageInputs.sites9 (inp : StageInputs R D o ov) : List (Cell × Side) := node9Sites R D o inp.b ov inp.b7 inp.w
/-- The stage's node-(9) output. -/
noncomputable def StageInputs.run9 (inp : StageInputs R D o ov) : Node9Output := node9Run R D o inp.b ov inp.b7 inp.w inp.b9
/-- The stage's node-(10) output. -/
noncomputable def StageInputs.run10 (inp : StageInputs R D o ov) : Node10Output := node10Run R D o inp.b ov inp.b7 inp.w inp.b9
/-- The stage's node-(11) items. -/
noncomputable def StageInputs.items11 (inp : StageInputs R D o ov) : List (DecisionContext × Nat) := node11Items R D inp.run10 inp.b11
/-- The stage's node-(11) schedule. -/
noncomputable def StageInputs.schedule11 (inp : StageInputs R D o ov) : List ParityRequest := scheduleD R o ov inp.items11
/-- **The stage's run**: the reviewed public composition through node (11). -/
noncomputable def StageInputs.run (inp : StageInputs R D o ov) : Node11Result :=
  node11RunOf R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11
/-- The stage's chronological transcript: the reviewed `node11Chronological`. -/
noncomputable def StageInputs.chronological (inp : StageInputs R D o ov) : List Event :=
  node11Chronological R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11
/-- **The stage's assembly**: the reviewed target-state assembly of its run. -/
noncomputable def StageInputs.assembled (inp : StageInputs R D o ov) : TargetOutput R D := assemble R D inp.run
/-- The stage's hand-off output: the reviewed `handoffOf` on its assembly. -/
noncomputable def StageInputs.handoffOutput (inp : StageInputs R D o ov) : HandoffOutput R D := handoffOf R D o ov inp.assembled
/-- The reviewed event bound of the stage. -/
noncomputable def StageInputs.bound (inp : StageInputs R D o ov) : Nat :=
  budgetTotal (siteListOf R D) inp.b + eventBudgetX inp.items7 + eventBudgetX inp.items7 + budgetTotal inp.sites9 inp.b9 +
    inp.run10.domain.length + eventBudgetX inp.items11 + eventBudgetX inp.items11

theorem StageInputs.run_eq (inp : StageInputs R D o ov) :
    inp.run = node11RunOf R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11 := rfl

theorem StageInputs.assembled_eq (inp : StageInputs R D o ov) :
    inp.assembled = assemble R D (node11RunOf R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11) := rfl

/-- The stage's chronological transcript is lawful for its OWN record. -/
theorem StageInputs.chronological_lawful (inp : StageInputs R D o ov) : ∀ ev ∈ inp.chronological, ev.Lawful R :=
  node11Chronological_lawful R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11

/-- The reviewed event bound of the stage's chronological transcript. -/
theorem StageInputs.chronological_length (inp : StageInputs R D o ov) : inp.chronological.length ≤ inp.bound :=
  node11Chronological_length R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11

/-- **Logical-answer provenance of a whole stage**, from its executions. -/
theorem StageInputs.chronological_agrees_self (inp : StageInputs R D o ov) :
    ∀ q, Event.query q ∈ inp.chronological → q.AgreesWith R o ov :=
  node11Chronological_agrees_self R o ov D inp.b inp.b7 inp.w inp.b9 inp.b11 inp.w11

/-- The assembly retains the stage's run. -/
theorem StageInputs.assembled_src (inp : StageInputs R D o ov) : inp.assembled.src = inp.run := assemble_src R D inp.run

/-- **Each parity phase starts from the prescribed empty cache**: both dummy preparations and both completed
compressed folds of the stage are threaded from `CurveCache.empty` — no dummy cache, no other stage's cache, no
other phase's labels seed them. -/
theorem stage_folds_from_empty (inp : StageInputs R D o ov) :
    ThreadedDX CurveCache.empty (foldDXFromEmpty R o ov dummyAnswer inp.items7).1 (foldDXFromEmpty R o ov dummyAnswer inp.items7).2.1 ∧
    ThreadedDX CurveCache.empty (compressedFold R o ov inp.items7 inp.w).1 (compressedFold R o ov inp.items7 inp.w).2.1 ∧
    ThreadedDX CurveCache.empty (foldDXFromEmpty R o ov dummyAnswer inp.items11).1 (foldDXFromEmpty R o ov dummyAnswer inp.items11).2.1 ∧
    ThreadedDX CurveCache.empty (compressedFold R o ov inp.items11 inp.w11).1 (compressedFold R o ov inp.items11 inp.w11).2.1 :=
  ⟨receiptsDX_threaded R o ov _ _ CurveCache.empty, receiptsDX_threaded R o ov _ _ CurveCache.empty,
    receiptsDX_threaded R o ov _ _ CurveCache.empty, receiptsDX_threaded R o ov _ _ CurveCache.empty⟩

/-- The stage's parity inputs are its OWN: bookkeeping zeros in either preparation, the decoded coordinates of its
own node-(7) vector in the node-(7) fold and of its own node-(11) vector in the node-(11) fold. -/
theorem StageInputs.chronological_inputs (inp : StageInputs R D o ov) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ inp.chronological) :
    (Event.input req v ∈ prepFootprint R o ov inp.items7 ∧ v = 0) ∨
    (Event.input req v ∈ (node7Run R D o inp.b ov inp.b7 inp.w).events ∧
      v = decode inp.schedule7 (expand inp.schedule7 inp.w) req) ∨
    (Event.input req v ∈ prepFootprint R o ov inp.items11 ∧ v = 0) ∨
    (Event.input req v ∈ inp.run.events ∧ v = decode inp.schedule11 (expand inp.schedule11 inp.w11) req) :=
  node11Chronological_inputs R D o inp.b ov inp.b7 inp.w inp.b9 inp.b11 inp.w11 req v h

end Stage

/-! ## The composed output -/

/-- The output of the two-stage composition. -/
inductive TwoStageOutput (R : StoredArcState) (D : List Cell) where
  /-- The first stage handed nothing on: its hand-off output (with the assembly output and the node-(11) result)
  is retained, and the second stage is NOT started. -/
  | stopped (first : HandoffOutput R D)
  /-- The first stage handed on `h`: the second stage ran at the handed state and its assembly output is retained,
  whichever of its branches it took. -/
  | continued (first : HandoffOutput R D) (h : Handoff) (second : TargetOutput h.state h.presentation)

section Output
variable {R : StoredArcState} {D : List Cell}

/-- The first-stage output, retained on every branch. -/
def TwoStageOutput.first : TwoStageOutput R D → HandoffOutput R D
  | .stopped f => f
  | .continued f _ _ => f

/-- The interpreted second target: only when the second stage assembled. -/
noncomputable def TwoStageOutput.state : TwoStageOutput R D → Option StoredArcState
  | .stopped _ => none
  | .continued _ _ s => s.state

def TwoStageOutput.isAssembled : TwoStageOutput R D → Bool
  | .stopped _ => false
  | .continued _ _ s => s.isAssembled

end Output

/-- **The second stage on a hand-off output**: a handed record is consumed — the reviewed pipeline runs at its state,
presentation and adapters with the inputs supplied for it, and the run is assembled by the reviewed `assemble`; any
other output is propagated and nothing is started. -/
noncomputable def twoStageOf {R : StoredArcState} {D : List Cell} (first : HandoffOutput R D) (in2 : HandedInputs) :
    TwoStageOutput R D :=
  match first with
  | .notAssembled src => .stopped (.notAssembled src)
  | .handed src P hok h => .continued (.handed src P hok h) h (in2 h).assembled

/-- **The two-stage composition** S_i → S_{i+2} → S_{i+4}: the first stage, its assembly and hand-off, then the
second stage at the handed state. -/
noncomputable def twoStage (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs) : TwoStageOutput R D :=
  twoStageOf in1.handoffOutput in2

section Branches
variable {R : StoredArcState} {D : List Cell} (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in1 : StageInputs R D o ov) (in2 : HandedInputs)

theorem twoStageOf_notAssembled (src : TargetOutput R D) :
    twoStageOf (.notAssembled src) in2 = .stopped (.notAssembled src) := rfl

theorem twoStageOf_handed (src : TargetOutput R D) (P : TargetPayload) (hok : targetAvailable R D P = true) (h : Handoff) :
    twoStageOf (.handed src P hok h) in2 = .continued (.handed src P hok h) h (in2 h).assembled := rfl

/-- **The first-stage output is retained on every branch.** -/
theorem twoStageOf_first (first : HandoffOutput R D) : (twoStageOf first in2).first = first := by
  cases first <;> rfl

theorem twoStage_first : (twoStage R D o ov in1 in2).first = in1.handoffOutput := twoStageOf_first in2 _

/-- Through the first-stage output, the first-stage assembly output and node-(11) run are retained too —
including after a second-stage failure. -/
theorem twoStage_first_src :
    (twoStage R D o ov in1 in2).first.src = in1.assembled ∧ (twoStage R D o ov in1 in2).first.src.src = in1.run := by
  rw [twoStage_first]
  exact ⟨handoffOf_src R D o ov in1.assembled, handoffOf_src_src R D o ov in1.run⟩

/-- **A non-assembled first stage is propagated**: no second-stage run, no state. -/
theorem twoStage_stopped_of (h : in1.assembled.isAssembled = false) :
    twoStage R D o ov in1 in2 = .stopped in1.handoffOutput ∧ (twoStage R D o ov in1 in2).state = none := by
  unfold twoStage StageInputs.handoffOutput
  cases hout : in1.assembled with
  | assembled src P hok =>
    rw [hout] at h
    cases h
  | noPayload src => exact ⟨rfl, rfl⟩
  | malformed src P => exact ⟨rfl, rfl⟩
  | incomplete src P mN mPi => exact ⟨rfl, rfl⟩

/-- **An assembled first stage is handed on and consumed**: the second stage runs at the hand-off of the
assembled payload, with the adapters over the ORIGINAL record and oracles. -/
theorem twoStage_of_assembled (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h : in1.assembled = .assembled src P hok) :
    in1.handoffOutput = .handed (.assembled src P hok) P hok (handoff R D P hok o ov) ∧
    twoStage R D o ov in1 in2 =
      .continued (.handed (.assembled src P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
        (in2 (handoff R D P hok o ov)).assembled := by
  have hh : in1.handoffOutput = .handed (.assembled src P hok) P hok (handoff R D P hok o ov) := by
    unfold StageInputs.handoffOutput
    rw [h]
    rfl
  refine ⟨hh, ?_⟩
  unfold twoStage
  rw [hh]
  rfl

/-- **Inversion of a continued output**: the hand-off it carries is the first stage's actual hand-off, and its second
component is the reviewed assembly of the second stage's run with the inputs supplied for that hand-off. -/
theorem twoStage_continued_inv (f : HandoffOutput R D) (H : Handoff) (s : TargetOutput H.state H.presentation)
    (h : twoStage R D o ov in1 in2 = .continued f H s) :
    in1.handoffOutput.result = some H ∧ f = in1.handoffOutput ∧ s = (in2 H).assembled := by
  unfold twoStage at h
  cases hg : in1.handoffOutput with
  | notAssembled src =>
    rw [hg] at h
    cases h
  | handed src P hok h' =>
    rw [hg] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- **The interpreted second target exists exactly when both stages assembled**, and it is the reviewed
`targetState` of the second stage's own payload at the handed state and presentation. -/
theorem twoStage_state_some_iff (S : StoredArcState) :
    (twoStage R D o ov in1 in2).state = some S ↔
      ∃ (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true),
        in1.assembled = .assembled src P hok ∧
        ∃ (P2 : TargetPayload) (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
          (in2 (handoff R D P hok o ov)).run.payload = some P2 ∧
          payloadWellFormed (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true ∧
          S = targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2 := by
  constructor
  · intro h
    cases hout : in1.assembled with
    | assembled src P hok =>
      rw [(twoStage_of_assembled o ov in1 in2 src P hok hout).2] at h
      exact ⟨src, P, hok, rfl, (assemble_state_some_iff _ _ _ S).mp h⟩
    | noPayload src =>
      rw [(twoStage_stopped_of o ov in1 in2 (by rw [hout]; rfl)).2] at h
      cases h
    | malformed src P =>
      rw [(twoStage_stopped_of o ov in1 in2 (by rw [hout]; rfl)).2] at h
      cases h
    | incomplete src P mN mPi =>
      rw [(twoStage_stopped_of o ov in1 in2 (by rw [hout]; rfl)).2] at h
      cases h
  · rintro ⟨src, P, hok, hout, hrest⟩
    rw [(twoStage_of_assembled o ov in1 in2 src P hok hout).2]
    exact (assemble_state_some_iff _ _ _ S).mpr hrest

/-- **The second stage's readiness gates are the reviewed ones**: on the handed branch, the composition ends with
the reviewed assembly of the second run — `noPayload` when the second chain is not on its successful branch,
`malformed` when its payload is not well formed, `incomplete` (the unresolved cells listed) when availability
fails, `assembled` otherwise; nothing is filled in or invented. -/
theorem twoStage_second_gates (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (h : in1.assembled = .assembled src P hok) :
    ((in2 (handoff R D P hok o ov)).run.payload = none →
      twoStage R D o ov in1 in2 =
        .continued (.handed (.assembled src P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
          (.noPayload (in2 (handoff R D P hok o ov)).run)) ∧
    (∀ P2, (in2 (handoff R D P hok o ov)).run.payload = some P2 →
      payloadWellFormed (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = false →
      twoStage R D o ov in1 in2 =
        .continued (.handed (.assembled src P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
          (.malformed (in2 (handoff R D P hok o ov)).run P2)) ∧
    (∀ P2, (in2 (handoff R D P hok o ov)).run.payload = some P2 →
      payloadWellFormed (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true →
      targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = false →
      twoStage R D o ov in1 in2 =
        .continued (.handed (.assembled src P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
          (.incomplete (in2 (handoff R D P hok o ov)).run P2
            (missingN (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2)
            (missingPi (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2))) ∧
    (∀ P2 (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      (in2 (handoff R D P hok o ov)).run.payload = some P2 →
      payloadWellFormed (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true →
      twoStage R D o ov in1 in2 =
        .continued (.handed (.assembled src P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
          (.assembled (in2 (handoff R D P hok o ov)).run P2 hok2)) := by
  obtain ⟨_, htwo⟩ := twoStage_of_assembled o ov in1 in2 src P hok h
  refine ⟨fun hP => ?_, fun P2 hP hwf => ?_, fun P2 hP hwf hav => ?_, fun P2 hok2 hP hwf => ?_⟩
  · have e : (in2 (handoff R D P hok o ov)).assembled = .noPayload (in2 (handoff R D P hok o ov)).run :=
      assemble_noPayload _ _ _ hP
    rw [htwo, e]
  · have e : (in2 (handoff R D P hok o ov)).assembled = .malformed (in2 (handoff R D P hok o ov)).run P2 :=
      assemble_malformed _ _ _ P2 hP hwf
    rw [htwo, e]
  · have e : (in2 (handoff R D P hok o ov)).assembled =
        .incomplete (in2 (handoff R D P hok o ov)).run P2
          (missingN (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2)
          (missingPi (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2) :=
      assemble_incomplete _ _ _ P2 hP hwf hav
    rw [htwo, e]
  · have e : (in2 (handoff R D P hok o ov)).assembled = .assembled (in2 (handoff R D P hok o ov)).run P2 hok2 :=
      assemble_assembled _ _ _ P2 hP hwf hok2
    rw [htwo, e]

end Branches

/-! ## Inversion of an assembled output; closure from adequate node-(9) budgets -/

/-- An assembled output comes from its own source run, whose payload it carries. -/
theorem assemble_assembled_inv (R : StoredArcState) (D : List Cell) (res src : Node11Result) (P : TargetPayload)
    (hok : targetAvailable R D P = true) (h : assemble R D res = .assembled src P hok) :
    src = res ∧ res.payload = some P ∧ payloadWellFormed R D P = true := by
  cases hP : res.payload with
  | none =>
    rw [assemble_noPayload R D res hP] at h
    cases h
  | some P' =>
    cases hwf : payloadWellFormed R D P'
    · rw [assemble_malformed R D res P' hP hwf] at h
      cases h
    · cases hav : targetAvailable R D P'
      · rw [assemble_incomplete R D res P' hP hwf hav] at h
        cases h
      · rw [assemble_assembled R D res P' hP hwf hav] at h
        cases h
        exact ⟨rfl, rfl, hwf⟩

section Closure
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Closure of the node-(9) receipts from adequate supplied budgets**: a budget at least a minimal T_{i+3}
period of each generated site's component closes every fossil trace — through the reviewed
`foldFossils_complete_of_budgets`, with the generated sites' soundness from the reviewed node-(8) results. -/
theorem node9_closed_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (hbud9 : ∀ (k : Nat) (hk : k < (node9Sites R D o b ov b7 w).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀))
        ⟨((node9Sites R D o b ov b7 w)[k]'hk).1, ((node9Sites R D o b ov b7 w)[k]'hk).2⟩, L.length ≤ b9 ⟨k, hk⟩) :
    AllClosed (node9Run R D o b ov b7 w b9).receipts := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have hs : SitesSound σ₀ (i + 3) (node9Sites R D o b ov b7 w) := by
    rw [node9Sites_of_complete hR hb hD o ho b hall ov b7 w hc]
    exact canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw
  have hrec : (node9Run R D o b ov b7 w b9).receipts =
      foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o (node9Sites R D o b ov b7 w) b9 := by
    unfold node9Run
    rw [node9_receipts_complete R D o _ hc b9, node9Bundle_actual hR hb hD o ho b hall ov b7 w]
    rfl
  rw [hrec]
  exact foldFossils_complete_of_budgets hR hb hD o ho b (node9Sites R D o b ov b7 w) hs b9 hbud9

end Closure

/-! ## The authentic first hand-off inside the composition -/

section Handed
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **The authentic first hand-off, soundness form** (no node-(11) budget premise): whatever hand-off the first
stage actually produces is the hand-off of the pipeline's own payload; its state realises T_{i+2}; its next
presentation presents it; its adapters are correct at T_{i+2}; i+2 is odd. Derived, never assumed. -/
theorem handed_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    (∃ (P : TargetPayload) (hok : targetAvailable R D P = true), H = handoff R D P hok o ov ∧
      in1.assembled = .assembled in1.run P hok ∧ in1.run.payload = some P) ∧
    RealisesArcs H.state σ₀ (i + 2) ∧ PresentsOld H.state H.presentation ∧
    RotorOracleCorrect σ₀ hb (i + 2) H.state H.rotor ∧ VisOracleCorrect σ₀ hb (i + 2) H.state.erase H.vis ∧
    (i + 2) % 2 = 1 := by
  obtain ⟨src, P, hok, hout, rfl⟩ := (handoffOf_result_some_iff R D o ov in1.assembled H).mp hH
  obtain ⟨hsrc, hpay, _⟩ := assemble_assembled_inv R D in1.run src P hok hout
  subst hsrc
  refine ⟨⟨P, hok, rfl, hout, hpay⟩, ?_, presentsOld_targetState R D P hok,
    handoff_rotor_correct hR hb o ho D P hok ov, handoff_vis_correct hR hb ov hov D P hok o, by omega⟩
  exact targetState_realises hR hb hi hρ hD o ho ov hov in1.b hall in1.b7 in1.w hw hbudget in1.b9 hall9 in1.b11 in1.w11
    hw11 P hpay hok

/-- **The authentic first hand-off, completion form**: with adequate node-(11) budgets as well, the first stage
assembles and is handed on, and the composition continues at that hand-off. -/
theorem twoStage_handoff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (hbudget11 : ∀ x ∈ in1.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (in2 : HandedInputs) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      in1.assembled = .assembled in1.run P hok ∧
      in1.handoffOutput = .handed (.assembled in1.run P hok) P hok (handoff R D P hok o ov) ∧
      in1.handoffOutput.result = some (handoff R D P hok o ov) ∧
      twoStage R D o ov in1 in2 =
        .continued (.handed (.assembled in1.run P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
          (in2 (handoff R D P hok o ov)).assembled ∧
      RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
      PresentsOld (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation ∧
      RotorOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor ∧
      VisOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state.erase (handoff R D P hok o ov).vis ∧
      (i + 2) % 2 = 1 := by
  obtain ⟨P, hok, _, hasm, hreal⟩ :=
    assemble_actual hR hb hi hρ hD o ho ov hov in1.b hall in1.b7 in1.w hw hbudget in1.b9 hall9 in1.b11 in1.w11 hw11 hbudget11
  have hasm' : in1.assembled = .assembled in1.run P hok := hasm
  obtain ⟨hh, htwo⟩ := twoStage_of_assembled o ov in1 in2 in1.run P hok hasm'
  refine ⟨P, hok, hasm', hh, ?_, htwo, hreal, presentsOld_targetState R D P hok,
    handoff_rotor_correct hR hb o ho D P hok ov, handoff_vis_correct hR hb ov hov D P hok o, by omega⟩
  rw [hh]
  rfl

end Handed

/-! ## The second stage's generated data at the absolute index i+2 -/

section Generated
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Node (7) of the second stage**: its contexts are generated by the reviewed factory from the second stage's
own captured outputs (provenance), every item is valid at the absolute index i+2, and every node-(7) cell at
i+2 is represented — through the reviewed results at the shifted index. -/
theorem stage2_node7_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    node7ContextsOf H.state H.presentation H.rotor (in2 H).b =
        node7Contexts H.state (reconstructGamma H.state H.presentation).path
          (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b)) ∧
      (∀ x ∈ (in2 H).items7, ValidContext σ₀ (i + 2) x.1) ∧
      (∀ y, Node7Domain σ₀ (i + 2) y → ∃ ctx ∈ node7ContextsOf H.state H.presentation H.rotor (in2 H).b, ctx.cell = y) := by
  obtain ⟨_, hreal, hpres, hrot, _, _⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  have hc := node7ContextsOf_actual hreal hb hpres H.rotor hrot (in2 H).b (hall' H hH)
  refine ⟨hc, node7_items_valid hreal hb hpres H.rotor hrot (in2 H).b (hall' H hH) (in2 H).items7
    (node7Items_carries hreal hb hpres H.rotor hrot (in2 H).b (hall' H hH) (in2 H).b7), fun y hy => ?_⟩
  rw [hc]
  exact node7Domain_represented hreal hb hpres H.rotor hrot (in2 H).b (hall' H hH) y hy

/-- **Node (9) of the second stage**: with the second stage's node-(7) vector correct at i+2 and its node-(7)
budgets adequate at T_{i+2}, its sites are the canonical sites of its own replay and parity, sound and complete at
the absolute index i+5. -/
theorem stage2_node9_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    (in2 H).sites9 =
        canonicalSites (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
          (assembledParity3 H.state (reconstructGamma H.state H.presentation).path
            (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
            (compressedFold H.state H.rotor H.vis (in2 H).items7 (in2 H).w).1) ∧
      SitesSound σ₀ (i + 5) (in2 H).sites9 ∧ SitesComplete σ₀ (i + 5) (in2 H).sites9 := by
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  have hc := node9_complete_actual hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
    (in2 H).w (hw' H hH) (hbudget' H hH)
  have heq := node9Sites_of_complete hreal hb hpres H.rotor hrot (in2 H).b (hall' H hH) H.vis (in2 H).b7 (in2 H).w hc
  have heq' : (in2 H).sites9 = _ := heq
  refine ⟨heq', ?_, ?_⟩
  · rw [heq']
    exact canonicalSites_sitesSound hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
      (in2 H).w (hw' H hH)
  · rw [heq']
    exact canonicalSites_sitesComplete hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
      (in2 H).w (hw' H hH) (hbudget' H hH)

/-- **Node (10) of the second stage**: with its fossil receipts closed, its table's domain is exactly dom(N) at the
absolute index i+4, and the lookup returns the actual T_{i+4} visited flag there. -/
theorem stage2_node10_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    (∀ u, u ∈ (in2 H).run10.domain ↔ NDomain σ₀ (i + 4) u) ∧
      ∀ u, NDomain σ₀ (i + 4) u →
        tableLookup (in2 H).run10.tbl u = some ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).visited u) := by
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  exact ⟨fun u => node10_domain_actual hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
      (in2 H).w (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH) u,
    fun u hu => node10_lookup_actual hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
      (in2 H).w (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH) u hu⟩

/-- **Node (11) of the second stage**: its contexts are generated from its own replay and fossil receipts, every item
is valid at i+2, every node-(11) cell at i+2 is represented, and its target domain is exactly Π at the absolute index
i+4. -/
theorem stage2_node11_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    node11ContextsOf H.state H.presentation (in2 H).run10 =
        node11Contexts H.state H.presentation
          (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
          (in2 H).run9.receipts ∧
      (∀ x ∈ (in2 H).items11, ValidContext σ₀ (i + 2) x.1) ∧
      (∀ z, Node11Domain σ₀ (i + 2) z → ∃ ctx ∈ node11ContextsOf H.state H.presentation (in2 H).run10, ctx.cell = z) ∧
      (∀ z, z ∈ piDomainList H.state H.presentation
          (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
          (in2 H).run9.receipts ↔ PiDomain σ₀ (i + 4) z) := by
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  have hall2 := hall' H hH
  have hc := node9_complete_actual hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7
    (in2 H).w (hw' H hH) (hbudget' H hH)
  have hs := canonicalSites_sitesSound hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7
    (in2 H).w (hw' H hH)
  have hcomp := canonicalSites_sitesComplete hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7
    (in2 H).w (hw' H hH) (hbudget' H hH)
  have hrec := node9_receipts_of_complete hreal hb hpres H.rotor hrot (in2 H).b hall2 H.vis (in2 H).b7 (in2 H).w hc (in2 H).b9
  have h9 : AllClosed (node9Run H.state H.presentation H.rotor (in2 H).b H.vis (in2 H).b7 (in2 H).w (in2 H).b9).receipts :=
    hall9' H hH
  rw [hrec] at h9
  have hctx := node11ContextsOf_actual hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7
    (in2 H).w (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH)
  refine ⟨hctx, fun x hx => node11_items_valid hreal hb hpres H.rotor hrot (in2 H).b hall2 _ hs hcomp _ h9 _
    (node11Items_carries hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7 (in2 H).w (hw' H hH)
      (hbudget' H hH) (in2 H).b9 (hall9' H hH) (in2 H).b11) x hx, fun z hz => ?_, fun z => ?_⟩
  · have hctx' : node11ContextsOf H.state H.presentation (in2 H).run10 =
        node11Contexts H.state H.presentation
          (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
          (node9Run H.state H.presentation H.rotor (in2 H).b H.vis (in2 H).b7 (in2 H).w (in2 H).b9).receipts := hctx
    rw [hctx', hrec]
    exact node11Domain_represented hreal hb hpres H.rotor hrot (in2 H).b hall2 _ hs hcomp _ h9 z hz
  · show z ∈ piDomainList H.state H.presentation
        (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
        (node9Run H.state H.presentation H.rotor (in2 H).b H.vis (in2 H).b7 (in2 H).w (in2 H).b9).receipts ↔ _
    rw [hrec]
    exact piDomainList_iff hreal hb hpres H.rotor hrot (in2 H).b hall2 _ hs hcomp _ h9 z

end Generated

/-- **The second stage's parity phases ARE the adapted schedule interface** of the previous milestone, at the
authentic hand-off: its node-(7) and node-(11) schedules are `adaptedScheduleD`, its preparations
`adaptedPrepFootprint`, its completed folds `adaptedCompressedFold`, over the ORIGINAL record and oracles — by
definition, so every result proved there applies to the second stage verbatim. -/
theorem stage2_adapted_interface {R : StoredArcState} {D : List Cell} (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (in2 : HandedInputs) (P : TargetPayload)
    (hok : targetAvailable R D P = true) :
    (in2 (handoff R D P hok o ov)).schedule7 = adaptedScheduleD R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items7 ∧
    (in2 (handoff R D P hok o ov)).schedule11 = adaptedScheduleD R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items11 ∧
    prepFootprint (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items7 = adaptedPrepFootprint R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items7 ∧
    prepFootprint (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items11 = adaptedPrepFootprint R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items11 ∧
    compressedFold (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items7 (in2 (handoff R D P hok o ov)).w =
      adaptedCompressedFold R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items7 (in2 (handoff R D P hok o ov)).w ∧
    compressedFold (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor (handoff R D P hok o ov).vis (in2 (handoff R D P hok o ov)).items11 (in2 (handoff R D P hok o ov)).w11 =
      adaptedCompressedFold R o ov (handoff R D P hok o ov).state (in2 (handoff R D P hok o ov)).items11 (in2 (handoff R D P hok o ov)).w11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Timestamps of the second stage, explicitly -/

section Timestamps
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **The second stage's geometry, with explicit absolute timestamps**: its prefix reconstruction and its node-(5)
companions describe T_{i+4}; its Γ_{i+5} replay and its fossils describe T_{i+5}; its visitedness table and its
parity output describe T_{i+4}. -/
theorem stage2_geometry_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    (∀ a, a ∈ reconstructedArcs H.state (reconstructGamma H.state H.presentation).path ↔
      arcsOf (tiling (lapIter (i + 4) σ₀)) (OnGamma (lapIter (i + 4) σ₀)) a) ∧
    (∀ a, a ∈ completedArcs (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b) ↔
      arcsOf (tiling (lapIter (i + 4) σ₀)) (OnCompanion (lapIter (i + 4) σ₀)) a) ∧
    (∀ a, a ∈ replayArcs (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b)) ↔
      arcsOf (tiling (lapIter (i + 5) σ₀)) (OnGamma (lapIter (i + 5) σ₀)) a) ∧
    (∀ a, a ∈ completedArcs (in2 H).run9.receipts ↔
      arcsOf (tiling (lapIter (i + 5) σ₀)) (OnCompanion (lapIter (i + 5) σ₀)) a) ∧
    (∀ u, NDomain σ₀ (i + 4) u →
      tableLookup (in2 H).run10.tbl u = some ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).visited u)) ∧
    (∀ z p, assembledParity11 H.state
        (piDomainList H.state H.presentation
          (replayGamma3 H.state H.presentation (foldSites H.state H.rotor (siteListOf H.state H.presentation) (in2 H).b))
          (in2 H).run9.receipts)
        (compressedFold H.state H.rotor H.vis (in2 H).items11 (in2 H).w11).1 z = some p →
      p = parity (lapIter (i + 4) σ₀ z)) := by
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  have hall2 := hall' H hH
  refine ⟨fun a => arcs_iff hreal hb hpres a, fun a => completedArcs_iff hreal hb hpres H.rotor hrot (in2 H).b hall2 a,
    fun a => replayArcs_iff hreal hb hpres H.rotor hrot (in2 H).b hall2 a,
    fun a => node9_completedArcs_iff hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7 (in2 H).w
      (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH) a,
    (stage2_node10_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 in2 hall' hw' hbudget' hall9' H hH).2,
    fun z p h => node11RunOf_parity_correct hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b hall2 (in2 H).b7
      (in2 H).w (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH) (in2 H).b11 (in2 H).w11 (hw11' H hH) z p h⟩

/-- **The second stage's parity traces return T_{i+2} crossing labels**: with its OWN vectors correct at the absolute
index i+2 (separate premises from the first stage's, which stay at index i), every returned value of either
completed parity fold of the second stage is the crossing parity at i+2 of its context's T_{i+2} curve, and every
resolved decision is `kind.bitOf` of it; each fold is threaded from the empty cache. -/
theorem stage2_parity_traces (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (H : Handoff) (hH : in1.handoffOutput.result = some H) :
    (∀ rc ∈ (compressedFold H.state H.rotor H.vis (in2 H).items7 (in2 H).w).1, ∀ v, rc.result.value = some v →
      historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) ∧
    (∀ rc ∈ (compressedFold H.state H.rotor H.vis (in2 H).items11 (in2 H).w11).1, ∀ v, rc.result.value = some v →
      historyParity σ₀ hb (i + 2) rc.ctx.start = v ∧ decisionParity σ₀ (i + 2) rc.ctx = rc.ctx.kind.bitOf v) := by
  obtain ⟨⟨P, hok, rfl, _, _⟩, hreal, _, _, _, _⟩ :=
    handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  have hv7 := (stage2_node7_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 in2 hall' _ hH).2.1
  have hv11 := (stage2_node11_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 in2 hall' hw' hbudget'
    hall9' _ hH).2.1
  obtain ⟨h1, _, _⟩ := adaptedCompressed_sound hR hb hi hρ o ho ov hov _ hreal _ hv7 _ (hw' _ hH)
  obtain ⟨h1', _, _⟩ := adaptedCompressed_sound hR hb hi hρ o ho ov hov _ hreal _ hv11 _ (hw11' _ hH)
  exact ⟨fun rc hrc v hv => (h1 rc hrc).2.2.2.2 v hv, fun rc hrc v hv => (h1' rc hrc).2.2.2.2 v hv⟩

end Timestamps

/-! ## The composition: soundness, completion, field-by-field correspondence -/

section Composition
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Soundness of a successful composition** (no node-(11) budget at either stage): whenever the composition ends
with an assembled second target R″, the handed state R′ realises T_{i+2} and R″ realises T_{i+4} — at the ORIGINAL
σ₀ and the absolute indices. -/
theorem twoStage_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (f : HandoffOutput R D) (H : Handoff) (src2 : Node11Result) (P2 : TargetPayload)
    (hok2 : targetAvailable H.state H.presentation P2 = true)
    (h : twoStage R D o ov in1 in2 = .continued f H (.assembled src2 P2 hok2)) :
    RealisesArcs H.state σ₀ (i + 2) ∧ RealisesArcs (targetState H.state H.presentation P2 hok2) σ₀ (i + 4) := by
  obtain ⟨hH, _, hs⟩ := twoStage_continued_inv o ov in1 in2 f H _ h
  obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 H hH
  obtain ⟨_, hpay, _⟩ := assemble_assembled_inv H.state H.presentation (in2 H).run src2 P2 hok2 hs.symm
  exact ⟨hreal, targetState_realises hreal hb hodd hρ hpres H.rotor hrot H.vis hvis (in2 H).b (hall' H hH) (in2 H).b7
    (in2 H).w (hw' H hH) (hbudget' H hH) (in2 H).b9 (hall9' H hH) (in2 H).b11 (in2 H).w11 (hw11' H hH) P2 hpay hok2⟩

/-- **The composed theorem**: under the first stage's hypotheses at index i and the second stage's closure, period
and vector premises at the actual hand-off (index i+2), with adequate node-(11) budgets at both stages, the
composition continues at the authentic hand-off and ends with the assembled second target R″, and
`RealisesArcs R″ σ₀ (i + 4)`. R′'s realisation, presentation, adapter correctness and the oddness of i+2 are
DERIVED; R″ is assembled by the reviewed construction on the second stage's own output. -/
theorem twoStage_realises (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (hbudget11 : ∀ x ∈ in1.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (hbudget11' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items11,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true) (P2 : TargetPayload)
      (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      twoStage R D o ov in1 in2 =
          .continued (.handed (.assembled in1.run P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
            (.assembled (in2 (handoff R D P hok o ov)).run P2 hok2) ∧
        (twoStage R D o ov in1 in2).state =
          some (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) ∧
        RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
        RealisesArcs (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) σ₀ (i + 4) := by
  obtain ⟨P, hok, _, _, hres, htwo, hreal, hpres, hrot, hvis, hodd⟩ :=
    twoStage_handoff_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 hbudget11 in2
  obtain ⟨P2, hok2, _, hasm, hreal2⟩ := assemble_actual hreal hb hodd hρ hpres (handoff R D P hok o ov).rotor hrot
    (handoff R D P hok o ov).vis hvis (in2 (handoff R D P hok o ov)).b (hall' _ hres) (in2 (handoff R D P hok o ov)).b7
    (in2 (handoff R D P hok o ov)).w (hw' _ hres) (hbudget' _ hres) (in2 (handoff R D P hok o ov)).b9 (hall9' _ hres)
    (in2 (handoff R D P hok o ov)).b11 (in2 (handoff R D P hok o ov)).w11 (hw11' _ hres) (hbudget11' _ hres)
  have hasm' : (in2 (handoff R D P hok o ov)).assembled = .assembled (in2 (handoff R D P hok o ov)).run P2 hok2 := hasm
  have htwo' : twoStage R D o ov in1 in2 =
      .continued (.handed (.assembled in1.run P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
        (.assembled (in2 (handoff R D P hok o ov)).run P2 hok2) := by
    rw [htwo, hasm']
  refine ⟨P, hok, P2, hok2, htwo', ?_, hreal, hreal2⟩
  rw [htwo']
  rfl

/-- **Field by field**: under the hypotheses of `twoStage_realises`, the assembled second target R″ against the actual
walker states — its current fields (Γ_{i+4} arcs, the lap-(i+4) companions, counts, exchange set) and its partial
fields (N, π) at T_{i+4}, its second-lap curve and fossil fields at T_{i+5}; derived through the reviewed
assembly result `targetState_realises_walker` at index i+2. -/
theorem twoStage_fields (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hall : AllClosed (foldSites R o (siteListOf R D) in1.b)) (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hall9 : AllClosed in1.run9.receipts) (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (hbudget11 : ∀ x ∈ in1.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (in2 : HandedInputs)
    (hall' : ∀ h, in1.handoffOutput.result = some h → AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b))
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (hbudget11' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items11,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true) (P2 : TargetPayload)
      (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      (twoStage R D o ov in1 in2).state =
          some (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).arcs0 =
        arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols)
          (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols) ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).arcsAtt =
        arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols)
          (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols) ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).arcs1 =
        arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols)
          (OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols) ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).arcsFos =
        arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols)
          (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols) ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).c0 =
        visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).F0 =
        Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).c1 =
        visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols ∧
      (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).F1 =
        Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 5))).symbols ∧
      (∀ (x : Cell) (hx : (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).erase.NDom x),
        (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).N ⟨x, hx⟩ =
          (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).visited x) ∧
      (∀ (x : Cell) (hx : (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).erase.PiDom x),
        (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2).π ⟨x, hx⟩ =
          parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 4))).symbols x)) := by
  obtain ⟨P, hok, _, _, hres, htwo, hreal, hpres, hrot, hvis, hodd⟩ :=
    twoStage_handoff_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 hbudget11 in2
  obtain ⟨P2, hok2, hpay, hasm, _⟩ := assemble_actual hreal hb hodd hρ hpres (handoff R D P hok o ov).rotor hrot
    (handoff R D P hok o ov).vis hvis (in2 (handoff R D P hok o ov)).b (hall' _ hres) (in2 (handoff R D P hok o ov)).b7
    (in2 (handoff R D P hok o ov)).w (hw' _ hres) (hbudget' _ hres) (in2 (handoff R D P hok o ov)).b9 (hall9' _ hres)
    (in2 (handoff R D P hok o ov)).b11 (in2 (handoff R D P hok o ov)).w11 (hw11' _ hres) (hbudget11' _ hres)
  have hasm' : (in2 (handoff R D P hok o ov)).assembled = .assembled (in2 (handoff R D P hok o ov)).run P2 hok2 := hasm
  have hfields := targetState_realises_walker hreal hb hodd hρ hpres (handoff R D P hok o ov).rotor hrot
    (handoff R D P hok o ov).vis hvis (in2 (handoff R D P hok o ov)).b (hall' _ hres) (in2 (handoff R D P hok o ov)).b7
    (in2 (handoff R D P hok o ov)).w (hw' _ hres) (hbudget' _ hres) (in2 (handoff R D P hok o ov)).b9 (hall9' _ hres)
    (in2 (handoff R D P hok o ov)).b11 (in2 (handoff R D P hok o ov)).w11 (hw11' _ hres) P2 hpay hok2
  refine ⟨P, hok, P2, hok2, ?_, hfields⟩
  rw [htwo, hasm']
  rfl

/-- **Closure discharged through the reviewed adequate-fuel theorems** at BOTH stages: per-site period premises for
nodes (5) and (9) replace the `AllClosed` premises; the remaining premises are period budgets and vector
correctness only. -/
theorem twoStage_realises_of_budgets (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (in1 : StageInputs R D o ov)
    (hbud5 : ∀ (k : Nat) (hk : k < (siteListOf R D).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) ⟨((siteListOf R D)[k]'hk).1, ((siteListOf R D)[k]'hk).2⟩,
        L.length ≤ in1.b ⟨k, hk⟩)
    (hw : CompCorrect σ₀ hb i in1.schedule7 in1.w)
    (hbudget : ∀ x ∈ in1.items7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (hbud9 : ∀ (k : Nat) (hk : k < in1.sites9.length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 3) σ₀)) ⟨(in1.sites9[k]'hk).1, (in1.sites9[k]'hk).2⟩, L.length ≤ in1.b9 ⟨k, hk⟩)
    (hw11 : CompCorrect σ₀ hb i in1.schedule11 in1.w11)
    (hbudget11 : ∀ x ∈ in1.items11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (in2 : HandedInputs)
    (hbud5' : ∀ h, in1.handoffOutput.result = some h → ∀ (k : Nat) (hk : k < (siteListOf h.state h.presentation).length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 4) σ₀))
        ⟨((siteListOf h.state h.presentation)[k]'hk).1, ((siteListOf h.state h.presentation)[k]'hk).2⟩, L.length ≤ (in2 h).b ⟨k, hk⟩)
    (hw' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule7 (in2 h).w)
    (hbudget' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items7,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2)
    (hbud9' : ∀ h, in1.handoffOutput.result = some h → ∀ (k : Nat) (hk : k < (in2 h).sites9.length),
      ∃ L : CurvePeriod (tiling (lapIter (i + 5) σ₀)) ⟨((in2 h).sites9[k]'hk).1, ((in2 h).sites9[k]'hk).2⟩,
        L.length ≤ (in2 h).b9 ⟨k, hk⟩)
    (hw11' : ∀ h, in1.handoffOutput.result = some h → CompCorrect σ₀ hb (i + 2) (in2 h).schedule11 (in2 h).w11)
    (hbudget11' : ∀ h, in1.handoffOutput.result = some h → ∀ x ∈ (in2 h).items11,
      ∃ L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise h.state h.rotor x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true) (P2 : TargetPayload)
      (hok2 : targetAvailable (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 = true),
      twoStage R D o ov in1 in2 =
          .continued (.handed (.assembled in1.run P hok) P hok (handoff R D P hok o ov)) (handoff R D P hok o ov)
            (.assembled (in2 (handoff R D P hok o ov)).run P2 hok2) ∧
        (twoStage R D o ov in1 in2).state =
          some (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) ∧
        RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
        RealisesArcs (targetState (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation P2 hok2) σ₀ (i + 4) := by
  have hall : AllClosed (foldSites R o (siteListOf R D) in1.b) := foldSites_complete_of_budgets hR hb hD o ho in1.b hbud5
  have hall9 : AllClosed in1.run9.receipts :=
    node9_closed_of_budgets hR hb hi hρ hD o ho ov hov in1.b hall in1.b7 in1.w hw hbudget in1.b9 hbud9
  have hall' : ∀ h, in1.handoffOutput.result = some h →
      AllClosed (foldSites h.state h.rotor (siteListOf h.state h.presentation) (in2 h).b) := by
    intro h hH
    obtain ⟨_, hreal, hpres, hrot, _, _⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 h hH
    exact foldSites_complete_of_budgets hreal hb hpres h.rotor hrot (in2 h).b (hbud5' h hH)
  have hall9' : ∀ h, in1.handoffOutput.result = some h → AllClosed (in2 h).run9.receipts := by
    intro h hH
    obtain ⟨_, hreal, hpres, hrot, hvis, hodd⟩ := handed_actual hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 h hH
    exact node9_closed_of_budgets hreal hb hodd hρ hpres h.rotor hrot h.vis hvis (in2 h).b (hall' h hH) (in2 h).b7 (in2 h).w
      (hw' h hH) (hbudget' h hH) (in2 h).b9 (hbud9' h hH)
  exact twoStage_realises hR hb hi hρ hD o ho ov hov in1 hall hw hbudget hall9 hw11 hbudget11 in2 hall' hw' hbudget' hall9'
    hw11' hbudget11'

end Composition

end TurmiteLean.Parity
