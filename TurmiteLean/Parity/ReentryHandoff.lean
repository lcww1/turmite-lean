import TurmiteLean.Parity.TargetState
import TurmiteLean.Parity.ReentryAdapters

/-!
# Conditional re-entry after target-state assembly: the next presentation, the hand-off, and the pure
prefix reconstruction at index i+2

The assembled target record R′ = `targetState R D P hok` realises the return T_{i+2}
(`targetState_realises`). The next stage of the pipeline — the pure prefix reconstruction of Γ_{i+4} from R′
(nodes (1)–(4) at index i+2) — needs a finite presentation of R′'s old domain cells(Γ_{i+3}) ∪ cells(Φ_{i+2}),
and the stages after it need T_{i+2} oracles outside R′'s domains. This module supplies the hand-off:

* **The next presentation** `nextPresentation P := carrier (replayArcs P.replay ++ completedArcs P.receipts9)` —
  the cells of the captured Γ_{i+3} replay arcs and completed fossil arcs, duplicate-free
  (`nextPresentation_nodup`), with exact membership (`mem_nextPresentation`), and
  `PresentsOld (targetState R D P hok) (nextPresentation P)` proved directly from the field definitions
  (`presentsOld_targetState`): an operational membership theorem — no history, no curve enumeration, no
  presentation chosen from an existence proof. The traversal budget is the existing presentation-derived
  `budget D′ = 2 * D′.length` (`handoff_budget`); no companion or parity-trace budget is generated.
* **The hand-off** `handoff R D P hok o ov : Handoff` — the state R′, the presentation D′, and the adapters of
  `ReentryAdapters.lean` for R′, which retain the ORIGINAL record `R` and the ORIGINAL restricted oracles `o`,
  `ov` (nothing claims that R′ alone determines them). The construction applies no oracle: the state and the
  presentation are independent of the oracles (`handoff_state_ext`, `handoff_presentation_ext`), its formal
  transcript is empty (`handoffQ_snd`), and questions arise only when an adapter is evaluated
  (`evalRequests`). `handoffOf` consumes the actual output of `assemble`: the assembled branch is handed on,
  every other branch propagates with its source retained and no state, presentation or value invented
  (`handoffOf_src`, `handoffOf_result_some_iff`, `handoffOf_result_none`); the chronological accounting is
  `node11Chronological` unchanged (`handoffChronological_eq`).
* **The authentic hand-off theorem** (`handoff_actual`): for the public composition at an actual return,
  under the retained hypotheses and adequate node-(11) budgets, `handoffOf` returns the handed branch with
  `RealisesArcs R′ σ₀ (i + 2)` (through `assemble_actual`, never assumed), `PresentsOld R′ D′`, correctness of
  the adapted rotor and visitedness oracles at T_{i+2}, and oddness of i+2 from oddness of i. The start σ₀ and
  the absolute return index are the ORIGINAL ones — nothing restarts the history.
* **Re-entry of the pure prefix reconstruction** (`reentry_prefix`, generic; `handoff_reentry` on the authentic
  hand-off): from `RealisesArcs R′ σ₀ (i + 2)` and `PresentsOld R′ D′` the reviewed `reconstructGamma R′ D′`
  closes and yields exactly the Γ_{i+4} arcs, pass counts and exchange set — a generic theorem at the next
  index, not a trajectory execution. The adapters also plug into the reviewed lookups at R′
  (`handoff_next_lookups`: the T_{i+4} lookup tiling and the T_{i+2} visitedness lookup).

Not done here, by instruction: the tracing, folding, schedule and vector modules are not instantiated at R′
(the adapters have the types those modules take; their integration is the remaining gap), no second full
pipeline, no multistep iteration, no joint cache/vector integration, no automatic budgets, no extraction,
no residual elimination, no Addendum 4. Future parity stages still need their own supplied budgets and
residual-label correctness at their own return index.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The next presentation -/

/-- The next presentation: the cells of the captured Γ_{i+3} replay arcs and completed fossil arcs. -/
def nextPresentation (P : TargetPayload) : List Cell := carrier (replayArcs P.replay ++ completedArcs P.receipts9)

theorem mem_nextPresentation (P : TargetPayload) (x : Cell) :
    x ∈ nextPresentation P ↔ (x ∈ carrier (replayArcs P.replay) ∨ x ∈ carrier (completedArcs P.receipts9)) := by
  unfold nextPresentation
  rw [mem_carrier_append]

theorem nextPresentation_nodup (P : TargetPayload) : (nextPresentation P).Nodup := carrier_nodup _

/-- **The next presentation presents the assembled record's old domain**, directly from the field definitions:
membership in the list is `HasArc R′.arcs1 x ∨ HasArc R′.arcsFos x`. -/
theorem presentsOld_targetState (R : StoredArcState) (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true) :
    PresentsOld (targetState R D P hok) (nextPresentation P) := by
  intro x
  rw [mem_nextPresentation]
  show _ ↔ (HasArc (arcsIn (replayArcs P.replay)) x ∨ HasArc (arcsIn (completedArcs P.receipts9)) x)
  rw [hasArc_arcsIn, hasArc_arcsIn]

/-! ## The hand-off -/

/-- A hand-off: the new record, its presentation, and its T_{i+2} oracles. -/
structure Handoff where
  state : StoredArcState
  presentation : List Cell
  rotor : {c : Cell // ¬ state.Material c} → Rotor
  vis : {u : Cell // ¬ state.erase.NDom u} → Bool

section Construction
variable (R : StoredArcState) (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true)
  (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The hand-off of an assembled record: the state, the next presentation, and the adapters over the ORIGINAL
record and oracles. -/
noncomputable def handoff : Handoff :=
  ⟨targetState R D P hok, nextPresentation P, rotorAdapter R o (targetState R D P hok), visAdapter R ov (targetState R D P hok)⟩

theorem handoff_state : (handoff R D P hok o ov).state = targetState R D P hok := rfl
theorem handoff_presentation : (handoff R D P hok o ov).presentation = nextPresentation P := rfl
theorem handoff_rotor : (handoff R D P hok o ov).rotor = rotorAdapter R o (targetState R D P hok) := rfl
theorem handoff_vis : (handoff R D P hok o ov).vis = visAdapter R ov (targetState R D P hok) := rfl

theorem handoff_presents : PresentsOld (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation :=
  presentsOld_targetState R D P hok

/-- The reviewed presentation-derived budget, reused: two directed states per presented cell. -/
theorem handoff_budget : budget (handoff R D P hok o ov).presentation = 2 * (nextPresentation P).length := rfl

/-- **The construction applies no oracle**: the state and the presentation are the same for every oracle pair. -/
theorem handoff_state_ext (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    (handoff R D P hok o ov).state = (handoff R D P hok o' ov').state := rfl

theorem handoff_presentation_ext (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    (handoff R D P hok o ov).presentation = (handoff R D P hok o' ov').presentation := rfl

/-- The instrumented hand-off: the construction's own transcript is empty — questions arise only when an
adapter is evaluated (`evalRequests`), never in the construction. -/
noncomputable def handoffQ : Handoff × List Query := (handoff R D P hok o ov, [])

theorem handoffQ_fst : (handoffQ R D P hok o ov).1 = handoff R D P hok o ov := rfl
theorem handoffQ_snd : (handoffQ R D P hok o ov).2 = [] := rfl

/-- Evaluating requests against the hand-off's adapters is the finite evaluator of `ReentryAdapters.lean` over
the ORIGINAL record and oracles: its transcript is the only transcript of the hand-off. -/
theorem handoff_evalRequests (rs : List (OracleRequest (handoff R D P hok o ov).state)) :
    (evalRequests R o ov (handoff R D P hok o ov).state rs).1 = rs.map (evalRequest R o ov (handoff R D P hok o ov).state) ∧
      (evalRequests R o ov (handoff R D P hok o ov).state rs).2.length ≤ rs.length ∧
      ∀ q ∈ (evalRequests R o ov (handoff R D P hok o ov).state rs).2, q.Lawful R :=
  ⟨evalRequests_fst R o ov _ rs, evalRequests_length R o ov _ rs, evalRequests_lawful R o ov _ rs⟩

end Construction

/-! ## The hand-off on the output of `assemble` -/

inductive HandoffOutput (R : StoredArcState) (D : List Cell) where
  /-- The assembly did not produce a record: the output is retained, nothing is invented. -/
  | notAssembled (src : TargetOutput R D)
  /-- The assembled record is handed on with its presentation and adapters. -/
  | handed (src : TargetOutput R D) (P : TargetPayload) (hok : targetAvailable R D P = true) (h : Handoff)

variable {R : StoredArcState} {D : List Cell} in
def HandoffOutput.src : HandoffOutput R D → TargetOutput R D
  | .notAssembled s => s
  | .handed s _ _ _ => s

variable {R : StoredArcState} {D : List Cell} in
def HandoffOutput.result : HandoffOutput R D → Option Handoff
  | .handed _ _ _ h => some h
  | .notAssembled _ => none

section Gate
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The hand-off on the output of `assemble`: the assembled branch is handed on, every other branch propagates. -/
noncomputable def handoffOf : TargetOutput R D → HandoffOutput R D
  | .assembled src P hok => .handed (.assembled src P hok) P hok (handoff R D P hok o ov)
  | .noPayload src => .notAssembled (.noPayload src)
  | .malformed src P => .notAssembled (.malformed src P)
  | .incomplete src P mN mPi => .notAssembled (.incomplete src P mN mPi)

theorem handoffOf_assembled (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true) :
    handoffOf R D o ov (.assembled src P hok) = .handed (.assembled src P hok) P hok (handoff R D P hok o ov) := rfl
theorem handoffOf_noPayload (src : Node11Result) : handoffOf R D o ov (.noPayload src) = .notAssembled (.noPayload src) := rfl
theorem handoffOf_malformed (src : Node11Result) (P : TargetPayload) :
    handoffOf R D o ov (.malformed src P) = .notAssembled (.malformed src P) := rfl
theorem handoffOf_incomplete (src : Node11Result) (P : TargetPayload) (mN mPi : List Cell) :
    handoffOf R D o ov (.incomplete src P mN mPi) = .notAssembled (.incomplete src P mN mPi) := rfl

/-- **The source is retained on every branch.** -/
theorem handoffOf_src (out : TargetOutput R D) : (handoffOf R D o ov out).src = out := by
  cases out <;> rfl

/-- Through the assembly, the node-(11) result is retained too. -/
theorem handoffOf_src_src (res : Node11Result) : (handoffOf R D o ov (assemble R D res)).src.src = res := by
  rw [handoffOf_src]
  exact assemble_src R D res

/-- **A hand-off exists only on the assembled branch, and it is the hand-off of that payload.** -/
theorem handoffOf_result_some_iff (out : TargetOutput R D) (h : Handoff) :
    (handoffOf R D o ov out).result = some h ↔
      ∃ (src : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true),
        out = .assembled src P hok ∧ h = handoff R D P hok o ov := by
  cases out with
  | assembled src P hok =>
    constructor
    · intro he
      exact ⟨src, P, hok, rfl, (Option.some.inj he).symm⟩
    · rintro ⟨src', P', hok', he, rfl⟩
      cases he
      rfl
  | noPayload src =>
    constructor
    · intro he
      cases he
    · rintro ⟨_, _, _, he, _⟩
      cases he
  | malformed src P =>
    constructor
    · intro he
      cases he
    · rintro ⟨_, _, _, he, _⟩
      cases he
  | incomplete src P mN mPi =>
    constructor
    · intro he
      cases he
    · rintro ⟨_, _, _, he, _⟩
      cases he

/-- **No state, presentation or value is invented** on a non-assembled branch. -/
theorem handoffOf_result_none (out : TargetOutput R D) (h : out.isAssembled = false) : (handoffOf R D o ov out).result = none := by
  cases out with
  | assembled src P hok => cases h
  | noPayload src => rfl
  | malformed src P => rfl
  | incomplete src P mN mPi => rfl

end Gate

/-- **Accounting**: the hand-off adds no event — the chronological transcript of the handed pipeline is the
node-(11) one, unchanged. -/
noncomputable def handoffChronological (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity) : List Event :=
  targetChronological R D o b ov b7 w b9 b11 w11

theorem handoffChronological_eq (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity) :
    handoffChronological R D o b ov b7 w b9 b11 w11 = node11Chronological R D o b ov b7 w b9 b11 w11 := rfl

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Local**: the handed rotor oracle is correct at T_{i+2} — realisation of the ORIGINAL record, block
alignment, correctness of the ORIGINAL T_i rotor oracle; nothing about the assembly. -/
theorem handoff_rotor_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    RotorOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor :=
  rotorAdapter_correct hR hb o ho _

/-- **Local**: the handed visitedness oracle is correct at T_{i+2}. -/
theorem handoff_vis_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true) (o : {c : Cell // ¬ R.Material c} → Rotor) :
    VisOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state.erase (handoff R D P hok o ov).vis :=
  visAdapter_correct hR hb ov hov _

/-- The handed state realises T_{i+2} — `targetState_realises`, for a payload of the public composition. -/
theorem handoff_realises {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (P : TargetPayload) (hP : (node11RunOf R D o b ov b7 w b9 b11 w11).payload = some P)
    (hok : targetAvailable R D P = true) :
    RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) :=
  targetState_realises hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 P hP hok

/-- **The authentic hand-off theorem.** For the public composition at an actual return, under the retained
hypotheses and adequate node-(11) budgets: the assembly is handed on, the handed state realises T_{i+2}
(through `assemble_actual`), the next presentation presents it, the adapted oracles are correct at T_{i+2},
and i+2 is odd. The start σ₀ and the absolute index i+2 are the original ones. -/
theorem handoff_actual {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2) ∧
        PresentsOld (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation ∧
        RotorOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor ∧
        VisOracleCorrect σ₀ hb (i + 2) (handoff R D P hok o ov).state.erase (handoff R D P hok o ov).vis ∧
        (i + 2) % 2 = 1 := by
  obtain ⟨P, hok, _, hasm, hreal⟩ :=
    assemble_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  refine ⟨P, hok, ?_, hreal, presentsOld_targetState R D P hok, handoff_rotor_correct hR hb o ho D P hok ov,
    handoff_vis_correct hR hb ov hov D P hok o, by omega⟩
  rw [hasm]
  rfl

/-- **Re-entry of the pure prefix reconstruction at index i+2** (generic): from a record realising T_{i+2} and
a presentation of its old domain, the reviewed `reconstructGamma` closes within the presentation budget and
yields exactly the Γ_{i+4} arcs, pass counts and exchange set — the reviewed nodes (1)–(4) at the next index,
with the original start and the absolute index. -/
theorem reentry_prefix {R' : StoredArcState} {D' : List Cell} (hR' : RealisesArcs R' σ₀ (i + 2)) (hb : BlockAligned σ₀)
    (hD' : PresentsOld R' D') :
    (reconstructGamma R' D').outcome = .closed ∧ (reconstructGamma R' D').path.Nodup ∧
      (∀ a, a ∈ reconstructedArcs R' (reconstructGamma R' D').path ↔
        arcsOf (tiling (lapIter (i + 4) σ₀)) (OnGamma (lapIter (i + 4) σ₀)) a) ∧
      (∀ x, passCountOf (reconstructGamma R' D').path x = visitCount (lapIter (i + 4) σ₀) x) ∧
      (∀ x, ExchangedOf R' (reconstructGamma R' D').path x ↔ Exchanged (lapIter (i + 4) σ₀) x) :=
  ⟨reconstruct_closed hR' hb hD', reconstruct_nodup hR' hb hD', fun a => arcs_iff hR' hb hD' a,
    fun x => passCount_eq hR' hb hD' x, fun x => exchanged_iff' hR' hb hD' x⟩

/-- The handed adapters plug into the reviewed lookups at the new record: the T_{i+4} lookup tiling (the
reconciled T_{i+2} rotors of R′ with the adapted oracle) and the T_{i+2} visitedness lookup. Takes the handed
state's realisation as a hypothesis (supplied by `handoff_actual`). -/
theorem handoff_next_lookups (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (D : List Cell) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hreal : RealisesArcs (handoff R D P hok o ov).state σ₀ (i + 2)) :
    lookupTiling2 (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor = tiling (lapIter (i + 4) σ₀) ∧
      ∀ u, visitedLookup (handoff R D P hok o ov).state.erase (handoff R D P hok o ov).vis u =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u :=
  ⟨lookupTiling2_eq hreal hb _ (handoff_rotor_correct hR hb o ho D P hok ov),
    fun u => visitedLookup_correct_arcs σ₀ hb (i + 2) _ hreal _ (handoff_vis_correct hR hb ov hov D P hok o) u⟩

/-- **Re-entry on the authentic hand-off**: the prefix reconstruction from the handed state and presentation
closes and yields Γ_{i+4}; the handed adapters give the T_{i+4} lookup tiling. -/
theorem handoff_reentry {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        (reconstructGamma (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation).outcome = .closed ∧
        (∀ a, a ∈ reconstructedArcs (handoff R D P hok o ov).state
            (reconstructGamma (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation).path ↔
          arcsOf (tiling (lapIter (i + 4) σ₀)) (OnGamma (lapIter (i + 4) σ₀)) a) ∧
        (∀ x, passCountOf (reconstructGamma (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation).path x =
          visitCount (lapIter (i + 4) σ₀) x) ∧
        (∀ x, ExchangedOf (handoff R D P hok o ov).state
            (reconstructGamma (handoff R D P hok o ov).state (handoff R D P hok o ov).presentation).path x ↔
          Exchanged (lapIter (i + 4) σ₀) x) ∧
        lookupTiling2 (handoff R D P hok o ov).state (handoff R D P hok o ov).rotor = tiling (lapIter (i + 4) σ₀) := by
  obtain ⟨P, hok, hout, hreal, hpres, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  obtain ⟨hclosed, _, harcs, hcount, hexch⟩ := reentry_prefix hreal hb hpres
  exact ⟨P, hok, hout, hclosed, harcs, hcount, hexch, (handoff_next_lookups hR hb o ho ov hov D P hok hreal).1⟩

end Actual

end TurmiteLean.Parity
