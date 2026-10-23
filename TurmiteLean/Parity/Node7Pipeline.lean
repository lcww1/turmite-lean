import TurmiteLean.Parity.Node7Schedule

/-!
# Node (7): the pipeline — branch gates, execution-faithful accounting and ordered determinism

The node-(7) preparation consumes the node-(6) wrapper `node6Q` (its output and its executed transcript):

* `node7Prepare R D o b : Node7Prep` distinguishes a **prefix failure** (`prefixIncomplete`), **incomplete
  companions** (`companionIncomplete rs`), a **replayed output whose replay did not close** — exhausted or
  missing geometry (`replayIncomplete l rs r`) — and a **closed replay ready for node (7)**
  (`ready l rs r ctxs`, with the generated contexts). The replayed constructor alone establishes nothing: the
  replay outcome is checked (`ReplayOutcome.isClosed`) before any decision task is generated.
* `node7Run R D o b ov b7 w : Node7Result` runs the compressed parity interface only on a ready preparation
  (`processed prep fold parity`) and otherwise returns `failed prep` — no parity schedule is constructed and no
  parity tracing is invoked (`node7Run_failed`, `node7ContextsOf_not_ready`: the context list is empty, so the
  item list, the schedule and the preparation footprint are all empty, `scheduleD_nil`, `prepFootprint_nil`).
  Budgets are supplied by position in the generated context list (`b7 : Fin (node7ContextsOf R D o b).length →
  Nat`); the parity is the assembled parity of the replay with the fold's receipts.

**Execution-faithful accounting.** `node7Executed` is derived from the branches actually taken: the node-(6)
executed transcript (the node-(5) questions, retained on every branch — a later failure loses nothing already
captured) followed, on the processed branch only, by the completed fold's events. The context factory and the
known-parity branches add no event. Every query stays within the ORIGINAL oracle domains — rotor questions
outside `R.Material`, visitedness questions outside `R.erase.NDom` (`node7Executed_lawful`); the event bound is
the node-(6) bound plus the fold's (`node7Executed_length`). The schedule's construction — the empty-cache dummy
fold — has its own query footprint `node7PrepFootprint`, exposed separately; its parity inputs are bookkeeping
values (`foldDX_input_value`), never residual answers.

**Determinism, derived in order**: agreement on the node-(6) part of the executed transcript gives the same
node-(6) output (`node7_node6_det`), hence the same preparation and the same generated contexts
(`node7_prepare_det`, `node7_contexts_det`); budgets are then transported (`transportBudgets`) and the item
lists agree (`node7_items_det`); agreement on the preparation footprint's queries gives the same schedule
(`node7_schedule_det`) and the vector is transported (`transportVec`); agreement on the completed fold's events
gives the same fold (`node7_fold_det`) and finally the same run and the same executed transcript (`node7Run_det_of`,
`node7_det`). Nothing identifies dependent indices before the data equalities are proved.

**At an actual return** with the node-(5) execution complete, the preparation is ready with the pipeline's
own data (`node7Prepare_actual`, `node7ContextsOf_actual`), the run processes (`node7Run_actual`), the items
carry the generated contexts (`node7Items_carries`), and the assembled parity of the run is correct on every
`some` and complete under adequate budgets (`node7Run_parity_correct`, `node7Run_parity_complete`,
`node7Run_parity_walker`) — with the realisation, block alignment (the propagated H1 facts included),
presentation, correct rotor oracle and complete companion fold for the contexts and known branches, and the
odd return index, reflection invariance, correct visitedness oracle, representative-label correctness and
adequate budgets for the compressed interface.
-/

namespace TurmiteLean.Parity
open Classical

def ReplayOutcome.isClosed : ReplayOutcome → Bool
  | .closed => true
  | .exhausted _ => false
  | .missing _ => false

theorem ReplayOutcome.isClosed_iff (out : ReplayOutcome) : out.isClosed = true ↔ out = .closed := by
  cases out <;> simp [ReplayOutcome.isClosed]

/-- The node-(7) preparation. -/
inductive Node7Prep where
  | prefixIncomplete (outcome : PrefixOutcome)
  | companionIncomplete (receipts : List SiteReceipt)
  | replayIncomplete (bundle : List StoredArc) (receipts : List SiteReceipt) (result : ReplayResult)
  | ready (bundle : List StoredArc) (receipts : List SiteReceipt) (result : ReplayResult) (contexts : List DecisionContext)

/-- The contexts to trace: those of a ready preparation, none otherwise. -/
def Node7Prep.contexts : Node7Prep → List DecisionContext
  | .ready _ _ _ ctxs => ctxs
  | .prefixIncomplete _ => []
  | .companionIncomplete _ => []
  | .replayIncomplete _ _ _ => []

def Node7Prep.isReady : Node7Prep → Bool
  | .ready _ _ _ _ => true
  | .prefixIncomplete _ => false
  | .companionIncomplete _ => false
  | .replayIncomplete _ _ _ => false

/-- The preparation from the node-(6) wrapper: the replay outcome is checked before any context is generated. -/
noncomputable def node7Prepare (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : Node7Prep :=
  match (node6Q R D o b).1 with
  | .prefixIncomplete out => .prefixIncomplete out
  | .companionIncomplete rs => .companionIncomplete rs
  | .replayed l rs r =>
    if r.outcome.isClosed then .ready l rs r (node7Contexts R (reconstructGamma R D).path r)
    else .replayIncomplete l rs r

noncomputable def node7ContextsOf (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : List DecisionContext :=
  (node7Prepare R D o b).contexts

noncomputable def node7Items (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat) : List (DecisionContext × Nat) :=
  itemsOf (node7ContextsOf R D o b) b7

/-- The result of the run. -/
inductive Node7Result where
  | failed (prep : Node7Prep)
  | processed (prep : Node7Prep) (fold : List ReceiptDX × CurveCache × List Event) (parity : Cell → Option Parity)

/-- **The run**: on a ready preparation the compressed parity interface over the generated items and the
assembled parity; otherwise a failure with nothing folded. -/
noncomputable def node7Run (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) : Node7Result :=
  match node7Prepare R D o b with
  | .ready l rs r ctxs =>
    .processed (.ready l rs r ctxs) (compressedFold R o ov (node7Items R D o b b7) w)
      (assembledParity3 R (reconstructGamma R D).path r (compressedFold R o ov (node7Items R D o b b7) w).1)
  | .prefixIncomplete out => .failed (.prefixIncomplete out)
  | .companionIncomplete rs => .failed (.companionIncomplete rs)
  | .replayIncomplete l rs r => .failed (.replayIncomplete l rs r)

/-- The executed transcript of the run: the node-(6) executed transcript followed by the completed fold's
events on the processed branch. -/
noncomputable def node7Executed (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) : List Event :=
  (node6Q R D o b).2.map Event.query ++
    (match node7Run R D o b ov b7 w with
      | .failed _ => []
      | .processed _ fold _ => fold.2.2)

/-- The preparation footprint of the schedule's construction (the dummy fold), exposed separately. -/
noncomputable def node7PrepFootprint (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) : List Event :=
  prepFootprint R o ov (node7Items R D o b b7)

/-! ## Branch gates -/

section Gates
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat)

theorem node7Prepare_prefix (out : PrefixOutcome) (h : node6 R D o b = .prefixIncomplete out) :
    node7Prepare R D o b = .prefixIncomplete out := by
  unfold node7Prepare
  rw [node6Q_fst, h]

theorem node7Prepare_companion (rs : List SiteReceipt) (h : node6 R D o b = .companionIncomplete rs) :
    node7Prepare R D o b = .companionIncomplete rs := by
  unfold node7Prepare
  rw [node6Q_fst, h]

theorem node7Prepare_replay_open (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult)
    (h : node6 R D o b = .replayed l rs r) (hc : r.outcome ≠ .closed) :
    node7Prepare R D o b = .replayIncomplete l rs r := by
  have hb' : r.outcome.isClosed = false := by
    cases hc' : r.outcome.isClosed
    · rfl
    · exact absurd ((ReplayOutcome.isClosed_iff _).mp hc') hc
  unfold node7Prepare
  rw [node6Q_fst, h]
  simp only [hb', Bool.false_eq_true, ↓reduceIte]

/-- Only a CLOSED replay yields a ready preparation, with the factory's contexts. -/
theorem node7Prepare_replay_closed (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult)
    (h : node6 R D o b = .replayed l rs r) (hc : r.outcome = .closed) :
    node7Prepare R D o b = .ready l rs r (node7Contexts R (reconstructGamma R D).path r) := by
  have hb' : r.outcome.isClosed = true := (ReplayOutcome.isClosed_iff _).mpr hc
  unfold node7Prepare
  rw [node6Q_fst, h]
  simp only [hb', ↓reduceIte]

/-- A ready preparation comes only from a replayed node-(6) output whose replay closed. -/
theorem node7Prepare_ready_iff (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) (ctxs : List DecisionContext) :
    node7Prepare R D o b = .ready l rs r ctxs ↔
      (node6 R D o b = .replayed l rs r ∧ r.outcome = .closed ∧ ctxs = node7Contexts R (reconstructGamma R D).path r) := by
  constructor
  · intro h
    cases h6 : node6 R D o b with
    | prefixIncomplete out =>
      rw [node7Prepare_prefix R D o b out h6] at h
      cases h
    | companionIncomplete rs' =>
      rw [node7Prepare_companion R D o b rs' h6] at h
      cases h
    | replayed l' rs' r' =>
      by_cases hc : r'.outcome = .closed
      · rw [node7Prepare_replay_closed R D o b l' rs' r' h6 hc] at h
        cases h
        exact ⟨rfl, hc, rfl⟩
      · rw [node7Prepare_replay_open R D o b l' rs' r' h6 hc] at h
        cases h
  · rintro ⟨h6, hc, rfl⟩
    exact node7Prepare_replay_closed R D o b l rs r h6 hc

theorem node7ContextsOf_not_ready (h : (node7Prepare R D o b).isReady = false) : node7ContextsOf R D o b = [] := by
  unfold node7ContextsOf
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    rw [hp] at h
    cases h
  | prefixIncomplete out => rfl
  | companionIncomplete rs => rfl
  | replayIncomplete l rs r => rfl

theorem node7Run_failed (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) (h : (node7Prepare R D o b).isReady = false) :
    node7Run R D o b ov b7 w = .failed (node7Prepare R D o b) := by
  unfold node7Run
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    rw [hp] at h
    cases h
  | prefixIncomplete out => rfl
  | companionIncomplete rs => rfl
  | replayIncomplete l rs r => rfl

theorem node7Run_ready (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) (l : List StoredArc) (rs : List SiteReceipt)
    (r : ReplayResult) (ctxs : List DecisionContext) (h : node7Prepare R D o b = .ready l rs r ctxs) :
    node7Run R D o b ov b7 w = .processed (.ready l rs r ctxs) (compressedFold R o ov (node7Items R D o b b7) w)
      (assembledParity3 R (reconstructGamma R D).path r (compressedFold R o ov (node7Items R D o b b7) w).1) := by
  unfold node7Run
  rw [h]

/-- On a failure nothing is scheduled: the item list, the schedule and the preparation footprint are empty. -/
theorem scheduleD_nil (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) : scheduleD R o ov [] = [] := rfl

theorem prepFootprint_nil (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) : prepFootprint R o ov [] = [] := rfl

theorem node7Items_not_ready (b7 : Fin (node7ContextsOf R D o b).length → Nat) (h : (node7Prepare R D o b).isReady = false) :
    node7Items R D o b b7 = [] := by
  unfold node7Items
  have hc := node7ContextsOf_not_ready R D o b h
  revert b7
  rw [hc]
  intro b7
  rfl

end Gates

/-! ## Execution-faithful accounting -/

section Accounting
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)

/-- A failed run's executed transcript is the node-(6) executed transcript: the node-(5) questions already
captured are retained, nothing is added. -/
theorem node7Executed_failed (h : (node7Prepare R D o b).isReady = false) :
    node7Executed R D o b ov b7 w = (node6Q R D o b).2.map Event.query := by
  unfold node7Executed
  rw [node7Run_failed R D o b ov b7 w h]
  show _ ++ [] = _
  rw [List.append_nil]

/-- A processed run's executed transcript: the node-(6) executed transcript, then the completed fold's events. -/
theorem node7Executed_processed (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) (ctxs : List DecisionContext)
    (h : node7Prepare R D o b = .ready l rs r ctxs) :
    node7Executed R D o b ov b7 w =
      (node6Q R D o b).2.map Event.query ++ (compressedFold R o ov (node7Items R D o b b7) w).2.2 := by
  unfold node7Executed
  rw [node7Run_ready R D o b ov b7 w l rs r ctxs h]

/-- **Lawful access**: every executed event keeps the ORIGINAL oracle domains. -/
theorem node7Executed_lawful : ∀ ev ∈ node7Executed R D o b ov b7 w, ev.Lawful R := by
  intro ev hev
  unfold node7Executed at hev
  rcases List.mem_append.mp hev with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact node6Executed_lawful R D o b q hq
  · cases hr : node7Run R D o b ov b7 w with
    | failed _ =>
      rw [hr] at h
      cases h
    | processed prep fold par =>
      rw [hr] at h
      cases hp : node7Prepare R D o b with
      | ready l rs r ctxs =>
        rw [node7Run_ready R D o b ov b7 w l rs r ctxs hp] at hr
        cases hr
        exact foldDX_lawful R o ov _ (node7Items R D o b b7) CurveCache.empty ev h
      | prefixIncomplete out =>
        rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
        cases hr
      | companionIncomplete rs =>
        rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
        cases hr
      | replayIncomplete l rs r =>
        rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
        cases hr

/-- **The inherited event bound**: the node-(6) bound plus the completed fold's. -/
theorem node7Executed_length :
    (node7Executed R D o b ov b7 w).length ≤ budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) := by
  unfold node7Executed
  rw [List.length_append, List.length_map]
  have h1 : (node6Q R D o b).2.length ≤ budgetTotal (siteListOf R D) b := node6Executed_length R D o b
  cases hr : node7Run R D o b ov b7 w with
  | failed _ =>
    show (node6Q R D o b).2.length + ([] : List Event).length ≤ _
    simp only [List.length_nil]
    omega
  | processed prep fold par =>
    show (node6Q R D o b).2.length + fold.2.2.length ≤ _
    cases hp : node7Prepare R D o b with
    | ready l rs r ctxs =>
      rw [node7Run_ready R D o b ov b7 w l rs r ctxs hp] at hr
      cases hr
      have h2 := foldDX_events_length R o ov
        (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
        (node7Items R D o b b7) CurveCache.empty
      show (node6Q R D o b).2.length + (foldDX R o ov
        (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
        (node7Items R D o b b7) CurveCache.empty).2.2.length ≤ _
      omega
    | prefixIncomplete out =>
      rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
      cases hr
    | companionIncomplete rs =>
      rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
      cases hr
    | replayIncomplete l rs r =>
      rw [node7Run_failed R D o b ov b7 w (by rw [hp]; rfl)] at hr
      cases hr

/-- The preparation footprint's parity inputs are bookkeeping values, never residual answers. -/
theorem node7PrepFootprint_inputs (req : ParityRequest) (v : Parity) (h : Event.input req v ∈ node7PrepFootprint R D o b ov b7) :
    v = 0 :=
  (foldDX_input_value R o ov dummyAnswer (node7Items R D o b b7) CurveCache.empty req v h).trans rfl

end Accounting

/-! ## Determinism, derived in order -/

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- Agreement on the node-(6) part of the executed transcript gives the same node-(6) output. -/
theorem node7_node6_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') : node6 R D o' b = node6 R D o b :=
  (node6_det_executed R D o o' b (fun q hq => Query.agreesRotor_of_agreesWith R o' ov' q (h q hq))).1

theorem node7_prepare_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') : node7Prepare R D o' b = node7Prepare R D o b := by
  unfold node7Prepare
  rw [node6Q_fst, node6Q_fst, node7_node6_det R D o o' b ov' h]

theorem node7_contexts_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') :
    node7ContextsOf R D o' b = node7ContextsOf R D o b := by
  unfold node7ContextsOf
  rw [node7_prepare_det R D o o' b ov' h]

theorem node7_items_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat) :
    node7Items R D o' b (transportBudgets (node7_contexts_det R D o o' b ov' h) b7) = node7Items R D o b b7 :=
  itemsOf_transport (node7_contexts_det R D o o' b ov' h) b7

/-- Agreement on the node-(6) part and on the preparation footprint's queries gives the same schedule. -/
theorem node7_schedule_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov') :
    scheduleD R o' ov' (node7Items R D o' b (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)) =
      scheduleD R o ov (node7Items R D o b b7) := by
  rw [node7_items_det R D o o' b ov' h b7]
  exact scheduleD_det R o o' ov ov' _ hprep

/-- With the fold's events agreeing as well, the same completed fold (vector transported along the schedule
equality). -/
theorem node7_fold_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))) :
    compressedFold R o' ov' (node7Items R D o' b (transportBudgets (node7_contexts_det R D o o' b ov' h) b7))
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w) =
      compressedFold R o ov (node7Items R D o b b7) w := by
  unfold compressedFold
  rw [transport_expand_decode (node7_schedule_det R D o o' b ov ov' h b7 hprep) w, node7_items_det R D o o' b ov' h b7]
  exact foldDX_det R o o' ov ov' _ _ (node7Items R D o b b7) CurveCache.empty hfold

/-- **Run determinism** from the derived equalities of the preparation and of the fold. -/
theorem node7Run_det_of (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hctx : node7ContextsOf R D o' b = node7ContextsOf R D o b)
    (hsched : scheduleD R o' ov' (node7Items R D o' b (transportBudgets hctx b7)) = scheduleD R o ov (node7Items R D o b b7))
    (hprep : node7Prepare R D o' b = node7Prepare R D o b)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hfold : compressedFold R o' ov' (node7Items R D o' b (transportBudgets hctx b7)) (transportVec hsched w) =
      compressedFold R o ov (node7Items R D o b b7) w) :
    node7Run R D o' b ov' (transportBudgets hctx b7) (transportVec hsched w) = node7Run R D o b ov b7 w := by
  cases hp : node7Prepare R D o b with
  | ready l rs r ctxs =>
    rw [node7Run_ready R D o' b ov' _ _ l rs r ctxs (hprep.trans hp), node7Run_ready R D o b ov b7 w l rs r ctxs hp, hfold]
  | prefixIncomplete out =>
    rw [node7Run_failed R D o' b ov' _ _ (by rw [hprep, hp]; rfl), node7Run_failed R D o b ov b7 w (by rw [hp]; rfl), hprep]
  | companionIncomplete rs =>
    rw [node7Run_failed R D o' b ov' _ _ (by rw [hprep, hp]; rfl), node7Run_failed R D o b ov b7 w (by rw [hp]; rfl), hprep]
  | replayIncomplete l rs r =>
    rw [node7Run_failed R D o' b ov' _ _ (by rw [hprep, hp]; rfl), node7Run_failed R D o b ov b7 w (by rw [hp]; rfl), hprep]

/-- **Pipeline determinism**: agreement on the first run's executed node-(6) transcript, on its preparation
footprint's queries and on its completed fold's events gives the same run and the same executed transcript. -/
theorem node7_det (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))) :
    node7Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w) = node7Run R D o b ov b7 w ∧
    node7Executed R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w) = node7Executed R D o b ov b7 w := by
  have hrun := node7Run_det_of R D o o' b ov ov' b7 (node7_contexts_det R D o o' b ov' h)
    (node7_schedule_det R D o o' b ov ov' h b7 hprep) (node7_prepare_det R D o o' b ov' h) w
    (node7_fold_det R D o o' b ov ov' h b7 hprep w hfold)
  refine ⟨hrun, ?_⟩
  unfold node7Executed
  rw [hrun]
  have h6 : (node6Q R D o' b).2 = (node6Q R D o b).2 := by
    show node6Executed R D o' b = node6Executed R D o b
    exact (node6_det_executed R D o o' b (fun q hq => Query.agreesRotor_of_agreesWith R o' ov' q (h q hq))).2
  rw [h6]

end Determinism

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

theorem node7Prepare_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    node7Prepare R D o b = .ready (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
      (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))) :=
  node7Prepare_replay_closed R D o b _ _ _ (node6_actual hR hb hD o hall) (replayGamma3_closed hR hb hD o ho b hall)

theorem node7ContextsOf_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) :
    node7ContextsOf R D o b = node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) := by
  unfold node7ContextsOf
  rw [node7Prepare_actual hR hb hD o ho b hall]
  rfl

/-- The pipeline's items carry the generated contexts (in the supplied budgets). -/
theorem node7Items_carries (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) : CarriesNode7 R D o b (node7Items R D o b b7) := by
  unfold CarriesNode7 node7Items
  rw [itemsOf_fst]
  exact node7ContextsOf_actual hR hb hD o ho b hall

theorem node7Run_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) :
    node7Run R D o b ov b7 w = .processed (node7Prepare R D o b) (compressedFold R o ov (node7Items R D o b b7) w)
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1) := by
  rw [node7Run_ready R D o b ov b7 w _ _ _ _ (node7Prepare_actual hR hb hD o ho b hall), node7Prepare_actual hR hb hD o ho b hall]

/-- **Correctness of the run's parity**: every `some` is the actual σ_{i+3} parity. -/
theorem node7Run_parity_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell) (p : Parity)
    (h : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov (node7Items R D o b b7) w).1 x = some p) :
    p = parity (lapIter (i + 3) σ₀ x) :=
  assembledParity3_correct hR hb hi hρ hD o ho ov hov b hall _ (node7Items_carries hR hb hD o ho b hall b7) w hw x p h

/-- **Conditional completeness of the run's parity** under adequate trace budgets. -/
theorem node7Run_parity_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (x : Cell) (hx : GammaCell (lapIter (i + 3) σ₀) x) :
    ∃ p, assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov (node7Items R D o b b7) w).1 x = some p ∧ p = parity (lapIter (i + 3) σ₀ x) :=
  assembledParity3_complete hR hb hi hρ hD o ho ov hov b hall _ (node7Items_carries hR hb hD o ho b hall b7) w hw hbudget x hx

/-- The run's parity against the actual walker state at T_{i+3}. -/
theorem node7Run_parity_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hρ : ReflInvariant σ₀)
    (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (b7 : Fin (node7ContextsOf R D o b).length → Nat) (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) (x : Cell) (p : Parity)
    (h : assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (compressedFold R o ov (node7Items R D o b b7) w).1 x = some p) :
    p = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols x) :=
  assembledParity3_walker hR hb hi hρ hD o ho ov hov b hall _ (node7Items_carries hR hb hD o ho b hall b7) w hw x p h

end Actual

end TurmiteLean.Parity
