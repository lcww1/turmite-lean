import TurmiteLean.Parity.Node11Schedule

/-!
# Node (11) on the actual node-(10) output: gate, run, accounting, determinism, actual-history correctness

* **The gate** `node11Prepare R D out10`: only the table branch of node (10) whose preparation is READY (the
  retained replay `r` and the closed fossil receipts `rs9`) is processed — the target domain `piDomainList R D r
  rs9` and the contexts `node11Contexts R D r rs9` are generated from it; every other output (not ready, or a
  table whose preparation is not ready — type-admissible malformed payload) is `notReady` with no domain, no
  context and no work (`node11Prepare_ready`, `node11Prepare_notReady_of`, `node11Prepare_ready_iff`). The
  upstream output — geometry, receipts, caches, visitedness table and accounting — is retained on every
  branch (`node11Prepare_src`, `node11Run_src`).
* **The run** `node11Run R D o ov out10 b11 w`: on a ready preparation the compressed parity fold over the
  generated items (budgets by position, `itemsOf`) and the assembled field `assembledParity11`; otherwise
  `failed` with nothing folded (`node11Run_ready`, `node11Run_failed`; the item list, schedule and preparation
  footprint are then empty). The public composition `node11RunOf` consumes `node10Run`'s output.
* **Accounting**: the node-(11) schedule preparation is exposed separately (`node11PrepFootprint`, bookkeeping
  inputs 0, `node11PrepFootprint_inputs`) from the completed fold (external curve labels, the decoded
  compressed coordinates, `node11Chronological_inputs`); `node11Chronological` extends `node10Chronological` in
  order — upstream phases, node-(11) preparation, node-(11) completed fold; a failure adds nothing
  (`node11Chronological_failed`); lawful access in the ORIGINAL oracle domains (`node11Chronological_lawful`)
  and the inherited bound with the preparation cost included (`node11Chronological_length`).
* **Determinism in order**: equal upstream outputs (`node10_det`) → equal preparation, ordered domain, role
  choices and context lists (`node11_prepare_det`, `node11_contexts_det`) → budgets transported
  (`node11_items_det`) → equal schedules from the preparation-footprint agreement (`node11_schedule_det`) →
  the vector transported → equal folds from the completed-fold agreement (`node11_fold_det`) → equal runs,
  parity data and chronological transcripts (`node11Run_det_of`, `node11_det`). No global deduplication,
  cross-stage saving or measured cost is claimed.
* **At an actual return**: with the node-(7) budget premise and the node-(9) receipts closed, the preparation
  is ready with the pipeline's own replay and receipts (`node11Prepare_actual`, provenance derived, never read
  off a tag); the items carry the generated contexts (`node11Items_carries`); every `some` of the run's parity
  is the actual σ_{i+2} parity and lies in Π_{i+2} (`node11RunOf_parity_correct`, `node11RunOf_parity_domain`);
  under adequate node-(11) budgets and representative-label correctness on the node-(11) schedule every cell of
  Π_{i+2} receives its correct parity and the completion check succeeds (`node11RunOf_parity_complete`,
  `node11RunOf_complete11`); the walker restatement at T_{i+2} (`node11RunOf_parity_walker`); sufficient
  node-(11) budgets exist (`exists_sufficient_budgets11Of`).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The gate -/

inductive Node11Prep where
  | notReady (src : Node10Output)
  | ready (src : Node10Output) (replay : ReplayResult) (receipts : List SiteReceipt) (domain : List Cell)
      (contexts : List DecisionContext)

def Node11Prep.src : Node11Prep → Node10Output
  | .notReady s => s
  | .ready s _ _ _ _ => s

def Node11Prep.contexts : Node11Prep → List DecisionContext
  | .notReady _ => []
  | .ready _ _ _ _ c => c

def Node11Prep.domain : Node11Prep → List Cell
  | .notReady _ => []
  | .ready _ _ _ d _ => d

def Node11Prep.isReady : Node11Prep → Bool
  | .notReady _ => false
  | .ready _ _ _ _ _ => true

/-- **The gate**: the table branch with a ready node-(10) preparation, and nothing else. -/
noncomputable def node11Prepare (R : StoredArcState) (D : List Cell) : Node10Output → Node11Prep
  | .table (.ready src9 r rs9) dom10 tbl tr =>
    .ready (.table (.ready src9 r rs9) dom10 tbl tr) r rs9 (piDomainList R D r rs9) (node11Contexts R D r rs9)
  | .table (.skipped src9) dom10 tbl tr => .notReady (.table (.skipped src9) dom10 tbl tr)
  | .table (.fossilIncomplete src9) dom10 tbl tr => .notReady (.table (.fossilIncomplete src9) dom10 tbl tr)
  | .table (.payloadMissing src9) dom10 tbl tr => .notReady (.table (.payloadMissing src9) dom10 tbl tr)
  | .notReady p => .notReady (.notReady p)

section Gate
variable (R : StoredArcState) (D : List Cell)

theorem node11Prepare_ready (src9 : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt) (dom10 : List Cell)
    (tbl : VisTable) (tr : List Query) :
    node11Prepare R D (.table (.ready src9 r rs9) dom10 tbl tr) =
      .ready (.table (.ready src9 r rs9) dom10 tbl tr) r rs9 (piDomainList R D r rs9) (node11Contexts R D r rs9) := rfl

/-- **The upstream output is retained on every branch.** -/
theorem node11Prepare_src : ∀ out10 : Node10Output, (node11Prepare R D out10).src = out10
  | .notReady _ => rfl
  | .table (.ready _ _ _) _ _ _ => rfl
  | .table (.skipped _) _ _ _ => rfl
  | .table (.fossilIncomplete _) _ _ _ => rfl
  | .table (.payloadMissing _) _ _ _ => rfl

theorem node11Prepare_notReady_of (out10 : Node10Output) (h : (node11Prepare R D out10).isReady = false) :
    node11Prepare R D out10 = .notReady out10 := by
  cases hp : node11Prepare R D out10 with
  | ready s r rs9 dom ctxs =>
    rw [hp] at h
    cases h
  | notReady s =>
    have hs := node11Prepare_src R D out10
    rw [hp] at hs
    exact congrArg Node11Prep.notReady hs

/-- **A ready preparation comes only from the table branch with a ready node-(10) preparation**, with that
preparation's replay and receipts and the generated domain and contexts. -/
theorem node11Prepare_ready_iff (out10 src : Node10Output) (r : ReplayResult) (rs9 : List SiteReceipt) (dom : List Cell)
    (ctxs : List DecisionContext) :
    node11Prepare R D out10 = .ready src r rs9 dom ctxs ↔
      (src = out10 ∧ (∃ src9 dom10 tbl tr, out10 = .table (.ready src9 r rs9) dom10 tbl tr) ∧
        dom = piDomainList R D r rs9 ∧ ctxs = node11Contexts R D r rs9) := by
  constructor
  · intro h
    cases out10 with
    | notReady p => cases h
    | table p dom10 tbl tr =>
      cases p with
      | ready src9 r' rs9' =>
        rw [node11Prepare_ready] at h
        cases h
        exact ⟨rfl, ⟨src9, dom10, tbl, tr, rfl⟩, rfl, rfl⟩
      | skipped src9 => cases h
      | fossilIncomplete src9 => cases h
      | payloadMissing src9 => cases h
  · rintro ⟨rfl, ⟨src9, dom10, tbl, tr, rfl⟩, rfl, rfl⟩
    rfl

end Gate

/-! ## The run -/

noncomputable def node11ContextsOf (R : StoredArcState) (D : List Cell) (out10 : Node10Output) : List DecisionContext :=
  (node11Prepare R D out10).contexts

noncomputable def node11Items (R : StoredArcState) (D : List Cell) (out10 : Node10Output)
    (b11 : Fin (node11ContextsOf R D out10).length → Nat) : List (DecisionContext × Nat) :=
  itemsOf (node11ContextsOf R D out10) b11

inductive Node11Result where
  | failed (prep : Node11Prep)
  | processed (prep : Node11Prep) (fold : List ReceiptDX × CurveCache × List Event) (parity : Cell → Option Parity)

def Node11Result.prep : Node11Result → Node11Prep
  | .failed p => p
  | .processed p _ _ => p

/-- The events of a node-(11) result: the completed fold's, none on a failure. -/
def Node11Result.events : Node11Result → List Event
  | .failed _ => []
  | .processed _ fold _ => fold.2.2

/-- **The run**: the compressed parity interface over the generated items and the assembled field on a ready
preparation; otherwise a failure with nothing folded. -/
noncomputable def node11Run (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out10 : Node10Output)
    (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) : Node11Result :=
  match node11Prepare R D out10 with
  | .ready src r rs9 dom ctxs =>
    .processed (.ready src r rs9 dom ctxs) (compressedFold R o ov (node11Items R D out10 b11) w)
      (assembledParity11 R dom (compressedFold R o ov (node11Items R D out10 b11) w).1)
  | .notReady src => .failed (.notReady src)

/-- The preparation footprint of the node-(11) schedule's construction, exposed separately. -/
noncomputable def node11PrepFootprint (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out10 : Node10Output)
    (b11 : Fin (node11ContextsOf R D out10).length → Nat) : List Event :=
  prepFootprint R o ov (node11Items R D out10 b11)

section Run
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out10 : Node10Output)

theorem node11Run_ready (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) (src : Node10Output) (r : ReplayResult)
    (rs9 : List SiteReceipt) (dom : List Cell) (ctxs : List DecisionContext) (h : node11Prepare R D out10 = .ready src r rs9 dom ctxs) :
    node11Run R D o ov out10 b11 w = .processed (.ready src r rs9 dom ctxs) (compressedFold R o ov (node11Items R D out10 b11) w)
      (assembledParity11 R dom (compressedFold R o ov (node11Items R D out10 b11) w).1) := by
  unfold node11Run
  rw [h]

theorem node11Run_failed (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) (h : (node11Prepare R D out10).isReady = false) :
    node11Run R D o ov out10 b11 w = .failed (node11Prepare R D out10) := by
  unfold node11Run
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [hp] at h
    cases h
  | notReady src => rfl

theorem node11Run_prep (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) :
    (node11Run R D o ov out10 b11 w).prep = node11Prepare R D out10 := by
  unfold node11Run
  cases node11Prepare R D out10 <;> rfl

/-- **The upstream output is retained.** -/
theorem node11Run_src (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) :
    (node11Run R D o ov out10 b11 w).prep.src = out10 := by
  rw [node11Run_prep, node11Prepare_src]

theorem node11ContextsOf_not_ready (h : (node11Prepare R D out10).isReady = false) : node11ContextsOf R D out10 = [] := by
  unfold node11ContextsOf
  rw [node11Prepare_notReady_of R D out10 h]
  rfl

theorem node11Items_not_ready (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (h : (node11Prepare R D out10).isReady = false) : node11Items R D out10 b11 = [] := by
  unfold node11Items
  have hc := node11ContextsOf_not_ready R D out10 h
  revert b11
  rw [hc]
  intro b11
  rfl

/-- On a failure nothing is prepared: the preparation footprint is empty. -/
theorem node11PrepFootprint_not_ready (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (h : (node11Prepare R D out10).isReady = false) : node11PrepFootprint R D o ov out10 b11 = [] := by
  unfold node11PrepFootprint
  rw [node11Items_not_ready R D out10 b11 h]
  rfl

/-- The preparation footprint's parity inputs are bookkeeping values, never residual answers. -/
theorem node11PrepFootprint_inputs (b11 : Fin (node11ContextsOf R D out10).length → Nat) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ node11PrepFootprint R D o ov out10 b11) : v = 0 :=
  (foldDX_input_value R o ov dummyAnswer (node11Items R D out10 b11) CurveCache.empty req v h).trans rfl

theorem node11PrepFootprint_lawful (b11 : Fin (node11ContextsOf R D out10).length → Nat) :
    ∀ ev ∈ node11PrepFootprint R D o ov out10 b11, ev.Lawful R :=
  foldDX_lawful R o ov dummyAnswer (node11Items R D out10 b11) CurveCache.empty

theorem node11PrepFootprint_length (b11 : Fin (node11ContextsOf R D out10).length → Nat) :
    (node11PrepFootprint R D o ov out10 b11).length ≤ eventBudgetX (node11Items R D out10 b11) :=
  foldDX_events_length R o ov dummyAnswer (node11Items R D out10 b11) CurveCache.empty

/-- The completed fold's events: lawful, bounded, with the decoded compressed coordinates as inputs. -/
theorem node11Run_events_lawful (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) :
    ∀ ev ∈ (node11Run R D o ov out10 b11 w).events, ev.Lawful R := by
  intro ev hev
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o ov out10 b11 w src r rs9 dom ctxs hp] at hev
    exact foldDX_lawful R o ov _ (node11Items R D out10 b11) CurveCache.empty ev hev
  | notReady src =>
    rw [node11Run_failed R D o ov out10 b11 w (by rw [hp]; rfl)] at hev
    cases hev

theorem node11Run_events_length (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) :
    (node11Run R D o ov out10 b11 w).events.length ≤ eventBudgetX (node11Items R D out10 b11) := by
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o ov out10 b11 w src r rs9 dom ctxs hp]
    exact foldDX_events_length R o ov _ (node11Items R D out10 b11) CurveCache.empty
  | notReady src =>
    rw [node11Run_failed R D o ov out10 b11 w (by rw [hp]; rfl)]
    exact Nat.zero_le _

theorem node11Run_events_inputs (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ (node11Run R D o ov out10 b11 w).events) :
    v = decode (scheduleD R o ov (node11Items R D out10 b11)) (expand (scheduleD R o ov (node11Items R D out10 b11)) w) req := by
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o ov out10 b11 w src r rs9 dom ctxs hp] at h
    exact foldDX_input_value R o ov _ (node11Items R D out10 b11) CurveCache.empty req v h
  | notReady src =>
    rw [node11Run_failed R D o ov out10 b11 w (by rw [hp]; rfl)] at h
    cases h

end Run

/-! ## The public composition and its chronological accounting -/

section Composition
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
  (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)

/-- **The public node-(11) run** on the output actually produced by node (10). -/
noncomputable def node11RunOf : Node11Result := node11Run R D o ov (node10Run R D o b ov b7 w b9) b11 w11

/-- The chronological transcript through node (11): the upstream phases, then the node-(11) schedule
preparation, then the node-(11) completed fold. -/
noncomputable def node11Chronological : List Event :=
  node10Chronological R D o b ov b7 w b9 ++ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 ++
    (node11RunOf R D o b ov b7 w b9 b11 w11).events

theorem node11RunOf_src : (node11RunOf R D o b ov b7 w b9 b11 w11).prep.src = node10Run R D o b ov b7 w b9 :=
  node11Run_src R D o ov _ b11 w11

/-- **A failure adds nothing**: the chronological transcript is the node-(10) one. -/
theorem node11Chronological_failed (h : (node11Prepare R D (node10Run R D o b ov b7 w b9)).isReady = false) :
    node11Chronological R D o b ov b7 w b9 b11 w11 = node10Chronological R D o b ov b7 w b9 := by
  unfold node11Chronological node11RunOf
  rw [node11PrepFootprint_not_ready R D o ov _ b11 h, node11Run_failed R D o ov _ b11 w11 h]
  show _ ++ [] ++ [] = _
  rw [List.append_nil, List.append_nil]

theorem node11Chronological_lawful : ∀ ev ∈ node11Chronological R D o b ov b7 w b9 b11 w11, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · rcases List.mem_append.mp h with h | h
    · exact node10Chronological_lawful R D o b ov b7 w b9 ev h
    · exact node11PrepFootprint_lawful R D o ov _ b11 ev h
  · exact node11Run_events_lawful R D o ov _ b11 w11 ev h

/-- **The inherited bound, the node-(11) preparation cost included.** -/
theorem node11Chronological_length :
    (node11Chronological R D o b ov b7 w b9 b11 w11).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + eventBudgetX (node7Items R D o b b7) +
        budgetTotal (node9Sites R D o b ov b7 w) b9 + (node10Run R D o b ov b7 w b9).domain.length +
        eventBudgetX (node11Items R D (node10Run R D o b ov b7 w b9) b11) +
        eventBudgetX (node11Items R D (node10Run R D o b ov b7 w b9) b11) := by
  unfold node11Chronological node11RunOf
  rw [List.length_append, List.length_append]
  have h1 := node10Chronological_length R D o b ov b7 w b9
  have h2 := node11PrepFootprint_length R D o ov (node10Run R D o b ov b7 w b9) b11
  have h3 := node11Run_events_length R D o ov (node10Run R D o b ov b7 w b9) b11 w11
  omega

/-- **The inputs of the chronological transcript**: bookkeeping zeros in either preparation, decoded compressed
coordinates of the respective schedule in either completed fold; no other input exists. -/
theorem node11Chronological_inputs (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ node11Chronological R D o b ov b7 w b9 b11 w11) :
    (Event.input req v ∈ node7PrepFootprint R D o b ov b7 ∧ v = 0) ∨
    (Event.input req v ∈ (node7Run R D o b ov b7 w).events ∧
      v = decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w) req) ∨
    (Event.input req v ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 ∧ v = 0) ∨
    (Event.input req v ∈ (node11RunOf R D o b ov b7 w b9 b11 w11).events ∧
      v = decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
        (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11) req) := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases node10Chronological_inputs R D o b ov b7 w b9 req v h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl ⟨h, node11PrepFootprint_inputs R D o ov _ b11 req v h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, node11Run_events_inputs R D o ov _ b11 w11 req v h⟩))

end Composition

/-! ## Determinism, derived in order -/

/-- Run determinism from the derived equalities of the preparation and of the fold. -/
theorem node11Run_det_of (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (out10 out10' : Node10Output)
    (hprep : node11Prepare R D out10' = node11Prepare R D out10) (b11 : Fin (node11ContextsOf R D out10).length → Nat)
    (hctx : node11ContextsOf R D out10' = node11ContextsOf R D out10)
    (hsched : scheduleD R o' ov' (node11Items R D out10' (transportBudgets hctx b11)) = scheduleD R o ov (node11Items R D out10 b11))
    (w : Fin (cdim (scheduleD R o ov (node11Items R D out10 b11))) → Parity)
    (hfold : compressedFold R o' ov' (node11Items R D out10' (transportBudgets hctx b11)) (transportVec hsched w) =
      compressedFold R o ov (node11Items R D out10 b11) w) :
    node11Run R D o' ov' out10' (transportBudgets hctx b11) (transportVec hsched w) = node11Run R D o ov out10 b11 w := by
  cases hp : node11Prepare R D out10 with
  | ready src r rs9 dom ctxs =>
    rw [node11Run_ready R D o' ov' out10' _ _ src r rs9 dom ctxs (hprep.trans hp),
      node11Run_ready R D o ov out10 b11 w src r rs9 dom ctxs hp, hfold]
  | notReady src =>
    rw [node11Run_failed R D o' ov' out10' _ _ (by rw [hprep, hp]; rfl), node11Run_failed R D o ov out10 b11 w (by rw [hp]; rfl),
      hprep]

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)))
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o')
  (h10 : ∀ q ∈ (node10Run R D o b ov b7 w b9).transcript, q.AgreesVis R ov')
include hfold h9 h10

/-- **Equal upstream outputs** from the reviewed node-(10) determinism. -/
theorem node11_upstream_det :
    node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node10Run R D o b ov b7 w b9 :=
  (node10_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10).1

/-- **Equal preparations**: hence equal ordered domains, role choices and context lists. -/
theorem node11_prepare_det :
    node11Prepare R D (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)) =
      node11Prepare R D (node10Run R D o b ov b7 w b9) := by
  rw [node11_upstream_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10]

theorem node11_contexts_det :
    node11ContextsOf R D (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)) =
      node11ContextsOf R D (node10Run R D o b ov b7 w b9) := by
  unfold node11ContextsOf
  rw [node11_prepare_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10]

theorem node11_items_det (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat) :
    node11Items R D (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9))
      (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11) =
      node11Items R D (node10Run R D o b ov b7 w b9) b11 :=
  itemsOf_transport _ b11

/-- **Equal schedules** from the node-(11) preparation-footprint agreement, before any vector is transported. -/
theorem node11_schedule_det (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov') :
    scheduleD R o' ov' (node11Items R D (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9))
      (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)) =
      scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) := by
  rw [node11_items_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11]
  exact scheduleD_det R o o' ov ov' _ hprep11

/-- **Equal folds** from the completed-fold agreement, the vector transported along the schedule equality. -/
theorem node11_fold_det (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov')
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
        (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11))) :
    compressedFold R o' ov' (node11Items R D (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9))
      (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11))
      (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11) =
      compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11 := by
  unfold compressedFold
  rw [transport_expand_decode (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11,
    node11_items_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11]
  exact foldDX_det R o o' ov ov' _ _ (node11Items R D (node10Run R D o b ov b7 w b9) b11) CurveCache.empty hfold11

/-- **Pipeline determinism through node (11)**: the same run (hence the same parity data and outcome) and the
same chronological transcript. -/
theorem node11_det (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov')
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
        (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11))) :
    node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11) =
      node11RunOf R D o b ov b7 w b9 b11 w11 ∧
    node11Chronological R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11) =
      node11Chronological R D o b ov b7 w b9 b11 w11 := by
  have hrun := node11Run_det_of R D o o' ov ov' _ _ (node11_prepare_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11
    (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10)
    (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11
    (node11_fold_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11)
  refine ⟨hrun, ?_⟩
  unfold node11Chronological
  have hpf : node11PrepFootprint R D o' ov' (node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
      (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
      (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9))
      (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11) =
      node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 := by
    unfold node11PrepFootprint
    rw [node11_items_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11]
    exact prepFootprint_det R o o' ov ov' _ hprep11
  rw [(node10_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10).2.2, hpf]
  unfold node11RunOf
  rw [hrun]

end Determinism

/-! ## At an actual return: provenance, correctness, completeness -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Readiness and provenance at an actual return**: with the node-(7) budget premise and the node-(9) receipts
closed, the preparation is ready with the pipeline's own replay and receipts, and the generated domain and
contexts. -/
theorem node11Prepare_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts) :
    node11Prepare R D (node10Run R D o b ov b7 w b9) =
      .ready (node10Run R D o b ov b7 w b9) (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (node9Run R D o b ov b7 w b9).receipts
        (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
        (node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts) := by
  rw [node10Run_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9]
  rfl

theorem node11ContextsOf_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts) :
    node11ContextsOf R D (node10Run R D o b ov b7 w b9) =
      node11Contexts R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts := by
  unfold node11ContextsOf
  rw [node11Prepare_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9]
  rfl

/-- The pipeline's items carry the generated contexts, with the pipeline's own receipts in their foldFossils form
(the budgets transported along the derived site-list equality). -/
theorem node11Items_carries (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat) :
    CarriesNode11 R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o
        (canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
            (compressedFold R o ov (node7Items R D o b b7) w).1))
        (transportSites (node9Sites_of_complete hR hb hD o ho b hall ov b7 w
          (node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget)).symm b9))
      (node11Items R D (node10Run R D o b ov b7 w b9) b11) := by
  unfold CarriesNode11 node11Items
  rw [itemsOf_fst, node11ContextsOf_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9,
    node9_receipts_of_complete hR hb hD o ho b hall ov b7 w
      (node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) b9]

/-- The run at an actual return: processed, with the pipeline's own data. -/
theorem node11RunOf_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity) :
    node11RunOf R D o b ov b7 w b9 b11 w11 =
      .processed (node11Prepare R D (node10Run R D o b ov b7 w b9))
        (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11)
        (assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
          (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1) := by
  unfold node11RunOf
  rw [node11Run_ready R D o ov _ b11 w11 _ _ _ _ _ (node11Prepare_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9),
    node11Prepare_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9]

/-- **Correctness of the run's parity**: every `some` is the actual σ_{i+2} parity. -/
theorem node11RunOf_parity_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11) (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1 z = some p) :
    p = parity (lapIter (i + 2) σ₀ z) := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have hall9' := hall9
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at h hall9'
  exact assembledParity11_correct hR hb hi hρ hD o ho ov hov b hall _
    (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9' _
    (node11Items_carries hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11) w11 hw11 z p h

/-- **Nothing outside Π_{i+2}**: every `some` lies in the target parity domain. -/
theorem node11RunOf_parity_domain (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (rs : List ReceiptDX) (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      rs z = some p) : PiDomain σ₀ (i + 2) z := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at h hall9
  exact assembledParity11_domain_actual hR hb hD o ho b hall _
    (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9 rs z p h

/-- **Conditional completeness** under adequate node-(11) budgets and representative-label correctness on the
node-(11) schedule: every cell of Π_{i+2} receives its correct parity. -/
theorem node11RunOf_parity_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (z : Cell) (hz : PiDomain σ₀ (i + 2) z) :
    ∃ p, assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1 z = some p ∧
      p = parity (lapIter (i + 2) σ₀ z) := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have hall9' := hall9
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at hall9'
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9]
  exact assembledParity11_complete hR hb hi hρ hD o ho ov hov b hall _
    (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9' _
    (node11Items_carries hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11) w11 hw11 hbudget11 z hz

/-- **The completion check succeeds** under the same premises (availability, checked). -/
theorem node11RunOf_complete11 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    complete11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1 = true := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have hall9' := hall9
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at hall9'
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9]
  exact complete11_actual hR hb hi hρ hD o ho ov hov b hall _
    (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9' _
    (node11Items_carries hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11) w11 hw11 hbudget11

/-- The run's parity against the actual walker state at T_{i+2}. -/
theorem node11RunOf_parity_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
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
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11) (z : Cell) (p : Parity)
    (h : assembledParity11 R (piDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
      (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).1 z = some p) :
    p = parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols z) := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  exact node11RunOf_parity_correct hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 z p h

/-- **Sufficient node-(11) budgets exist** for the pipeline's own context list (an existence statement). -/
theorem exists_sufficient_budgets11Of (hb : BlockAligned σ₀) (R : StoredArcState) (D : List Cell)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (out10 : Node10Output) :
    ∃ b11 : Fin (node11ContextsOf R D out10).length → Nat,
      ∀ x ∈ node11Items R D out10 b11, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2 :=
  exists_sufficient_budgets11 hb R o (node11ContextsOf R D out10)

end Actual

end TurmiteLean.Parity
