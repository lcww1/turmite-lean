import TurmiteLean.Parity.Visited2Domain
import TurmiteLean.Parity.Visited2Table

/-!
# Node (10) on the actual node-(9) output: readiness, provenance, the table, accounting, determinism

* **The retained payload.** The reviewed outputs carry the ready node-(7) preparation (bundle, node-(5)
  receipts, the captured Γ_{i+3} replay, contexts) through their retained sources; `Node9Output.retainedReplay`
  reads the replay back through `Node8Output.src` / `Node7Result` (`none` when no ready preparation is
  retained). The reconstructed Γ_{i+2} is the prefix `(reconstructGamma R D).path` of the record and the
  presentation.
* **The readiness gate** `node10Prepare`: the node-(9) output must be TRACED (a skipped output has an empty
  receipt list, on which `AllClosed` holds vacuously — it is never read as a complete empty fossil
  collection: `node10Prepare_skipped`), all of its fossil receipts must be closed (`fossilIncomplete`
  otherwise), and the retained source must carry the replay (`payloadMissing` otherwise — missing geometry is
  never replaced by an empty collection). Only then is the preparation `ready src r rs9`
  (`node10Prepare_ready_iff`); the upstream output is retained on every branch (`node10Prepare_src`).
* **The run** `node10 R D ov out9`: on a ready preparation the exact target domain `nDomainList R D r rs9` and
  the finite table `visTable R ov` over it, with the table's own transcript; otherwise `notReady` with no
  table and no question (`node10_ready`, `node10_notReady`, `node10_transcript_notReady`).
* **The public composition** `node10Run R D o b ov b7 w b9 := node10 R D ov (node9Run R D o b ov b7 w b9)`;
  `node10Executed` and `node10Chronological` extend the node-(9) transcripts by the node-(10) questions, in
  chronological order; node (10) introduces no parity input of either kind (`node10Chronological_inputs`),
  every question is a visitedness question outside the original dom(N) (`node10Executed_lawful`,
  `node10Chronological_lawful`) and the bounds add the domain size (`node10Executed_length`,
  `node10Chronological_length`).
* **Provenance and correctness at an actual return.** With the node-(7) budget premise the node-(9) run is
  traced; whenever its fossil receipts are closed, the preparation is ready with the pipeline's own replay
  and receipts (`node10Prepare_actual`, `node10Run_actual`), the table's domain is exactly `NDomain σ₀ (i+2)`
  (`node10_domain_actual`), every entry is the actual T_{i+2} visited flag (`node10_entry_actual`), and the
  lookup returns it on dom(N_{i+2}) and nothing outside (`node10_lookup_actual`, `node10_lookup_none_actual`).
  No full-field visitedness recovery is claimed. Conditional completion needs no new budget: sufficient
  node-(9) budgets exist, and with them node (10) is ready with the exact domain (`exists_node10_ready`).
* **Determinism in order**: equal node-(9) outputs (`node9_det`) give an equal preparation and an equal ordered
  target-domain list; agreement on the recorded visitedness answers then gives equal tables and transcripts
  (`node10_det_of`, `node10_det`). The preparation-phase equality of the chronological transcript is derived
  explicitly (`prepFootprint_det`, `node7PrepFootprint_det`, `node9Chronological_det`): `node9_det` does not
  state it.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The retained payload -/

/-- The captured Γ_{i+3} replay of a preparation: the ready preparation's; none otherwise. -/
def Node7Prep.retainedReplay : Node7Prep → Option ReplayResult
  | .ready _ _ r _ => some r
  | .prefixIncomplete _ => none
  | .companionIncomplete _ => none
  | .replayIncomplete _ _ _ => none

def Node7Result.retainedReplay : Node7Result → Option ReplayResult
  | .failed prep => prep.retainedReplay
  | .processed prep _ _ => prep.retainedReplay

def Node8Output.retainedReplay (out : Node8Output) : Option ReplayResult := out.src.retainedReplay

def Node9Output.retainedReplay (out : Node9Output) : Option ReplayResult := out.src.retainedReplay

/-! ## The readiness gate -/

inductive Node10Prep where
  /-- The node-(9) output is skipped: nothing was traced; its empty receipt list is NOT a fossil collection. -/
  | skipped (src : Node9Output)
  /-- Traced, but some fossil receipt is not closed. -/
  | fossilIncomplete (src : Node9Output)
  /-- Traced and closed, but the retained source carries no replay: missing geometry, not an empty one. -/
  | payloadMissing (src : Node9Output)
  /-- Traced, every fossil receipt closed, the replay retained. -/
  | ready (src : Node9Output) (replay : ReplayResult) (receipts : List SiteReceipt)

def Node10Prep.src : Node10Prep → Node9Output
  | .skipped src => src
  | .fossilIncomplete src => src
  | .payloadMissing src => src
  | .ready src _ _ => src

def Node10Prep.isReady : Node10Prep → Bool
  | .ready _ _ _ => true
  | .skipped _ => false
  | .fossilIncomplete _ => false
  | .payloadMissing _ => false

/-- **The readiness gate.** -/
noncomputable def node10Prepare : Node9Output → Node10Prep
  | .skipped src => .skipped (.skipped src)
  | .traced src rs9 =>
    if allClosedB rs9 then
      match src.retainedReplay with
      | some r => .ready (.traced src rs9) r rs9
      | none => .payloadMissing (.traced src rs9)
    else .fossilIncomplete (.traced src rs9)

theorem node10Prepare_skipped (src : Node8Output) : node10Prepare (.skipped src) = .skipped (.skipped src) := rfl

theorem node10Prepare_fossilIncomplete (src : Node8Output) (rs9 : List SiteReceipt) (h : ¬ AllClosed rs9) :
    node10Prepare (.traced src rs9) = .fossilIncomplete (.traced src rs9) := by
  have hb : allClosedB rs9 = false := by
    cases hc : allClosedB rs9
    · rfl
    · exact absurd ((allClosedB_iff rs9).mp hc) h
  simp only [node10Prepare, hb, Bool.false_eq_true, ↓reduceIte]

theorem node10Prepare_payloadMissing (src : Node8Output) (rs9 : List SiteReceipt) (hall : AllClosed rs9)
    (h : src.retainedReplay = none) : node10Prepare (.traced src rs9) = .payloadMissing (.traced src rs9) := by
  have hb : allClosedB rs9 = true := (allClosedB_iff rs9).mpr hall
  simp only [node10Prepare, hb, ↓reduceIte, h]

theorem node10Prepare_ready (src : Node8Output) (rs9 : List SiteReceipt) (r : ReplayResult) (hall : AllClosed rs9)
    (h : src.retainedReplay = some r) : node10Prepare (.traced src rs9) = .ready (.traced src rs9) r rs9 := by
  have hb : allClosedB rs9 = true := (allClosedB_iff rs9).mpr hall
  simp only [node10Prepare, hb, ↓reduceIte, h]

/-- **The upstream output is retained on every branch.** -/
theorem node10Prepare_src : ∀ out9 : Node9Output, (node10Prepare out9).src = out9
  | .skipped _ => rfl
  | .traced src rs9 => by
    by_cases hall : AllClosed rs9
    · cases hr : src.retainedReplay with
      | some r =>
        rw [node10Prepare_ready src rs9 r hall hr]
        rfl
      | none =>
        rw [node10Prepare_payloadMissing src rs9 hall hr]
        rfl
    · rw [node10Prepare_fossilIncomplete src rs9 hall]
      rfl

/-- A skipped output never passes the gate, whatever `AllClosed` says of its empty receipt list. -/
theorem node10Prepare_skipped_not_ready (src : Node8Output) : (node10Prepare (.skipped src)).isReady = false := rfl

/-- **A ready preparation comes only from a traced output whose fossil receipts all closed and whose retained
source carries the replay**, with the output's own receipts. -/
theorem node10Prepare_ready_iff (out9 out : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt) :
    node10Prepare out9 = .ready out r rs9 ↔
      (out = out9 ∧ ∃ src, out9 = .traced src rs9 ∧ AllClosed rs9 ∧ src.retainedReplay = some r) := by
  constructor
  · intro h
    cases out9 with
    | skipped src =>
      rw [node10Prepare_skipped] at h
      cases h
    | traced src rs =>
      by_cases hall : AllClosed rs
      · cases hr : src.retainedReplay with
        | some r' =>
          rw [node10Prepare_ready src rs r' hall hr] at h
          cases h
          exact ⟨rfl, src, rfl, hall, hr⟩
        | none =>
          rw [node10Prepare_payloadMissing src rs hall hr] at h
          cases h
      · rw [node10Prepare_fossilIncomplete src rs hall] at h
        cases h
  · rintro ⟨rfl, src, rfl, hall, hr⟩
    exact node10Prepare_ready src rs9 r hall hr

/-! ## The run -/

inductive Node10Output where
  | notReady (prep : Node10Prep)
  | table (prep : Node10Prep) (domain : List Cell) (tbl : VisTable) (transcript : List Query)

def Node10Output.prep : Node10Output → Node10Prep
  | .notReady p => p
  | .table p _ _ _ => p

def Node10Output.domain : Node10Output → List Cell
  | .notReady _ => []
  | .table _ d _ _ => d

def Node10Output.tbl : Node10Output → VisTable
  | .notReady _ => []
  | .table _ _ t _ => t

def Node10Output.transcript : Node10Output → List Query
  | .notReady _ => []
  | .table _ _ _ t => t

/-- **Node (10)**: on a ready preparation the exact target domain and the finite visitedness table over it,
with the table's own transcript; otherwise not ready, no table, no question. -/
noncomputable def node10 (R : StoredArcState) (D : List Cell) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (out9 : Node9Output) : Node10Output :=
  match node10Prepare out9 with
  | .ready src r rs9 =>
    .table (.ready src r rs9) (nDomainList R D r rs9) (visTable R ov (nDomainList R D r rs9)).1
      (visTable R ov (nDomainList R D r rs9)).2
  | .skipped src => .notReady (.skipped src)
  | .fossilIncomplete src => .notReady (.fossilIncomplete src)
  | .payloadMissing src => .notReady (.payloadMissing src)

section Branches
variable (R : StoredArcState) (D : List Cell) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (out9 : Node9Output)

theorem node10_ready (src : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt)
    (h : node10Prepare out9 = .ready src r rs9) :
    node10 R D ov out9 = .table (.ready src r rs9) (nDomainList R D r rs9) (visTable R ov (nDomainList R D r rs9)).1
      (visTable R ov (nDomainList R D r rs9)).2 := by
  unfold node10
  rw [h]

theorem node10_notReady (h : (node10Prepare out9).isReady = false) : node10 R D ov out9 = .notReady (node10Prepare out9) := by
  unfold node10
  cases hp : node10Prepare out9 with
  | ready src r rs9 =>
    rw [hp] at h
    cases h
  | skipped src => rfl
  | fossilIncomplete src => rfl
  | payloadMissing src => rfl

theorem node10_prep : (node10 R D ov out9).prep = node10Prepare out9 := by
  unfold node10
  cases node10Prepare out9 <;> rfl

/-- **The upstream output is retained.** -/
theorem node10_src : (node10 R D ov out9).prep.src = out9 := by
  rw [node10_prep, node10Prepare_src]

theorem node10_transcript_notReady (h : (node10Prepare out9).isReady = false) : (node10 R D ov out9).transcript = [] := by
  rw [node10_notReady R D ov out9 h]
  rfl

theorem node10_transcript_ready (src : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt)
    (h : node10Prepare out9 = .ready src r rs9) :
    (node10 R D ov out9).transcript = (visTable R ov (nDomainList R D r rs9)).2 := by
  rw [node10_ready R D ov out9 src r rs9 h]
  rfl

theorem node10_domain_ready (src : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt)
    (h : node10Prepare out9 = .ready src r rs9) : (node10 R D ov out9).domain = nDomainList R D r rs9 := by
  rw [node10_ready R D ov out9 src r rs9 h]
  rfl

theorem node10_tbl_ready (src : Node9Output) (r : ReplayResult) (rs9 : List SiteReceipt)
    (h : node10Prepare out9 = .ready src r rs9) :
    (node10 R D ov out9).tbl = (visTable R ov (nDomainList R D r rs9)).1 := by
  rw [node10_ready R D ov out9 src r rs9 h]
  rfl

/-- The transcript is derived from the branch and the table actually produced. -/
theorem node10_transcript_eq : (node10 R D ov out9).transcript = (visTable R ov (node10 R D ov out9).domain).2 := by
  cases hp : node10Prepare out9 with
  | ready src r rs9 =>
    rw [node10_transcript_ready R D ov out9 src r rs9 hp, node10_domain_ready R D ov out9 src r rs9 hp]
  | skipped src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl
  | fossilIncomplete src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl
  | payloadMissing src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl

theorem node10_tbl_eq : (node10 R D ov out9).tbl = (visTable R ov (node10 R D ov out9).domain).1 := by
  cases hp : node10Prepare out9 with
  | ready src r rs9 =>
    rw [node10_tbl_ready R D ov out9 src r rs9 hp, node10_domain_ready R D ov out9 src r rs9 hp]
  | skipped src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl
  | fossilIncomplete src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl
  | payloadMissing src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    rfl

/-- **Lawful access**: every node-(10) question is a visitedness question outside the original dom(N). -/
theorem node10_transcript_visOutside : ∀ q ∈ (node10 R D ov out9).transcript, q.VisOutside R := by
  rw [node10_transcript_eq]
  exact visTable_visOutside R ov _

theorem node10_transcript_lawful : ∀ q ∈ (node10 R D ov out9).transcript, q.Lawful R :=
  fun q hq => Query.lawful_of_visOutside R q (node10_transcript_visOutside R D ov out9 q hq)

/-- **Event bound from the domain size**; zero on every failure branch. -/
theorem node10_transcript_length : (node10 R D ov out9).transcript.length ≤ (node10 R D ov out9).domain.length := by
  rw [node10_transcript_eq]
  exact visTable_transcript_length R ov _

/-- The table covers exactly its domain, with unique keys. -/
theorem node10_keys : (node10 R D ov out9).tbl.map Prod.fst = (node10 R D ov out9).domain := by
  rw [node10_tbl_eq, visTable_keys]

theorem node10_domain_nodup : (node10 R D ov out9).domain.Nodup := by
  cases hp : node10Prepare out9 with
  | ready src r rs9 =>
    rw [node10_domain_ready R D ov out9 src r rs9 hp]
    exact nDomainList_nodup R D r rs9
  | skipped src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    exact List.nodup_nil
  | fossilIncomplete src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    exact List.nodup_nil
  | payloadMissing src =>
    rw [node10_notReady R D ov out9 (by rw [hp]; rfl)]
    exact List.nodup_nil

theorem node10_keys_nodup : ((node10 R D ov out9).tbl.map Prod.fst).Nodup := by
  rw [node10_keys]
  exact node10_domain_nodup R D ov out9

end Branches

/-! ## Determinism of the transformation for equal upstream outputs -/

theorem node10_det_of (R : StoredArcState) (D : List Cell) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (out9 out9' : Node9Output) (hout : out9' = out9)
    (h10 : ∀ q ∈ (node10 R D ov out9).transcript, q.AgreesVis R ov') : node10 R D ov' out9' = node10 R D ov out9 := by
  rw [hout]
  cases hp : node10Prepare out9 with
  | ready src r rs9 =>
    rw [node10_transcript_ready R D ov out9 src r rs9 hp] at h10
    rw [node10_ready R D ov' out9 src r rs9 hp, node10_ready R D ov out9 src r rs9 hp, visTable_det R ov ov' _ h10]
  | skipped src =>
    rw [node10_notReady R D ov' out9 (by rw [hp]; rfl), node10_notReady R D ov out9 (by rw [hp]; rfl)]
  | fossilIncomplete src =>
    rw [node10_notReady R D ov' out9 (by rw [hp]; rfl), node10_notReady R D ov out9 (by rw [hp]; rfl)]
  | payloadMissing src =>
    rw [node10_notReady R D ov' out9 (by rw [hp]; rfl), node10_notReady R D ov out9 (by rw [hp]; rfl)]

/-! ## The public composition -/

section Composition
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)

/-- **The public node-(10) run** on the output actually produced by node (9). -/
noncomputable def node10Run : Node10Output := node10 R D ov (node9Run R D o b ov b7 w b9)

/-- The executed transcript through node (10). -/
noncomputable def node10Executed : List Event :=
  node9Executed R D o b ov b7 w b9 ++ (node10Run R D o b ov b7 w b9).transcript.map Event.query

/-- The chronological transcript through node (10): node (6), schedule preparation, the completed parity fold,
node (9), node (10). -/
noncomputable def node10Chronological : List Event :=
  node9Chronological R D o b ov b7 w b9 ++ (node10Run R D o b ov b7 w b9).transcript.map Event.query

theorem node10Run_src : (node10Run R D o b ov b7 w b9).prep.src = node9Run R D o b ov b7 w b9 :=
  node10_src R D ov _

/-- A failure branch adds no event and retains all upstream accounting. -/
theorem node10Executed_notReady (h : (node10Prepare (node9Run R D o b ov b7 w b9)).isReady = false) :
    node10Executed R D o b ov b7 w b9 = node9Executed R D o b ov b7 w b9 := by
  unfold node10Executed node10Run
  rw [node10_transcript_notReady R D ov _ h, List.map_nil, List.append_nil]

theorem node10Chronological_notReady (h : (node10Prepare (node9Run R D o b ov b7 w b9)).isReady = false) :
    node10Chronological R D o b ov b7 w b9 = node9Chronological R D o b ov b7 w b9 := by
  unfold node10Chronological node10Run
  rw [node10_transcript_notReady R D ov _ h, List.map_nil, List.append_nil]

theorem node10Executed_lawful : ∀ ev ∈ node10Executed R D o b ov b7 w b9, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact node9Executed_lawful R D o b ov b7 w b9 ev h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact node10_transcript_lawful R D ov _ q hq

theorem node10Chronological_lawful : ∀ ev ∈ node10Chronological R D o b ov b7 w b9, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact node9Chronological_lawful R D o b ov b7 w b9 ev h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact node10_transcript_lawful R D ov _ q hq

theorem node10Executed_length :
    (node10Executed R D o b ov b7 w b9).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + budgetTotal (node9Sites R D o b ov b7 w) b9 +
        (node10Run R D o b ov b7 w b9).domain.length := by
  unfold node10Executed
  rw [List.length_append, List.length_map]
  have h1 := node9Executed_length R D o b ov b7 w b9
  have h2 := node10_transcript_length R D ov (node9Run R D o b ov b7 w b9)
  unfold node10Run
  omega

theorem node10Chronological_length :
    (node10Chronological R D o b ov b7 w b9).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + eventBudgetX (node7Items R D o b b7) +
        budgetTotal (node9Sites R D o b ov b7 w) b9 + (node10Run R D o b ov b7 w b9).domain.length := by
  unfold node10Chronological
  rw [List.length_append, List.length_map]
  have h1 := node9Chronological_length R D o b ov b7 w b9
  have h2 := node10_transcript_length R D ov (node9Run R D o b ov b7 w b9)
  unfold node10Run
  omega

/-- **Node (10) introduces no parity input of either kind**: the inputs of the chronological transcript are
those of the node-(9) one — bookkeeping zeros in the preparation, decoded compressed coordinates in the fold. -/
theorem node10Chronological_inputs (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ node10Chronological R D o b ov b7 w b9) :
    (Event.input req v ∈ node7PrepFootprint R D o b ov b7 ∧ v = 0) ∨
      (Event.input req v ∈ (node7Run R D o b ov b7 w).events ∧
        v = decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w) req) := by
  rcases List.mem_append.mp h with h | h
  · exact node9Chronological_inputs R D o b ov b7 w b9 req v h
  · obtain ⟨q, _, hq⟩ := List.mem_map.mp h
    cases hq

end Composition

/-! ## Determinism, derived in order -/

/-- **Preparation-phase equality**: agreement on the preparation footprint's queries gives the same footprint
(its dummy inputs agree by construction). -/
theorem prepFootprint_det (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ prepFootprint R o ov items → q.AgreesWith R o' ov') :
    prepFootprint R o' ov' items = prepFootprint R o ov items := by
  have hag : ∀ ev ∈ prepFootprint R o ov items, ev.AgreesWith R o' ov' dummyAnswer := by
    intro ev hev
    cases ev with
    | query q => exact hprep q hev
    | input req v =>
      show dummyAnswer req = v
      exact (foldDX_input_value R o ov dummyAnswer items CurveCache.empty req v hev).symm
  unfold prepFootprint foldDXFromEmpty
  rw [foldDX_det R o o' ov ov' dummyAnswer dummyAnswer items CurveCache.empty hag]

/-- The preparation footprint of the node-(7) pipeline is determined by the node-(6) agreement (equal items)
and the preparation-footprint agreement. -/
theorem node7PrepFootprint_det (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov') :
    node7PrepFootprint R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7) = node7PrepFootprint R D o b ov b7 := by
  unfold node7PrepFootprint
  rw [node7_items_det R D o o' b ov' h b7]
  exact prepFootprint_det R o o' ov ov' (node7Items R D o b b7) hprep

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)))
include hfold

/-- **Equality of the complete chronological transcripts**: the node-(6) part from the node-(6) agreement, the
preparation from `prepFootprint_det`, the fold from the node-(7) run equality, the node-(9) part from `node9_det`. -/
theorem node9Chronological_det (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o') :
    node9Chronological R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node9Chronological R D o b ov b7 w b9 := by
  unfold node9Chronological
  have h6 : (node6Q R D o' b).2 = (node6Q R D o b).2 :=
    (node6_det_executed R D o o' b (fun q hq => Query.agreesRotor_of_agreesWith R o' ov' q (h q hq))).2
  rw [h6, node7PrepFootprint_det R D o o' b ov ov' h b7 hprep, (node7_det R D o o' b ov ov' h b7 hprep w hfold).1,
    (node9_det R D o o' b ov ov' h b7 hprep w hfold b9 h9).2.1]

/-- **Pipeline determinism through node (10)**: equal node-(9) outputs, hence an equal preparation and an equal
ordered target-domain list, then equal tables and transcripts from agreement on the recorded visitedness
answers. -/
theorem node10_det (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o')
    (h10 : ∀ q ∈ (node10Run R D o b ov b7 w b9).transcript, q.AgreesVis R ov') :
    node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node10Run R D o b ov b7 w b9 ∧
    node10Executed R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node10Executed R D o b ov b7 w b9 ∧
    node10Chronological R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node10Chronological R D o b ov b7 w b9 := by
  have h9det := node9_det R D o o' b ov ov' h b7 hprep w hfold b9 h9
  have hrun : node10Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
      (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
      (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node10Run R D o b ov b7 w b9 :=
    node10_det_of R D ov ov' _ _ h9det.1 h10
  refine ⟨hrun, ?_, ?_⟩
  · unfold node10Executed
    rw [hrun, h9det.2.2]
  · unfold node10Chronological
    rw [hrun, node9Chronological_det R D o o' b ov ov' h b7 hprep w hfold b9 h9]

end Determinism

/-! ## At an actual return: provenance, readiness, the exact domain and the correct entries -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Provenance of the retained replay**: at an actual return the node-(9) output's retained source carries
the pipeline's own Γ_{i+3} replay (no completeness of the upstream output is needed). -/
theorem node9Run_replay_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    (node9Run R D o b ov b7 w b9).retainedReplay = some (replayGamma3 R D (foldSites R o (siteListOf R D) b)) := by
  unfold Node9Output.retainedReplay
  rw [node9Run_src]
  unfold node8Of Node8Output.retainedReplay
  rw [node8_src, node7Run_actual hR hb hD o ho b hall ov b7 w, node7Prepare_actual hR hb hD o ho b hall]
  rfl

/-- **Readiness at an actual return**: with the node-(7) budget premise the node-(9) run is traced, and with its
fossil receipts closed the preparation is ready with the pipeline's own replay and the run's own receipts. -/
theorem node10Prepare_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts) :
    node10Prepare (node9Run R D o b ov b7 w b9) =
      .ready (node9Run R D o b ov b7 w b9) (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (node9Run R D o b ov b7 w b9).receipts := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  have hr : (node8Of R D o b ov b7 w).retainedReplay = some (replayGamma3 R D (foldSites R o (siteListOf R D) b)) := by
    have hh := node9Run_replay_actual hR hb hD o ho b hall ov b7 w b9
    unfold Node9Output.retainedReplay at hh
    rw [node9Run_src] at hh
    exact hh
  have htr : node9Run R D o b ov b7 w b9 =
      .traced (node8Of R D o b ov b7 w) (foldFossils R D (node8Of R D o b ov b7 w).bundle o (node8Of R D o b ov b7 w).sites b9) :=
    node9_of_complete R D o _ hc b9
  rw [htr] at hall9 ⊢
  exact node10Prepare_ready _ _ _ hall9 hr

theorem node10Run_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts) :
    node10Run R D o b ov b7 w b9 =
      .table (.ready (node9Run R D o b ov b7 w b9) (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (node9Run R D o b ov b7 w b9).receipts)
        (nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)
        (visTable R ov (nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)).1
        (visTable R ov (nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts)).2 :=
  node10_ready R D ov _ _ _ _ (node10Prepare_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9)

/-- **The table's domain is exactly dom(N_{i+2})** = `NDomain σ₀ (i+2)`. -/
theorem node10_domain_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts) (u : Cell) :
    u ∈ (node10Run R D o b ov b7 w b9).domain ↔ NDomain σ₀ (i + 2) u := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  rw [node10Run_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9]
  show u ∈ nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b)) (node9Run R D o b ov b7 w b9).receipts ↔ _
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at hall9 ⊢
  exact nDomainList_iff hR hb hD o ho b hall _ (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9 u

/-- **Every table entry is the actual T_{i+2} visited flag** of its cell. -/
theorem node10_entry_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (u : Cell) (v : Bool)
    (h : (u, v) ∈ (node10Run R D o b ov b7 w b9).tbl) :
    v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u := by
  unfold node10Run at h
  rw [node10_tbl_eq] at h
  exact visTable_entry_correct hR hb ov hov _ u v h

/-- **The lookup returns the T_{i+2} visited flag on dom(N_{i+2})** … -/
theorem node10_lookup_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (u : Cell) (hu : NDomain σ₀ (i + 2) u) :
    tableLookup (node10Run R D o b ov b7 w b9).tbl u = some ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) := by
  unfold node10Run
  rw [node10_tbl_eq]
  exact tableLookup_correct hR hb ov hov _ u
    ((node10_domain_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 u).mpr hu)

/-- … **and nothing outside it**: no full-field recovery. -/
theorem node10_lookup_none_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (u : Cell) (hu : ¬ NDomain σ₀ (i + 2) u) : tableLookup (node10Run R D o b ov b7 w b9).tbl u = none := by
  unfold node10Run
  rw [node10_tbl_eq]
  exact tableLookup_none R ov _ u
    (fun h => hu ((node10_domain_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 u).mp h))

/-- **Conditional completion without a new budget**: sufficient node-(9) budgets exist, and with them node (10)
is ready with the exact domain. -/
theorem exists_node10_ready (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ b9 : Fin (node9Sites R D o b ov b7 w).length → Nat,
      (node10Run R D o b ov b7 w b9).prep.isReady = true ∧
        ∀ u, u ∈ (node10Run R D o b ov b7 w b9).domain ↔ NDomain σ₀ (i + 2) u := by
  obtain ⟨b9, hall9⟩ := exists_sufficient_budgets9 hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  refine ⟨b9, ?_, node10_domain_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9⟩
  rw [node10Run_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9]
  rfl

end Actual

end TurmiteLean.Parity
