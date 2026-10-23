import TurmiteLean.Parity.FossilCoverage
import TurmiteLean.Parity.Node8Pipeline

/-!
# Node (9) on the actual node-(8) output: branches, provenance, soundness, completeness, accounting, determinism

* **The consumed upstream output.** `node9 R D o out b9` consumes a node-(8) output `out`: only a COMPLETE
  output begins fossil tracing — its canonical site list `out.sites` is traced, with budgets by position
  `b9 : Fin out.sites.length → Nat`, through the T_{i+3} lookup over the output's own captured bundle
  `out.bundle` (the ready preparation's bundle, retained through the source result); every other branch
  (failed, malformed, incomplete) is propagated as `skipped` with no new question (`node9_of_complete`,
  `node9_of_not_complete`, `node9_transcript_skipped`). The source output is retained (`node9_src`), so the
  captured geometry, receipts, cache and accounting of nodes (5)–(8) travel with the result.
* **The public composition** `node9Run R D o b ov b7 w b9 := node9 R D o (node8 (node7Run R D o b ov b7 w)) b9`
  consumes the output actually produced by node (8) on node (7)'s run; `node9Sites` is its site list and the
  budgets are indexed by it. Alignment of sites, budgets and receipts by position, the empty family included
  (`node9_receipts_length`, `node9_receipts_sites`, `node9_receipts_nil_of_no_sites`, `foldFossils_getElem`).
* **Provenance of the payload** is derived, never read off a constructor tag: at an actual return the upstream
  output is complete exactly when the node-(8) readiness check holds on the pipeline's own replay and parity
  (`node9_traced_iff_actual`); whenever it is complete its site list IS `canonicalSites` of that replay and
  parity (`node9Sites_of_complete`) and its bundle IS the bundle of the reviewed node-(5)/(6) execution
  (`node9Bundle_actual`), so the receipts are the fold over the canonical sites with the transported budgets
  (`node9_receipts_of_complete`, `node9_receipts_actual`).
* **Soundness without node-(9) budgets** (the upstream site-selection hypotheses inherited from node (7) —
  odd return, reflection invariance, correct visitedness oracle, representative-label correctness — plus
  realisation, block alignment, presentation, correct rotor oracle, completed companion fold): every recorded
  arc of every receipt, exhausted receipts included, lies on a lap-(i+3) companion (`node9_allArcs_sound`).
* **Completeness**: with the node-(7) adequate-budget premise (the upstream site list is complete) and every
  node-(9) trace closed, the completed aggregate is exactly `arcsOf (tiling (lapIter (i+3) σ₀)) (OnCompanion
  (lapIter (i+3) σ₀))` — Φ_{i+2} — on every arc (`node9_completedArcs_iff`), also against the actual walker
  state at T_{i+3} (`node9_completedArcs_iff_walker`); sufficient node-(9) budgets exist
  (`exists_sufficient_budgets9`). Nothing is claimed of an exhausted or skipped aggregate.
* **Accounting.** The node-(9) transcript is read from the receipts actually produced (`Node9Output.transcript`,
  `node9_transcript_mem`: exhausted receipts retain every question asked), lawful and bounded
  (`node9_transcript_rotorOutside`, `node9_transcript_length`); `node9Executed` extends the node-(7) executed
  transcript by the node-(9) questions (nothing on a skip, `node9Executed_skipped`); the upstream phases
  `node7PrepFootprint` and `node7Executed` keep their identities, and `node9Chronological` exposes the
  chronological order — node-(6) questions, schedule preparation (bookkeeping inputs 0), the completed parity
  fold (external residual answers, the decoded compressed coordinates), node-(9) questions
  (`node9Chronological_inputs`) — with lawful access and a bound (`node9Chronological_lawful`,
  `node9Chronological_length`).
* **Determinism** is derived in order: equal upstream outputs from the reviewed node-(8) determinism with its
  preparation-footprint agreement and index/vector transport (`node9_upstream_det`), hence equal site lists
  and bundles (`node9_sites_det`, `node9_bundle_det`), the node-(9) budgets transported (`transportSites`),
  then equal lookups, receipts, outcome and transcripts from agreement on the node-(9) questions
  (`node9_det_of`, `node9_det`). No memoisation, mirror caching or query-saving claim is made.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The consumed upstream output -/

/-- The captured bundle of a preparation: the ready preparation's; none otherwise. -/
def Node7Prep.bundle : Node7Prep → List StoredArc
  | .ready l _ _ _ => l
  | .prefixIncomplete _ => []
  | .companionIncomplete _ => []
  | .replayIncomplete _ _ _ => []

/-- The captured bundle carried by a node-(7) result. -/
def Node7Result.bundle : Node7Result → List StoredArc
  | .failed prep => prep.bundle
  | .processed prep _ _ => prep.bundle

/-- The captured bundle of a node-(8) output, through its retained source. -/
def Node8Output.bundle (out : Node8Output) : List StoredArc := out.src.bundle

/-- The site list node (9) consumes: the complete data's canonical sites; none on any other branch. -/
def Node8Output.sites : Node8Output → List (Cell × Side)
  | .complete _ data => data.sites
  | .failed _ => []
  | .malformed _ => []
  | .incomplete _ _ => []

def Node8Output.isComplete : Node8Output → Bool
  | .complete _ _ => true
  | .failed _ => false
  | .malformed _ => false
  | .incomplete _ _ => false

theorem Node8Output.isComplete_iff (out : Node8Output) :
    out.isComplete = true ↔ ∃ src data, out = .complete src data := by
  cases out with
  | complete src data => exact ⟨fun _ => ⟨src, data, rfl⟩, fun _ => rfl⟩
  | failed prep => exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
  | malformed src => exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
  | incomplete src data => exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩

/-- A non-complete output carries no site. -/
theorem Node8Output.sites_of_not_complete (out : Node8Output) (h : out.isComplete = false) : out.sites = [] := by
  cases out with
  | complete src data => cases h
  | failed prep => rfl
  | malformed src => rfl
  | incomplete src data => rfl

/-! ## The node-(9) output -/

inductive Node9Output where
  /-- The upstream output is not complete: nothing traced, no new question. -/
  | skipped (src : Node8Output)
  /-- Fossil tracing from the complete upstream data: one receipt per canonical site. -/
  | traced (src : Node8Output) (receipts : List SiteReceipt)

/-- The upstream output, retained on every branch. -/
def Node9Output.src : Node9Output → Node8Output
  | .skipped src => src
  | .traced src _ => src

/-- The receipts actually produced: none on a skip. -/
def Node9Output.receipts : Node9Output → List SiteReceipt
  | .skipped _ => []
  | .traced _ rs => rs

/-- The new questions of node (9): those of the receipts actually produced, in order. -/
def Node9Output.transcript (out : Node9Output) : List Query := SiteReceipt.combined out.receipts

/-- **Node (9)**: trace the canonical sites of a COMPLETE upstream output through the T_{i+3} lookup over its
captured bundle, with budgets by position; propagate every other branch without a question. -/
noncomputable def node9 (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (out : Node8Output) (b9 : Fin out.sites.length → Nat) : Node9Output :=
  if out.isComplete then .traced out (foldFossils R D out.bundle o out.sites b9) else .skipped out

section Branches
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor) (out : Node8Output)

theorem node9_of_complete (h : out.isComplete = true) (b9 : Fin out.sites.length → Nat) :
    node9 R D o out b9 = .traced out (foldFossils R D out.bundle o out.sites b9) := by
  simp only [node9, h, ↓reduceIte]

theorem node9_of_not_complete (h : out.isComplete = false) (b9 : Fin out.sites.length → Nat) :
    node9 R D o out b9 = .skipped out := by
  simp only [node9, h, Bool.false_eq_true, ↓reduceIte]

/-- **The upstream output is retained on every branch.** -/
theorem node9_src (b9 : Fin out.sites.length → Nat) : (node9 R D o out b9).src = out := by
  cases h : out.isComplete
  · rw [node9_of_not_complete R D o out h b9]
    rfl
  · rw [node9_of_complete R D o out h b9]
    rfl

theorem node9_receipts_skipped (h : out.isComplete = false) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).receipts = [] := by
  rw [node9_of_not_complete R D o out h b9]
  rfl

theorem node9_receipts_complete (h : out.isComplete = true) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).receipts = foldFossils R D out.bundle o out.sites b9 := by
  rw [node9_of_complete R D o out h b9]
  rfl

/-- **A skipped branch asks nothing.** -/
theorem node9_transcript_skipped (h : out.isComplete = false) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).transcript = [] := by
  unfold Node9Output.transcript
  rw [node9_receipts_skipped R D o out h b9]
  rfl

theorem node9_transcript_complete (h : out.isComplete = true) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).transcript = SiteReceipt.combined (foldFossils R D out.bundle o out.sites b9) := by
  unfold Node9Output.transcript
  rw [node9_receipts_complete R D o out h b9]

/-- **Alignment**: one receipt per site, in order; the empty family gives no receipt. -/
theorem node9_receipts_length (h : out.isComplete = true) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).receipts.length = out.sites.length := by
  rw [node9_receipts_complete R D o out h b9, foldFossils_length]

theorem node9_receipts_sites (h : out.isComplete = true) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).receipts.map (fun rc => rc.site) = out.sites := by
  rw [node9_receipts_complete R D o out h b9, foldFossils_sites]

theorem node9_receipts_nil_of_no_sites (h : out.sites = []) (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).receipts = [] := by
  cases hc : out.isComplete
  · rw [node9_receipts_skipped R D o out hc b9]
  · rw [node9_receipts_complete R D o out hc b9]
    exact List.eq_nil_of_length_eq_zero (by rw [foldFossils_length, h, List.length_nil])

/-- Every receipt is the execution itself: the trace of its site's representative with its budget, through
the lookup over the output's bundle. -/
theorem node9_receipts_mem (b9 : Fin out.sites.length → Nat) (rc : SiteReceipt) (hrc : rc ∈ (node9 R D o out b9).receipts) :
    rc.start = ⟨rc.site.1, rc.site.2⟩ ∧ rc.result = traceFossil R D out.bundle o rc.start rc.fuel ∧ rc.site ∈ out.sites := by
  cases hc : out.isComplete
  · rw [node9_receipts_skipped R D o out hc b9] at hrc
    cases hrc
  · rw [node9_receipts_complete R D o out hc b9] at hrc
    exact foldFossils_mem R D out.bundle o out.sites b9 rc hrc

/-- **Exhausted receipts retain every question asked**: a question is in the node-(9) transcript iff some
receipt actually produced asked it. -/
theorem node9_transcript_mem (b9 : Fin out.sites.length → Nat) (q : Query) :
    q ∈ (node9 R D o out b9).transcript ↔ ∃ rc ∈ (node9 R D o out b9).receipts, q ∈ rc.result.transcript :=
  SiteReceipt.mem_combined _ q

/-- **Lawful access**: every node-(9) question is a rotor question outside the original material. -/
theorem node9_transcript_rotorOutside (b9 : Fin out.sites.length → Nat) :
    ∀ q ∈ (node9 R D o out b9).transcript, q.RotorOutside R := by
  cases hc : out.isComplete
  · rw [node9_transcript_skipped R D o out hc b9]
    intro q hq
    cases hq
  · rw [node9_transcript_complete R D o out hc b9]
    exact foldFossils_rotorOutside R D out.bundle o out.sites b9

theorem node9_transcript_lawful (b9 : Fin out.sites.length → Nat) : ∀ q ∈ (node9 R D o out b9).transcript, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (node9_transcript_rotorOutside R D o out b9 q hq)

/-- **Event bound** (events, not distinct cells or components): the budgets plus one normalisation event per
site; zero on a skip. -/
theorem node9_transcript_length (b9 : Fin out.sites.length → Nat) :
    (node9 R D o out b9).transcript.length ≤ budgetTotal out.sites b9 := by
  cases hc : out.isComplete
  · rw [node9_transcript_skipped R D o out hc b9]
    exact Nat.zero_le _
  · rw [node9_transcript_complete R D o out hc b9]
    exact foldFossils_combined_length R D out.bundle o out.sites b9

/-- Distinct queried cells are at most the query events: the two counts are different. -/
theorem node9_queriedCells_le (b9 : Fin out.sites.length → Nat) :
    (dedup (queriedCells (node9 R D o out b9).transcript)).length ≤ (node9 R D o out b9).transcript.length :=
  queriedCells_dedup_le _

/-- Recorded tiles at overlapping cells agree, within one receipt or across receipts. -/
theorem node9_tiles_agree (b9 : Fin out.sites.length → Nat) (rc rc' : SiteReceipt)
    (hrc : rc ∈ (node9 R D o out b9).receipts) (hrc' : rc' ∈ (node9 R D o out b9).receipts) (v v' : Visit)
    (hv : v ∈ rc.result.path) (hv' : v' ∈ rc'.result.path) (hcell : v.state.cell = v'.state.cell) : v.tile = v'.tile := by
  cases hc : out.isComplete
  · rw [node9_receipts_skipped R D o out hc b9] at hrc
    cases hrc
  · rw [node9_receipts_complete R D o out hc b9] at hrc hrc'
    exact foldFossils_tiles_agree R D out.bundle o out.sites b9 rc rc' hrc hrc' v v' hv hv' hcell

end Branches

/-! ## Determinism of the transformation for equal upstream outputs -/

/-- Transport of the budgets along an equality of upstream outputs. -/
theorem node9_congr (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (out out' : Node8Output) (hout : out' = out) (b9 : Fin out.sites.length → Nat) :
    node9 R D o out' (transportSites (congrArg Node8Output.sites hout) b9) = node9 R D o out b9 := by
  subst hout
  rfl

/-- For one upstream output, agreement on the node-(9) questions actually asked gives the same node-(9)
output: equal lookups, receipts, outcome and transcript. -/
theorem node9_det_same (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (out : Node8Output) (b9 : Fin out.sites.length → Nat)
    (h9 : ∀ q ∈ (node9 R D o out b9).transcript, q.AgreesRotor R o') : node9 R D o' out b9 = node9 R D o out b9 := by
  cases hc : out.isComplete
  · rw [node9_of_not_complete R D o out hc, node9_of_not_complete R D o' out hc]
  · rw [node9_transcript_complete R D o out hc b9] at h9
    rw [node9_of_complete R D o out hc, node9_of_complete R D o' out hc,
      foldFossils_det R D out.bundle o o' out.sites b9 h9]

/-- Equal upstream outputs and agreement on the node-(9) questions give the same node-(9) output, the budgets
transported along the (derived) site-list equality. -/
theorem node9_det_of (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (out out' : Node8Output) (hout : out' = out) (b9 : Fin out.sites.length → Nat)
    (h9 : ∀ q ∈ (node9 R D o out b9).transcript, q.AgreesRotor R o') :
    node9 R D o' out' (transportSites (congrArg Node8Output.sites hout) b9) = node9 R D o out b9 :=
  (node9_congr R D o' out out' hout b9).trans (node9_det_same R D o o' out b9 h9)

/-! ## The public composition -/

section Composition
variable (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)

/-- The upstream output actually produced: node (8) on node (7)'s run. -/
noncomputable def node8Of : Node8Output := node8 (node7Run R D o b ov b7 w)

/-- The site list node (9) consumes. -/
noncomputable def node9Sites : List (Cell × Side) := (node8Of R D o b ov b7 w).sites

/-- **The public node-(9) run**, with budgets by position in the consumed site list. -/
noncomputable def node9Run (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) : Node9Output :=
  node9 R D o (node8Of R D o b ov b7 w) b9

/-- The executed transcript through node (9): the node-(7) executed transcript (node (6) and the completed
parity fold) followed by the node-(9) questions actually asked. -/
noncomputable def node9Executed (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) : List Event :=
  node7Executed R D o b ov b7 w ++ (node9Run R D o b ov b7 w b9).transcript.map Event.query

/-- The chronological transcript: the node-(6) questions, the schedule preparation (bookkeeping inputs), the
completed parity fold (external residual answers), the node-(9) questions. An accounting view that keeps the
phases' identities (`node7PrepFootprint`, `node7Executed`); `node7TotalFootprint` is NOT chronological. -/
noncomputable def node9Chronological (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) : List Event :=
  (node6Q R D o b).2.map Event.query ++ node7PrepFootprint R D o b ov b7 ++ (node7Run R D o b ov b7 w).events ++
    (node9Run R D o b ov b7 w b9).transcript.map Event.query

theorem node9Run_src (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    (node9Run R D o b ov b7 w b9).src = node8Of R D o b ov b7 w :=
  node9_src R D o _ b9

/-- A skipped run adds no event: its executed transcript is the node-(7) one. -/
theorem node9Executed_skipped (h : (node8Of R D o b ov b7 w).isComplete = false)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    node9Executed R D o b ov b7 w b9 = node7Executed R D o b ov b7 w := by
  unfold node9Executed node9Run
  rw [node9_transcript_skipped R D o _ h b9, List.map_nil, List.append_nil]

/-- **Lawful access of the composed accounting**: every executed event keeps the original oracle domains. -/
theorem node9Executed_lawful (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    ∀ ev ∈ node9Executed R D o b ov b7 w b9, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact node7Executed_lawful R D o b ov b7 w ev h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact node9_transcript_lawful R D o _ b9 q hq

/-- **Bound of the composed accounting**: the node-(7) bound plus the node-(9) budgets. -/
theorem node9Executed_length (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    (node9Executed R D o b ov b7 w b9).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + budgetTotal (node9Sites R D o b ov b7 w) b9 := by
  unfold node9Executed node9Run node9Sites
  rw [List.length_append, List.length_map]
  have h1 := node7Executed_length R D o b ov b7 w
  have h2 := node9_transcript_length R D o (node8Of R D o b ov b7 w) b9
  omega

theorem node9Chronological_lawful (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    ∀ ev ∈ node9Chronological R D o b ov b7 w b9, ev.Lawful R := by
  intro ev hev
  unfold node9Chronological at hev
  rcases List.mem_append.mp hev with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact node6Executed_lawful R D o b q hq
      · exact foldDX_lawful R o ov dummyAnswer (node7Items R D o b b7) CurveCache.empty ev h
    · cases hr : node7Run R D o b ov b7 w with
      | failed _ =>
        rw [hr] at h
        cases h
      | processed prep fold par =>
        rw [hr] at h
        obtain ⟨l, rs, r, ctxs, _, _, rfl, _⟩ := node7Run_processed_shape R D o b ov b7 w prep fold par hr
        exact foldDX_lawful R o ov _ (node7Items R D o b b7) CurveCache.empty ev h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact node9_transcript_lawful R D o _ b9 q hq

theorem node9Chronological_length (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    (node9Chronological R D o b ov b7 w b9).length ≤
      budgetTotal (siteListOf R D) b + eventBudgetX (node7Items R D o b b7) + eventBudgetX (node7Items R D o b b7) +
        budgetTotal (node9Sites R D o b ov b7 w) b9 := by
  unfold node9Chronological node9Run node9Sites
  rw [List.length_append, List.length_append, List.length_append, List.length_map, List.length_map]
  have h1 : (node6Q R D o b).2.length ≤ budgetTotal (siteListOf R D) b := node6Executed_length R D o b
  have h2 : (node7PrepFootprint R D o b ov b7).length ≤ eventBudgetX (node7Items R D o b b7) :=
    foldDX_events_length R o ov dummyAnswer (node7Items R D o b b7) CurveCache.empty
  have h3 : (node7Run R D o b ov b7 w).events.length ≤ eventBudgetX (node7Items R D o b b7) := by
    cases hr : node7Run R D o b ov b7 w with
    | failed _ => exact Nat.zero_le _
    | processed prep fold par =>
      obtain ⟨l, rs, r, ctxs, _, _, rfl, _⟩ := node7Run_processed_shape R D o b ov b7 w prep fold par hr
      exact foldDX_events_length R o ov
        (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w))
        (node7Items R D o b b7) CurveCache.empty
  have h4 := node9_transcript_length R D o (node8Of R D o b ov b7 w) b9
  omega

/-- **The inputs of the chronological transcript**: a preparation input is a bookkeeping zero, a fold input is
the decoded compressed coordinate at its request; the node-(6) and node-(9) parts carry no input. -/
theorem node9Chronological_inputs (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ node9Chronological R D o b ov b7 w b9) :
    (Event.input req v ∈ node7PrepFootprint R D o b ov b7 ∧ v = 0) ∨
      (Event.input req v ∈ (node7Run R D o b ov b7 w).events ∧
        v = decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w) req) := by
  unfold node9Chronological at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨q, _, hq⟩ := List.mem_map.mp h
        cases hq
      · exact Or.inl ⟨h, node7PrepFootprint_inputs R D o b ov b7 req v h⟩
    · right
      refine ⟨h, ?_⟩
      cases hr : node7Run R D o b ov b7 w with
      | failed _ =>
        rw [hr] at h
        cases h
      | processed prep fold par =>
        rw [hr] at h
        obtain ⟨l, rs, r, ctxs, _, _, rfl, _⟩ := node7Run_processed_shape R D o b ov b7 w prep fold par hr
        exact foldDX_input_value R o ov _ (node7Items R D o b b7) CurveCache.empty req v h
  · obtain ⟨q, _, hq⟩ := List.mem_map.mp h
    cases hq

end Composition

/-! ## Determinism, derived in order -/

section Determinism
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)))
include hfold

/-- **Equal upstream outputs** from the reviewed node-(8) determinism. -/
theorem node9_upstream_det :
    node8Of R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w) = node8Of R D o b ov b7 w :=
  node8_det R D o o' b ov ov' h b7 hprep w hfold

/-- **Equal site lists.** -/
theorem node9_sites_det :
    node9Sites R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w) = node9Sites R D o b ov b7 w :=
  congrArg Node8Output.sites (node9_upstream_det R D o o' b ov ov' h b7 hprep w hfold)

/-- **Equal bundles.** -/
theorem node9_bundle_det :
    (node8Of R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)).bundle = (node8Of R D o b ov b7 w).bundle :=
  congrArg Node8Output.bundle (node9_upstream_det R D o o' b ov ov' h b7 hprep w hfold)

/-- **Pipeline determinism**: with the node-(9) budgets transported along the derived site-list equality and
the second oracle agreeing on the node-(9) questions actually asked, the same node-(9) output, the same
node-(9) transcript and the same executed transcript. -/
theorem node9_det (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o') :
    node9Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node9Run R D o b ov b7 w b9 ∧
    (node9Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)).transcript =
      (node9Run R D o b ov b7 w b9).transcript ∧
    node9Executed R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node9Executed R D o b ov b7 w b9 := by
  have hrun : node9Run R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
      (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
      (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9) = node9Run R D o b ov b7 w b9 :=
    node9_det_of R D o o' _ _ (node9_upstream_det R D o o' b ov ov' h b7 hprep w hfold) b9 h9
  refine ⟨hrun, by rw [hrun], ?_⟩
  unfold node9Executed
  rw [hrun, (node7_det R D o o' b ov ov' h b7 hprep w hfold).2]

end Determinism

/-! ## At an actual return: provenance of the payload, soundness and completeness -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- The upstream output is complete exactly when the node-(8) readiness check holds on the pipeline's own
replay and parity: a constructor tag certifies nothing by itself. -/
theorem node9_traced_iff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) :
    (node8Of R D o b ov b7 w).isComplete = true ↔
      readiness8 (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (compressedFold R o ov (node7Items R D o b b7) w).1) = true := by
  unfold node8Of
  rw [node8_actual_shape hR hb hD o ho b hall ov b7 w]
  cases hr : readiness8 (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Node8Output.isComplete]
  · simp only [↓reduceIte, Node8Output.isComplete]

/-- **Provenance of the site list**: whenever the upstream output is complete at an actual return, its sites
are the canonical sites of the pipeline's own replay and parity. -/
theorem node9Sites_of_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hc : (node8Of R D o b ov b7 w).isComplete = true) :
    node9Sites R D o b ov b7 w =
      canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (compressedFold R o ov (node7Items R D o b b7) w).1) := by
  have hr := (node9_traced_iff_actual hR hb hD o ho b hall ov b7 w).mp hc
  unfold node9Sites node8Of
  rw [node8_actual_shape hR hb hD o ho b hall ov b7 w]
  simp only [hr, ↓reduceIte]
  rfl

/-- **Provenance of the bundle**: at an actual return the consumed output's bundle is the bundle of the
reviewed node-(5)/(6) execution (no completeness of the upstream output is needed). -/
theorem node9Bundle_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity) :
    (node8Of R D o b ov b7 w).bundle = gamma3Bundle R D (foldSites R o (siteListOf R D) b) := by
  unfold node8Of Node8Output.bundle
  rw [node8_src, node7Run_actual hR hb hD o ho b hall ov b7 w, node7Prepare_actual hR hb hD o ho b hall]
  rfl

/-- **The receipts actually produced**, whenever the upstream output is complete: the fold over the canonical
sites with the lookup over the reviewed bundle, the budgets transported along the derived site-list equality. -/
theorem node9_receipts_of_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hc : (node8Of R D o b ov b7 w).isComplete = true) (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) :
    (node9Run R D o b ov b7 w b9).receipts =
      foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o
        (canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
          (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
            (compressedFold R o ov (node7Items R D o b b7) w).1))
        (transportSites (node9Sites_of_complete hR hb hD o ho b hall ov b7 w hc).symm b9) := by
  unfold node9Run
  rw [node9_receipts_complete R D o _ hc b9]
  exact (foldFossils_congr R D o (node9Bundle_actual hR hb hD o ho b hall ov b7 w).symm
    (node9Sites_of_complete hR hb hD o ho b hall ov b7 w hc).symm b9).symm

/-- The site hypotheses of `FossilCoverage.lean`, discharged from the reviewed node-(8) results: soundness
of the canonical sites needs the node-(7) site-selection hypotheses. -/
theorem canonicalSites_sitesSound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w) :
    SitesSound σ₀ (i + 3) (canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)) := by
  intro x u hxu
  obtain ⟨hs, hent, _⟩ := canonicalSites_sound hR hb hi hρ hD o ho ov hov b hall b7 w hw x u hxu
  exact ⟨hs, hent⟩

/-- Completeness of the canonical sites needs the node-(7) adequate-budget premise as well. -/
theorem canonicalSites_sitesComplete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    SitesComplete σ₀ (i + 3) (canonicalSites (replayGamma3 R D (foldSites R o (siteListOf R D) b))
      (assembledParity3 R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (compressedFold R o ov (node7Items R D o b b7) w).1)) :=
  fun x u' hx => canonicalSites_complete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget x u' hx

/-- With the node-(7) adequate-budget premise the upstream output is complete, so node (9) traces. -/
theorem node9_complete_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    (node8Of R D o b ov b7 w).isComplete = true :=
  (node9_traced_iff_actual hR hb hD o ho b hall ov b7 w).mpr
    (readiness8_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget)

/-- **Soundness of every recorded fossil arc of the run** — exhausted receipts included, no node-(9) budget
assumed: under the upstream site-selection hypotheses every recorded arc lies on a lap-(i+3) companion. -/
theorem node9_allArcs_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (a : StoredArc)
    (ha : a ∈ allArcs (node9Run R D o b ov b7 w b9).receipts) :
    arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a := by
  cases hc : (node8Of R D o b ov b7 w).isComplete
  · unfold node9Run at ha
    rw [node9_receipts_skipped R D o _ hc b9] at ha
    obtain ⟨rc, hrc, _⟩ := (mem_allArcs _ a).mp ha
    cases hrc
  · rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at ha
    exact allArcs3_sound hR hb hD o ho b _ (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw) _ a ha

/-- **The aggregate of the run is exactly Φ_{i+2}** when the upstream site list is complete (the node-(7)
adequate-budget premise) and every node-(9) trace closes. -/
theorem node9_completedArcs_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (a : StoredArc) :
    a ∈ completedArcs (node9Run R D o b ov b7 w b9).receipts ↔
      arcsOf (tiling (lapIter (i + 3) σ₀)) (OnCompanion (lapIter (i + 3) σ₀)) a := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc b9] at hall9 ⊢
  exact completedArcs3_iff hR hb hD o ho b _ (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
    (canonicalSites_sitesComplete hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget) _ hall9 a

/-- The same against the actual walker state at T_{i+3}. -/
theorem node9_completedArcs_iff_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (a : StoredArc) :
    a ∈ completedArcs (node9Run R D o b ov b7 w b9).receipts ↔
      arcsOf (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols)
        (OnCompanion (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 3))).symbols) a := by
  rw [W_returnTime_symbols σ₀ hb (i + 3)]
  exact node9_completedArcs_iff hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 a

/-- **Sufficient node-(9) budgets exist** for the finite canonical site family (an existence statement, not a
selection rule). -/
theorem exists_sufficient_budgets9 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ b9 : Fin (node9Sites R D o b ov b7 w).length → Nat, AllClosed (node9Run R D o b ov b7 w b9).receipts := by
  have hc := node9_complete_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget
  obtain ⟨b9c, hall9⟩ := exists_sufficient_budgets3 hR hb hD o ho b _
    (canonicalSites_sitesSound hR hb hi hρ hD o ho ov hov b hall b7 w hw)
  refine ⟨transportSites (node9Sites_of_complete hR hb hD o ho b hall ov b7 w hc) b9c, ?_⟩
  rw [node9_receipts_of_complete hR hb hD o ho b hall ov b7 w hc]
  exact hall9

end Actual

end TurmiteLean.Parity
