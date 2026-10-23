import TurmiteLean.Parity.AdaptedCompletion

/-!
# The completed D-aware finite fold at the new record with the re-entry adapters: receipts, cache threading,
ordered underlying accounting, bounds and whole-fold determinism

`adaptedFoldDX R o ov R′ a items c := foldDX R′ (rotorAdapter R o R′) (visAdapter R ov R′) a items c`: the
reviewed completed D-aware fold, INSTANTIATED at the new record with the adapters — no operational definition
and no theorem statement of the fold is changed; wrappers and supporting proofs only. The supplied (context,
budget) list is processed in order, duplicates included, each augmented cache threaded into the next step
(`adaptedFoldDX_cons`, `adaptedFoldDX_repeat`: a repeated context is traced again from the cache the first
occurrence left, never restarted from the initial or the empty cache); `adaptedFoldDXFromEmpty` is the
empty-cache entry point. No operational definition takes a start, a return index, actual history, a semantic
tiling or a correctness certificate.

* **Exact projection to the reviewed fold**: receipts aligned with the supplied list (`adaptedReceipts_align`),
  each receipt the execution at its ACTUAL incoming cache (`adaptedReceipt_exec`), its raw result the adapted
  trace and its logical transcript the adapted instrumented transcript at that cache (`adaptedReceipt_raw`,
  `adaptedReceipt_path`, `adaptedReceipt_input`), the threading (`adaptedReceipts_threaded`), the final cache
  and the ordered combined logical events (`adaptedTranscript_combined`).
* **Ordered underlying accounting.** `receiptUnderlying` translates a receipt's CAPTURED logical transcript and
  keeps its captured input (`receiptUnderlying_eq_translate`); `adaptedFoldUnderlying` is the translation of the
  fold's captured combined logical events. It is proved to be BOTH the per-receipt concatenation of the
  captured receipts' translations (`adaptedFoldUnderlying_receipts`, through the general
  `underlyingEvents_append`/`underlyingEvents_combined`) AND the concatenation of the individual adapted
  completion footprints at their actual incoming caches (`adaptedFoldUnderlying_cons`,
  `adaptedFoldUnderlying_flatMap`, through `receiptUnderlying_exec`) — nothing is re-executed to reconstruct
  it. Logical-answer provenance holds for every receipt from its execution (`adaptedReceipt_answers`). Parity
  inputs are preserved with their values and positions (`underlyingEvents_inputs`, `receiptUnderlying_inputs`),
  and the external-input sequence is exactly the reviewed fold's request/input sequence
  (`adaptedFoldUnderlying_input_sequence`). Exhausted receipts retain their questions and the fold continues
  as the reviewed fold does (`adaptedFold_exhaustion_explicit`, `adaptedReceipt_exhausted_underlying`).
* **Domains and bounds**: every underlying rotor question outside ORIGINAL `R.Material`, every underlying
  visitedness question outside ORIGINAL `R.erase.NDom` (`adaptedFoldUnderlying_lawful`); the underlying count
  is at most the logical count (`adaptedFoldUnderlying_length`), hence within the reviewed fold bound
  (`adaptedFoldUnderlying_bound`); the empty list and repeated contexts are explicit; events are counted, not
  cells — no memoisation or savings claim.
* **Whole-fold footprint determinism** (`adaptedFoldDX_det`), derived in order: agreement on the FIRST fold's
  underlying query/input events gives, at the first step, agreement at its logical queries, hence an equal
  completed result and equal underlying events and the same cache for the next step
  (`adaptedFold_step_det`), hence the corresponding tail execution, hence equal receipts, requests, final
  cache, logical events and underlying events (`adaptedFoldUnderlying_det` and the corollaries). No equality
  of successive caches or adaptive request lists is assumed; the answer function must agree only on the parity
  inputs actually emitted. For an authentic handed state, equal upstream assembly outputs are derived FIRST
  from the reviewed `assemble_det`, then the adapted-fold theorem applies to the equal state and payload
  (`handoff_adaptedFoldDX_det`).

General lemmas added for these equalities: `underlyingEvents_append`, `underlyingEvents_length_le`,
`underlyingEvents_inputs`, and the translation's determinism `underlyingOf_det`, `underlyingList_det`,
`underlyingEvents_det`.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## General lemmas on the translation -/

section General
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- The translation distributes over append (order preserved). -/
theorem underlyingEvents_append (l₁ l₂ : List Event) (h : ∀ ev ∈ l₁ ++ l₂, ev.Lawful R') :
    underlyingEvents R o ov R' (l₁ ++ l₂) h =
      underlyingEvents R o ov R' l₁ (fun ev hev => h ev (List.mem_append.mpr (Or.inl hev))) ++
        underlyingEvents R o ov R' l₂ (fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))) := by
  induction l₁ with
  | nil => rfl
  | cons e l₁ ih =>
    cases e with
    | query q =>
      show (underlyingOf R o ov R' q _).map Event.query ++ underlyingEvents R o ov R' (l₁ ++ l₂) _ =
        ((underlyingOf R o ov R' q _).map Event.query ++ underlyingEvents R o ov R' l₁ _) ++ underlyingEvents R o ov R' l₂ _
      rw [ih, List.append_assoc]
    | input req v =>
      show Event.input req v :: underlyingEvents R o ov R' (l₁ ++ l₂) _ =
        (Event.input req v :: underlyingEvents R o ov R' l₁ _) ++ underlyingEvents R o ov R' l₂ _
      rw [ih]
      rfl

theorem underlyingEvents_of_eq_append (evs l₁ l₂ : List Event) (e : evs = l₁ ++ l₂) (h : ∀ ev ∈ evs, ev.Lawful R')
    (h₁ : ∀ ev ∈ l₁, ev.Lawful R') (h₂ : ∀ ev ∈ l₂, ev.Lawful R') :
    underlyingEvents R o ov R' evs h = underlyingEvents R o ov R' l₁ h₁ ++ underlyingEvents R o ov R' l₂ h₂ := by
  subst e
  exact underlyingEvents_append R o ov R' l₁ l₂ h

/-- The underlying event count is at most the logical event count. -/
theorem underlyingEvents_length_le (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    (underlyingEvents R o ov R' evs h).length ≤ evs.length := by
  induction evs with
  | nil => exact Nat.le_refl 0
  | cons e evs ih =>
    cases e with
    | query q =>
      rw [underlyingEvents_query, List.length_append, List.length_map, List.length_cons]
      have h1 := underlyingOf_length R o ov R' q (h _ (List.mem_cons_self ..))
      have h2 := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
      omega
    | input req v =>
      rw [underlyingEvents_input, List.length_cons, List.length_cons]
      have h2 := ih (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
      omega

/-- The parity inputs of an event list, in order (questions dropped). -/
def eventInputs : List Event → List (ParityRequest × Parity)
  | [] => []
  | .query _ :: evs => eventInputs evs
  | .input req v :: evs => (req, v) :: eventInputs evs

theorem eventInputs_nil : eventInputs [] = [] := rfl
theorem eventInputs_query (q : Query) (evs : List Event) : eventInputs (.query q :: evs) = eventInputs evs := rfl
theorem eventInputs_input (req : ParityRequest) (v : Parity) (evs : List Event) :
    eventInputs (.input req v :: evs) = (req, v) :: eventInputs evs := rfl

theorem eventInputs_append (l₁ l₂ : List Event) : eventInputs (l₁ ++ l₂) = eventInputs l₁ ++ eventInputs l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e l₁ ih =>
    cases e with
    | query q =>
      show eventInputs (l₁ ++ l₂) = eventInputs l₁ ++ _
      exact ih
    | input req v =>
      show (req, v) :: eventInputs (l₁ ++ l₂) = ((req, v) :: eventInputs l₁) ++ _
      rw [ih]
      rfl

theorem eventInputs_map_query (qs : List Query) : eventInputs (qs.map Event.query) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact ih

theorem eventInputs_inputEvents (x : Option (ParityRequest × Parity)) : eventInputs (inputEvents x) = x.toList := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨req, v⟩ := p
    rfl

/-- **The translation preserves the parity-input sequence exactly** (values and relative positions). -/
theorem underlyingEvents_inputs (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    eventInputs (underlyingEvents R o ov R' evs h) = eventInputs evs := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    cases e with
    | query q =>
      show eventInputs ((underlyingOf R o ov R' q _).map Event.query ++ underlyingEvents R o ov R' evs _) = eventInputs evs
      rw [eventInputs_append, eventInputs_map_query, List.nil_append, ih]
    | input req v =>
      rw [underlyingEvents_input, eventInputs_input, eventInputs_input, ih]

/-- **Determinism of the translation**: oracles agreeing with the underlying questions of a logical query's
translation produce the same translation. -/
theorem underlyingOf_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (q : Query) (h : q.Lawful R') (hu : ∀ q' ∈ underlyingOf R o ov R' q h, q'.AgreesWith R o' ov') :
    underlyingOf R o' ov' R' q h = underlyingOf R o ov R' q h := by
  unfold underlyingOf
  rw [evalRequestQ_det R o ov R' o' ov' _ hu]

theorem underlyingList_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (ts : List Query) (h : ∀ q ∈ ts, q.Lawful R') (hu : ∀ q ∈ underlyingList R o ov R' ts h, q.AgreesWith R o' ov') :
    underlyingList R o' ov' R' ts h = underlyingList R o ov R' ts h := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    rw [underlyingList_cons] at hu
    rw [underlyingList_cons, underlyingList_cons,
      underlyingOf_det R o ov R' o' ov' q _ (fun q' hq' => hu q' (List.mem_append.mpr (Or.inl hq'))),
      ih _ (fun q' hq' => hu q' (List.mem_append.mpr (Or.inr hq')))]

theorem underlyingEvents_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R')
    (hu : ∀ q, Event.query q ∈ underlyingEvents R o ov R' evs h → q.AgreesWith R o' ov') :
    underlyingEvents R o' ov' R' evs h = underlyingEvents R o ov R' evs h := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    cases e with
    | query q =>
      rw [underlyingEvents_query] at hu
      rw [underlyingEvents_query, underlyingEvents_query,
        underlyingOf_det R o ov R' o' ov' q _
          (fun q' hq' => hu q' (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨q', hq', rfl⟩)))),
        ih _ (fun q' hq' => hu q' (List.mem_append.mpr (Or.inr hq')))]
    | input req v =>
      rw [underlyingEvents_input] at hu
      rw [underlyingEvents_input, underlyingEvents_input, ih _ (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))]

theorem answersAdapted_congr (ts ts' : List Query) (e : ts = ts') (h : ∀ q ∈ ts, q.Lawful R') (h' : ∀ q ∈ ts', q.Lawful R')
    (hA : AnswersAdapted R o ov R' ts' h') : AnswersAdapted R o ov R' ts h := by
  subst e
  exact hA

/-- A completed step's events are lawful when its transcript is. -/
theorem CompletedD.events_lawful_of_transcript (r : CompletedD) (h : ∀ q ∈ r.transcript, q.Lawful R') :
    ∀ ev ∈ r.events, ev.Lawful R' := by
  intro ev hev
  unfold CompletedD.events at hev
  rw [List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, rfl⟩ | h'
  · exact h q hq
  · exact inputEvents_lawful R' _ ev h'

theorem eventInputs_events (r : CompletedD) : eventInputs r.events = r.input.toList := by
  unfold CompletedD.events
  rw [eventInputs_append, eventInputs_map_query, List.nil_append, eventInputs_inputEvents]

theorem toList_map_fst (x : Option (ParityRequest × Parity)) : x.toList.map Prod.fst = requestsOfInput x := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨req, v⟩ := p
    rfl

end General

/-- The receipts' recorded inputs, in order. -/
def ReceiptDX.inputs : List ReceiptDX → List (ParityRequest × Parity)
  | [] => []
  | rc :: rs => rc.result.input.toList ++ ReceiptDX.inputs rs

theorem eventInputs_combined : ∀ (rs : List ReceiptDX), eventInputs (ReceiptDX.combined rs) = ReceiptDX.inputs rs
  | [] => rfl
  | rc :: rs => by
    show eventInputs (rc.result.events ++ ReceiptDX.combined rs) = rc.result.input.toList ++ ReceiptDX.inputs rs
    rw [eventInputs_append, eventInputs_events, eventInputs_combined rs]

/-- The requests of the recorded inputs are the reviewed request sequence. -/
theorem inputs_requests : ∀ (rs : List ReceiptDX), (ReceiptDX.inputs rs).map Prod.fst = ReceiptDX.requests rs
  | [] => rfl
  | rc :: rs => by
    show (rc.result.input.toList ++ ReceiptDX.inputs rs).map Prod.fst = rc.result.requests ++ ReceiptDX.requests rs
    rw [List.map_append, toList_map_fst, inputs_requests rs]
    rfl

/-! ## The adapted fold and its projection to the reviewed fold -/

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a : ParityRequest → Parity)

/-- The completed D-aware fold at the new record with the adapters: the reviewed `foldDX`, instantiated. -/
noncomputable def adaptedFoldDX (items : List (DecisionContext × Nat)) (c : CurveCache) : List ReceiptDX × CurveCache × List Event :=
  foldDX R' (rotorAdapter R o R') (visAdapter R ov R') a items c

/-- The empty-cache entry point. -/
noncomputable def adaptedFoldDXFromEmpty (items : List (DecisionContext × Nat)) : List ReceiptDX × CurveCache × List Event :=
  adaptedFoldDX R o ov R' a items CurveCache.empty

theorem adaptedFoldDX_def (items : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldDX R o ov R' a items c = foldDX R' (rotorAdapter R o R') (visAdapter R ov R') a items c := rfl

theorem adaptedFoldDXFromEmpty_def (items : List (DecisionContext × Nat)) :
    adaptedFoldDXFromEmpty R o ov R' a items = foldDXFromEmpty R' (rotorAdapter R o R') (visAdapter R ov R') a items := rfl

theorem adaptedFoldDX_nil (c : CurveCache) : adaptedFoldDX R o ov R' a [] c = ([], c, []) := rfl

/-- **Cache threading**: the augmented cache of each step is the incoming cache of the next. -/
theorem adaptedFoldDX_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldDX R o ov R' a ((ctx, fuel) :: rest) c =
      (⟨ctx, fuel, c, adaptedTraceDX R o ov R' a ctx c fuel⟩ ::
          (adaptedFoldDX R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache).1,
        (adaptedFoldDX R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache).2.1,
        (adaptedTraceDX R o ov R' a ctx c fuel).events ++
          (adaptedFoldDX R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache).2.2) := rfl

/-- **A repeated context is traced again from the cache its first occurrence left** — never restarted. -/
theorem adaptedFoldDX_repeat (ctx : DecisionContext) (fuel : Nat) (c : CurveCache) :
    (adaptedFoldDX R o ov R' a [(ctx, fuel), (ctx, fuel)] c).1 =
      [⟨ctx, fuel, c, adaptedTraceDX R o ov R' a ctx c fuel⟩,
        ⟨ctx, fuel, (adaptedTraceDX R o ov R' a ctx c fuel).cache,
          adaptedTraceDX R o ov R' a ctx (adaptedTraceDX R o ov R' a ctx c fuel).cache fuel⟩] := rfl

/-- Receipts align with the supplied list, duplicates included. -/
theorem adaptedReceipts_align (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldDX R o ov R' a items c).1.map (fun rc => (rc.ctx, rc.fuel)) = items :=
  receiptsDX_align R' _ _ a items c

theorem adaptedReceipts_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldDX R o ov R' a items c).1.length = items.length :=
  receiptsDX_length R' _ _ a items c

/-- Each receipt is the adapted completion step at its ACTUAL incoming cache. -/
theorem adaptedReceipt_exec (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, rc.result = adaptedTraceDX R o ov R' a rc.ctx rc.cacheBefore rc.fuel :=
  receiptDX_exec R' _ _ a items c

/-- Its raw result is the adapted trace and its logical transcript the adapted instrumented transcript, at that
cache. -/
theorem adaptedReceipt_raw (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1,
      rc.result.raw = adaptedTraceD R o ov R' rc.ctx rc.cacheBefore rc.fuel ∧
        rc.result.transcript = (adaptedTraceDQ R o ov R' rc.ctx rc.cacheBefore rc.fuel).2 := by
  intro rc h
  obtain ⟨h1, h2⟩ := receiptDX_raw R' _ _ a items c rc h
  exact ⟨h1.trans (adaptedTraceDQ_fst R o ov R' rc.ctx rc.cacheBefore rc.fuel), h2⟩

theorem adaptedReceipt_path (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, rc.result.raw.path = (adaptedTraceD R o ov R' rc.ctx rc.cacheBefore rc.fuel).path := by
  intro rc h
  rw [(adaptedReceipt_raw R o ov R' a items c rc h).1]

theorem adaptedReceipt_input (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1,
      rc.result.input = (adaptedTraceDX R o ov R' a rc.ctx rc.cacheBefore rc.fuel).input := by
  intro rc h
  rw [adaptedReceipt_exec R o ov R' a items c rc h]

theorem adaptedReceipts_threaded (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ThreadedDX c (adaptedFoldDX R o ov R' a items c).1 (adaptedFoldDX R o ov R' a items c).2.1 :=
  receiptsDX_threaded R' _ _ a items c

/-- The ordered combined logical events are the concatenation of the receipts' logical events. -/
theorem adaptedTranscript_combined (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldDX R o ov R' a items c).2.2 = ReceiptDX.combined (adaptedFoldDX R o ov R' a items c).1 :=
  transcriptDX_combined R' _ _ a items c

/-- The logical events are lawful for the NEW record. -/
theorem adaptedFold_logical_lawful (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ ev ∈ (adaptedFoldDX R o ov R' a items c).2.2, ev.Lawful R' :=
  foldDX_lawful R' _ _ a items c

/-- The reviewed fold bound on the logical events. -/
theorem adaptedFold_logical_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldDX R o ov R' a items c).2.2.length ≤ eventBudgetX items :=
  foldDX_events_length R' _ _ a items c

theorem adaptedFold_requests_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1).length ≤ items.length :=
  foldDX_requests_length R' _ _ a items c

/-- Exhaustion stays explicit and requests nothing; the fold continues as the reviewed fold does. -/
theorem adaptedFold_exhaustion_explicit (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore :=
  foldDX_exhaustion_explicit R' _ _ a items c

/-- A D outcome requests nothing and returns 0, at a directed state within its budget carrying the local
witness (the reviewed `foldDX_axis_explicit`, at the new record with the adapted rotor field). -/
theorem adaptedFold_axis_explicit (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.input = none ∧ rc.result.value = some 0 ∧
      rc.result.cache = rc.cacheBefore.insert rc.result.raw.path 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R' (rotorAdapter R o R')).curveGraph.power n (normalise R' (rotorAdapter R o R') rc.ctx.start) = e' ∧
        rc.cacheBefore.lookup e' = none ∧ AxisWitness R' (rotorAdapter R o R') e' w :=
  foldDX_axis_explicit R' _ _ a items c

theorem adaptedFold_key_persists_after (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat)
    (rc rc' : ReceiptDX) (k : LatticeHalfEdge) (hjj : j < j')
    (hj : (adaptedFoldDX R o ov R' a items c).1[j]? = some rc) (hj' : (adaptedFoldDX R o ov R' a items c).1[j']? = some rc')
    (hk : ∃ v, rc.result.cache.lookup k = some v) : ∃ v', rc'.cacheBefore.lookup k = some v' :=
  foldDX_key_persists_after R' _ _ a items c j j' rc rc' k hjj hj hj' hk

/-! ### Logical-answer provenance of every receipt -/

theorem adaptedReceipt_transcript_lawful (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (adaptedFoldDX R o ov R' a items c).1, ∀ q ∈ rc.result.transcript, q.Lawful R' := by
  intro rc h q hq
  rw [(adaptedReceipt_raw R o ov R' a items c rc h).2] at hq
  exact adaptedTraceDQ_lawful R o ov R' rc.ctx rc.cacheBefore rc.fuel q hq

/-- **Every receipt's recorded logical answers are the adapters' own values**, from its execution. -/
theorem adaptedReceipt_answers (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc (h : rc ∈ (adaptedFoldDX R o ov R' a items c).1),
      AnswersAdapted R o ov R' rc.result.transcript (adaptedReceipt_transcript_lawful R o ov R' a items c rc h) := by
  intro rc h
  exact answersAdapted_congr R o ov R' _ _ (adaptedReceipt_raw R o ov R' a items c rc h).2 _ _
    (adaptedTraceDQ_answers R o ov R' rc.ctx rc.cacheBefore rc.fuel)

/-! ### The ordered underlying accounting -/

/-- The underlying events of a receipt: the translation of its CAPTURED logical transcript, then its captured
parity input unchanged. -/
noncomputable def receiptUnderlying (rc : ReceiptDX) (h : ∀ q ∈ rc.result.transcript, q.Lawful R') : List Event :=
  (underlyingList R o ov R' rc.result.transcript h).map Event.query ++ inputEvents rc.result.input

theorem receiptUnderlying_eq_translate (rc : ReceiptDX) (h : ∀ q ∈ rc.result.transcript, q.Lawful R') :
    receiptUnderlying R o ov R' rc h = underlyingEvents R o ov R' rc.result.events (CompletedD.events_lawful_of_transcript R' rc.result h) :=
  (underlyingEvents_queries_input R o ov R' _ _ _ h).symm

theorem receiptUnderlying_inputs (rc : ReceiptDX) (h : ∀ q ∈ rc.result.transcript, q.Lawful R') :
    eventInputs (receiptUnderlying R o ov R' rc h) = rc.result.input.toList := by
  unfold receiptUnderlying
  rw [eventInputs_append, eventInputs_map_query, List.nil_append, eventInputs_inputEvents]

theorem receiptUnderlying_lawful (rc : ReceiptDX) (h : ∀ q ∈ rc.result.transcript, q.Lawful R') :
    ∀ ev ∈ receiptUnderlying R o ov R' rc h, ev.Lawful R := by
  intro ev hev
  unfold receiptUnderlying at hev
  rw [List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, rfl⟩ | h'
  · exact underlyingList_lawful R o ov R' _ h q hq
  · exact inputEvents_lawful R _ ev h'

theorem receiptUnderlying_length (rc : ReceiptDX) (h : ∀ q ∈ rc.result.transcript, q.Lawful R') :
    (receiptUnderlying R o ov R' rc h).length ≤ rc.result.events.length := by
  rw [receiptUnderlying_eq_translate]
  exact underlyingEvents_length_le R o ov R' _ _

/-- **A receipt's underlying events are the individual adapted completion footprint at its actual incoming
cache** (through the receipt's execution, not a re-execution). -/
theorem receiptUnderlying_exec (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc (h : rc ∈ (adaptedFoldDX R o ov R' a items c).1),
      receiptUnderlying R o ov R' rc (adaptedReceipt_transcript_lawful R o ov R' a items c rc h) =
        adaptedUnderlyingEvents R o ov R' a rc.ctx rc.cacheBefore rc.fuel := by
  intro rc h
  unfold receiptUnderlying adaptedUnderlyingEvents adaptedUnderlying
  rw [underlyingList_congr R o ov R' _ _ (adaptedReceipt_raw R o ov R' a items c rc h).2 _
    (adaptedTraceDQ_lawful R o ov R' rc.ctx rc.cacheBefore rc.fuel), adaptedReceipt_input R o ov R' a items c rc h]

/-- An exhausted receipt retains all its questions: its underlying events are exactly its underlying
questions, with no input. -/
theorem adaptedReceipt_exhausted_underlying (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc (h : rc ∈ (adaptedFoldDX R o ov R' a items c).1), ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      receiptUnderlying R o ov R' rc (adaptedReceipt_transcript_lawful R o ov R' a items c rc h) =
        (underlyingList R o ov R' rc.result.transcript (adaptedReceipt_transcript_lawful R o ov R' a items c rc h)).map Event.query := by
  intro rc h e s hex
  unfold receiptUnderlying
  rw [(adaptedFold_exhaustion_explicit R o ov R' a items c rc h e s hex).1]
  exact List.append_nil _

/-- The per-receipt concatenation of the receipts' translations. -/
noncomputable def receiptsUnderlying : (rs : List ReceiptDX) → (∀ rc ∈ rs, ∀ q ∈ rc.result.transcript, q.Lawful R') → List Event
  | [], _ => []
  | rc :: rs, h =>
    receiptUnderlying R o ov R' rc (h rc (List.mem_cons_self ..)) ++
      receiptsUnderlying rs (fun rc' hrc' => h rc' (List.mem_cons_of_mem _ hrc'))

theorem receiptsUnderlying_nil (h : ∀ rc ∈ ([] : List ReceiptDX), ∀ q ∈ rc.result.transcript, q.Lawful R') :
    receiptsUnderlying R o ov R' [] h = [] := rfl

theorem receiptsUnderlying_cons (rc : ReceiptDX) (rs : List ReceiptDX) (h : ∀ rc' ∈ rc :: rs, ∀ q ∈ rc'.result.transcript, q.Lawful R') :
    receiptsUnderlying R o ov R' (rc :: rs) h =
      receiptUnderlying R o ov R' rc (h rc (List.mem_cons_self ..)) ++
        receiptsUnderlying R o ov R' rs (fun rc' hrc' => h rc' (List.mem_cons_of_mem _ hrc')) := rfl

/-- The translation of combined logical events is the concatenation of the receipts' translations. -/
theorem underlyingEvents_combined (rs : List ReceiptDX) (h : ∀ ev ∈ ReceiptDX.combined rs, ev.Lawful R')
    (h' : ∀ rc ∈ rs, ∀ q ∈ rc.result.transcript, q.Lawful R') :
    underlyingEvents R o ov R' (ReceiptDX.combined rs) h = receiptsUnderlying R o ov R' rs h' := by
  induction rs with
  | nil => rfl
  | cons rc rs ih =>
    rw [receiptsUnderlying_cons, receiptUnderlying_eq_translate,
      underlyingEvents_of_eq_append R o ov R' (ReceiptDX.combined (rc :: rs)) rc.result.events (ReceiptDX.combined rs) rfl h
        (CompletedD.events_lawful_of_transcript R' rc.result (h' rc (List.mem_cons_self ..)))
        (fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))), ih]

/-- **The whole-fold underlying accounting**: the translation of the fold's captured combined logical events. -/
noncomputable def adaptedFoldUnderlying (items : List (DecisionContext × Nat)) (c : CurveCache) : List Event :=
  underlyingEvents R o ov R' (adaptedFoldDX R o ov R' a items c).2.2 (adaptedFold_logical_lawful R o ov R' a items c)

/-- (i) It is the per-receipt concatenation of the captured receipts' translations. -/
theorem adaptedFoldUnderlying_receipts (items : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldUnderlying R o ov R' a items c =
      receiptsUnderlying R o ov R' (adaptedFoldDX R o ov R' a items c).1 (adaptedReceipt_transcript_lawful R o ov R' a items c) := by
  unfold adaptedFoldUnderlying
  rw [underlyingEvents_congr R o ov R' _ _ (adaptedTranscript_combined R o ov R' a items c) _
    (by rw [← adaptedTranscript_combined]; exact adaptedFold_logical_lawful R o ov R' a items c)]
  exact underlyingEvents_combined R o ov R' _ _ (adaptedReceipt_transcript_lawful R o ov R' a items c)

theorem adaptedFoldUnderlying_nil (c : CurveCache) : adaptedFoldUnderlying R o ov R' a [] c = [] := rfl

/-- (ii) It is the concatenation of the individual adapted completion footprints at their actual incoming
caches, the augmented cache threaded into the next step. -/
theorem adaptedFoldUnderlying_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldUnderlying R o ov R' a ((ctx, fuel) :: rest) c =
      adaptedUnderlyingEvents R o ov R' a ctx c fuel ++
        adaptedFoldUnderlying R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache := by
  unfold adaptedFoldUnderlying
  rw [underlyingEvents_of_eq_append R o ov R' (adaptedFoldDX R o ov R' a ((ctx, fuel) :: rest) c).2.2
    (adaptedTraceDX R o ov R' a ctx c fuel).events
    (adaptedFoldDX R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache).2.2 rfl _
    (adaptedTraceDX_events_lawful' R o ov R' a ctx c fuel) (adaptedFold_logical_lawful R o ov R' a rest _),
    adaptedUnderlyingEvents_eq_translate]

theorem adaptedFoldUnderlying_flatMap (items : List (DecisionContext × Nat)) (c : CurveCache) :
    adaptedFoldUnderlying R o ov R' a items c =
      (adaptedFoldDX R o ov R' a items c).1.flatMap (fun rc => adaptedUnderlyingEvents R o ov R' a rc.ctx rc.cacheBefore rc.fuel) := by
  induction items generalizing c with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨ctx, fuel⟩ := x
    rw [adaptedFoldUnderlying_cons, adaptedFoldDX_cons, List.flatMap_cons, ih]

/-! ### Domains, bounds and the input sequence -/

/-- **Lawful access in the ORIGINAL domains** for the whole fold. -/
theorem adaptedFoldUnderlying_lawful (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ ev ∈ adaptedFoldUnderlying R o ov R' a items c, ev.Lawful R :=
  underlyingEvents_lawful R o ov R' _ _

/-- The underlying event count is at most the logical event count. -/
theorem adaptedFoldUnderlying_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldUnderlying R o ov R' a items c).length ≤ (adaptedFoldDX R o ov R' a items c).2.2.length :=
  underlyingEvents_length_le R o ov R' _ _

/-- The reviewed fold bound is inherited (normalisation costs and zero-fuel questions included; events, not
distinct cells). -/
theorem adaptedFoldUnderlying_bound (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (adaptedFoldUnderlying R o ov R' a items c).length ≤ eventBudgetX items :=
  Nat.le_trans (adaptedFoldUnderlying_length R o ov R' a items c) (adaptedFold_logical_length R o ov R' a items c)

theorem adaptedFoldUnderlying_inputs (items : List (DecisionContext × Nat)) (c : CurveCache) :
    eventInputs (adaptedFoldUnderlying R o ov R' a items c) = eventInputs (adaptedFoldDX R o ov R' a items c).2.2 :=
  underlyingEvents_inputs R o ov R' _ _

/-- **The external-input sequence is exactly the reviewed fold's request/input sequence**: the receipts'
recorded inputs in order, whose requests are the reviewed `ReceiptDX.requests` — nothing invented, nothing
omitted. -/
theorem adaptedFoldUnderlying_input_sequence (items : List (DecisionContext × Nat)) (c : CurveCache) :
    eventInputs (adaptedFoldUnderlying R o ov R' a items c) = ReceiptDX.inputs (adaptedFoldDX R o ov R' a items c).1 ∧
      (ReceiptDX.inputs (adaptedFoldDX R o ov R' a items c).1).map Prod.fst = ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1 := by
  refine ⟨?_, inputs_requests _⟩
  rw [adaptedFoldUnderlying_inputs, adaptedTranscript_combined, eventInputs_combined]

end Fold

/-! ## Whole-fold footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a a' : ParityRequest → Parity)

/-- **The first step**: agreement on the fold's underlying events gives, at the first supplied context, an
equal completed result, equal underlying events and the same cache for the next step. -/
theorem adaptedFold_step_det (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) (c : CurveCache)
    (h : ∀ ev ∈ adaptedFoldUnderlying R o ov R' a ((ctx, fuel) :: rest) c, ev.AgreesWith R o' ov' a') :
    adaptedTraceDX R o' ov' R' a' ctx c fuel = adaptedTraceDX R o ov R' a ctx c fuel ∧
      adaptedUnderlyingEvents R o' ov' R' a' ctx c fuel = adaptedUnderlyingEvents R o ov R' a ctx c fuel ∧
      (adaptedTraceDX R o' ov' R' a' ctx c fuel).cache = (adaptedTraceDX R o ov R' a ctx c fuel).cache := by
  rw [adaptedFoldUnderlying_cons] at h
  have hhead : ∀ ev ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel, ev.AgreesWith R o' ov' a' :=
    fun ev hev => h ev (List.mem_append.mpr (Or.inl hev))
  have hstep := adaptedTraceDX_det_events R o o' ov ov' R' a a' ctx c fuel hhead
  refine ⟨hstep, ?_, by rw [hstep]⟩
  unfold adaptedUnderlyingEvents
  rw [hstep, adaptedUnderlying_det R o o' ov ov' R' ctx c fuel
    (fun q hq => hhead (Event.query q) ((mem_adaptedUnderlyingEvents_query R o ov R' a ctx c fuel q).mpr hq))]

/-- **Whole-fold footprint determinism**, derived in order through the fold: oracles and an answer function
agreeing with the FIRST fold's underlying query/input events give the same receipts (raw results with their D
witnesses, paths, logical transcripts, inputs, caches), final cache and combined logical events. -/
theorem adaptedFoldDX_det : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ ev ∈ adaptedFoldUnderlying R o ov R' a items c, ev.AgreesWith R o' ov' a') →
    adaptedFoldDX R o' ov' R' a' items c = adaptedFoldDX R o ov R' a items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    have hstep := (adaptedFold_step_det R o o' ov ov' R' a a' ctx fuel rest c h).1
    rw [adaptedFoldUnderlying_cons] at h
    have hrest : ∀ ev ∈ adaptedFoldUnderlying R o ov R' a rest (adaptedTraceDX R o ov R' a ctx c fuel).cache,
        ev.AgreesWith R o' ov' a' :=
      fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))
    rw [adaptedFoldDX_cons, adaptedFoldDX_cons, hstep, ih _ hrest]

theorem adaptedReceipts_det (items : List (DecisionContext × Nat)) (c : CurveCache)
    (h : ∀ ev ∈ adaptedFoldUnderlying R o ov R' a items c, ev.AgreesWith R o' ov' a') :
    (adaptedFoldDX R o' ov' R' a' items c).1 = (adaptedFoldDX R o ov R' a items c).1 ∧
      ReceiptDX.requests (adaptedFoldDX R o' ov' R' a' items c).1 = ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1 ∧
      (adaptedFoldDX R o' ov' R' a' items c).2.1 = (adaptedFoldDX R o ov R' a items c).2.1 ∧
      (adaptedFoldDX R o' ov' R' a' items c).2.2 = (adaptedFoldDX R o ov R' a items c).2.2 := by
  have hdet := adaptedFoldDX_det R o o' ov ov' R' a a' items c h
  rw [hdet]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The underlying events of the second execution are the first's. -/
theorem adaptedFoldUnderlying_det (items : List (DecisionContext × Nat)) (c : CurveCache)
    (h : ∀ ev ∈ adaptedFoldUnderlying R o ov R' a items c, ev.AgreesWith R o' ov' a') :
    adaptedFoldUnderlying R o' ov' R' a' items c = adaptedFoldUnderlying R o ov R' a items c := by
  have hdet := adaptedFoldDX_det R o o' ov ov' R' a a' items c h
  unfold adaptedFoldUnderlying
  rw [underlyingEvents_congr R o' ov' R' _ _ (congrArg (fun x => x.2.2) hdet) _ (adaptedFold_logical_lawful R o ov R' a items c)]
  exact underlyingEvents_det R o ov R' o' ov' _ _ (fun q hq => h (Event.query q) hq)

end Determinism

/-! ## Authentic determinism: the upstream assembly outputs first -/

section HandoffDet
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
  (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
  (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov')
  (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
  (hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
      (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)))
include hfold h9 h10 hfold11

/-- **Authentic whole-fold determinism**: with the upstream footprint agreements of `assemble_det`, the second
oracle pair's pipeline assembles the SAME output — the same payload and handed state; with agreement on the
adapted fold's underlying events as well, the adapted folds at the two handed states coincide. -/
theorem handoff_adaptedFoldDX_det (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) = .assembled res P hok)
    (a a' : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hu : ∀ ev ∈ adaptedFoldUnderlying R o ov (handoff R D P hok o ov).state a items c, ev.AgreesWith R o' ov' a') :
    assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11)) =
        .assembled res P hok ∧
      adaptedFoldDX R o' ov' (handoff R D P hok o' ov').state a' items c = adaptedFoldDX R o ov (handoff R D P hok o ov).state a items c ∧
      adaptedFoldUnderlying R o' ov' (handoff R D P hok o' ov').state a' items c =
        adaptedFoldUnderlying R o ov (handoff R D P hok o ov).state a items c := by
  have hdet := (assemble_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11).1
  exact ⟨hdet.trans hout, adaptedFoldDX_det R o o' ov ov' _ a a' items c hu,
    adaptedFoldUnderlying_det R o o' ov ov' _ a a' items c hu⟩

end HandoffDet

end TurmiteLean.Parity
