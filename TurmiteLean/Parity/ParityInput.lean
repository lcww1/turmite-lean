import TurmiteLean.Parity.FoldProvenance

/-!
# Explicit parity input for closed curves: the request, the answer, and the completed trace

The implemented search (`traceC`: cache hit, E, core anchors B1–B3/C) leaves a trace that CLOSES without an
anchor unresolved. This module introduces a separate completion layer whose additional information is
explicitly supplied and recorded, never computed:

* `ParityRequest` is a finite inspectable request made of a trace's PUBLIC data: the normalised entry
  representative of the starting curve and the recorded closed path. `requestOf` constructs it from a
  `TraceResult` alone — when the outcome is `closedWithoutAnchor`, the entry is read as the last recorded state
  (the normalised start, `traceC_path_getLastOpt`, from the exact-path result) and the path is the recorded
  path; any other outcome emits nothing (`traceC_request`, `traceC_request_none`, `traceC_request_iff`). The
  request contains no actual history, future state, hidden component identifier or semantic membership
  oracle. At an actual return the recorded path covers every entry representative of the component
  (`request_covers`, from `traceC_closed_path_covers`).
* An ANSWER FUNCTION `a : ParityRequest → Parity` models an explicitly supplied curve parity τ for each
  request — a mathematical input interface only; nothing here implements or invokes an external service or
  an empirical source. Correctness of an answer is a separate semantic premise, `AnswerCorrect`: the answer
  is the actual crossing parity of the requested curve, identified by its entry representative, at the fixed
  return. Nothing assumes that geometry, visitedness or closure determines that bit.
* `traceCX` wraps the instrumented trace `traceCQ`: it retains the raw outcome, path and transcript
  (`Completed.raw`, `Completed.transcript`), requests a bit ONLY after operational closure
  (`traceCX_input_closed`, `traceCX_input_none`; exhaustion is explicit and requests nothing,
  `traceCX_exhausted`), records the request with its answer as a separate field (`Completed.input`, never an
  anchor result), inserts the supplied τ label only at the keys of the recorded closed path
  (`traceCX_cache_closed`), and otherwise passes the raw cache through. `Completed.value` is the returned
  label — the raw value or the supplied one; `Completed.events` records the geometry/visitedness questions and
  the parity request with its answer in their actual order, the request after the trace's questions, as an
  explicit separate event type (`Event.input`).

Reuse: `lookup_insert_mem` and `traceCX_closed_labels` — insertion after a closed trace labels every entry
representative of that component; `traceC_preserves_key` / `traceCX_preserves_key` — cached-key presence is
preserved through a step; `traceCX_no_request` — a later context whose starting curve carries a cached entry
emits no request (budget-free: a closing trace would have missed at the cached key), and with the period as
budget it returns a value (`traceCX_reuse_value`); the possible normalisation rotor question before an
immediate hit is accounted for by `traceCQ_hit_first` / `traceCX_hit_first_events`. Determinism:
`traceCX_det` for arbitrary oracle AND answer functions, from agreement on the recorded events of one
execution.

These curves are the ones unresolved by the implemented core/E/cache search. The axis anchor D and the mirror
reduction remain deferred, so this population is NOT identified with the final minimal M7 residual.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The request -/

/-- A parity request: the normalised entry representative of the starting curve and the recorded closed path
of the trace that could not resolve it. Public data only. -/
structure ParityRequest where
  entry : LatticeHalfEdge
  path : List LatticeHalfEdge

/-- The request of a trace result: emitted only when the outcome is a closure without anchor; the entry is the
last recorded state (the normalised start) and the path the recorded path. -/
noncomputable def requestOf (r : TraceResult) : Option ParityRequest :=
  if r.outcome = .closedWithoutAnchor then
    match r.path.getLast? with
    | some e => some ⟨e, r.path⟩
    | none => none
  else none

theorem requestOf_closed (r : TraceResult) (h : r.outcome = .closedWithoutAnchor) (e : LatticeHalfEdge)
    (he : r.path.getLast? = some e) : requestOf r = some ⟨e, r.path⟩ := by
  have hc : (r.outcome = TraceOutcomeC.closedWithoutAnchor) = True := eq_true h
  simp only [requestOf, hc, ↓reduceIte, he]

theorem requestOf_not_closed (r : TraceResult) (h : r.outcome ≠ .closedWithoutAnchor) : requestOf r = none := by
  have hc : (r.outcome = TraceOutcomeC.closedWithoutAnchor) = False := eq_false h
  simp only [requestOf, hc, ↓reduceIte]

/-- A request is emitted only by a closed result, with its last recorded state and its path. -/
theorem requestOf_some (r : TraceResult) (req : ParityRequest) (h : requestOf r = some req) :
    r.outcome = .closedWithoutAnchor ∧ r.path.getLast? = some req.entry ∧ req.path = r.path := by
  by_cases hc : r.outcome = .closedWithoutAnchor
  · refine ⟨hc, ?_⟩
    cases hl : r.path.getLast? with
    | none =>
      have hc' : (r.outcome = TraceOutcomeC.closedWithoutAnchor) = True := eq_true hc
      simp only [requestOf, hc', ↓reduceIte, hl] at h
      cases h
    | some e =>
      rw [requestOf_closed r hc e hl] at h
      cases h
      exact ⟨rfl, rfl⟩
  · rw [requestOf_not_closed r hc] at h
    cases h

theorem requestOf_entry_mem (r : TraceResult) (req : ParityRequest) (h : requestOf r = some req) :
    req.entry ∈ req.path := by
  obtain ⟨_, hl, hp⟩ := requestOf_some r req h
  rw [hp]
  exact List.mem_of_getLast? hl

/-! ## The request of a trace -/

section Trace
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)

/-- The last recorded state of a trace is its normalised start (from the exact path). -/
theorem traceC_path_getLastOpt (fuel : Nat) :
    (traceC R o ov ctx c fuel).path.getLast? = some (normalise R o ctx.start) := by
  obtain ⟨t, _, hpath, _⟩ := traceC_path_exact R o ov ctx c fuel
  rw [hpath, List.getLast?_reverse]
  cases t <;> rfl

/-- **Eligibility and content from the execution.** A closed trace emits the request made of its normalised
start and its recorded path. -/
theorem traceC_request (fuel : Nat) (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    requestOf (traceC R o ov ctx c fuel) = some ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩ :=
  requestOf_closed _ h _ (traceC_path_getLastOpt R o ov ctx c fuel)

/-- No other outcome emits a request. -/
theorem traceC_request_none (fuel : Nat) (h : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    requestOf (traceC R o ov ctx c fuel) = none :=
  requestOf_not_closed _ h

theorem traceC_request_some (fuel : Nat) (req : ParityRequest)
    (h : requestOf (traceC R o ov ctx c fuel) = some req) :
    (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R o ctx.start ∧
      req.path = (traceC R o ov ctx c fuel).path := by
  obtain ⟨hc, hl, hp⟩ := requestOf_some _ req h
  refine ⟨hc, ?_, hp⟩
  rw [traceC_path_getLastOpt] at hl
  exact (Option.some.inj hl).symm

/-- A request is emitted exactly when the trace closed. -/
theorem traceC_request_iff (fuel : Nat) :
    (∃ req, requestOf (traceC R o ov ctx c fuel) = some req) ↔
      (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor := by
  constructor
  · rintro ⟨req, h⟩
    exact (traceC_request_some R o ov ctx c fuel req h).1
  · intro h
    exact ⟨_, traceC_request R o ov ctx c fuel h⟩

end Trace

/-- **Coverage.** At an actual return with a correct rotor oracle, the path of an emitted request contains
every entry representative of the starting component (from `traceC_closed_path_covers`). -/
theorem request_covers {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOf (traceC R o ov ctx c fuel) = some req) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true)
    (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : q ∈ req.path := by
  obtain ⟨hc, _, hp⟩ := traceC_request_some R o ov ctx c fuel req h
  rw [hp]
  exact traceC_closed_path_covers hR hb o ho ov ctx c fuel hc q hq hconn

/-- Every key of an emitted request lies on the starting curve and is an entry representative. -/
theorem request_path_on_curve {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOf (traceC R o ov ctx c fuel) = some req) (k : LatticeHalfEdge)
    (hk : k ∈ req.path) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start k ∧ TruchetOrientation.isEntry k = true := by
  obtain ⟨_, _, hp⟩ := traceC_request_some R o ov ctx c fuel req h
  rw [hp] at hk
  exact traceC_path_on_curve hR hb o ho ov ctx c fuel k hk

/-- The requested entry lies on the starting curve. -/
theorem request_entry_on_curve {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOf (traceC R o ov ctx c fuel) = some req) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start req.entry ∧ TruchetOrientation.isEntry req.entry = true :=
  request_path_on_curve hR hb o ho ov ctx c fuel req h req.entry (requestOf_entry_mem _ req h)

/-! ## Answers and their semantic premise -/

/-- **The semantic premise on one answer**: it is the actual crossing parity of the requested curve, identified
by its entry representative, at the fixed return T_i. Stated separately from the request's construction. -/
def AnswerCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (req : ParityRequest) (v : Parity) : Prop :=
  historyParity σ₀ hb i req.entry = v

/-- An answer function is correct on a list of requests. -/
def AnswersCorrectOn (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (a : ParityRequest → Parity)
    (reqs : List ParityRequest) : Prop :=
  ∀ req ∈ reqs, AnswerCorrect σ₀ hb i req (a req)

/-- An answer function correct on every request. -/
def AnswersCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (a : ParityRequest → Parity) : Prop :=
  ∀ req, AnswerCorrect σ₀ hb i req (a req)

theorem answersCorrect_on {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {a : ParityRequest → Parity}
    (h : AnswersCorrect σ₀ hb i a) (reqs : List ParityRequest) : AnswersCorrectOn σ₀ hb i a reqs :=
  fun req _ => h req

theorem answersCorrectOn_cons {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {a : ParityRequest → Parity}
    {req : ParityRequest} {reqs : List ParityRequest} (h : AnswersCorrectOn σ₀ hb i a (req :: reqs)) :
    AnswerCorrect σ₀ hb i req (a req) ∧ AnswersCorrectOn σ₀ hb i a reqs :=
  ⟨h req (List.mem_cons_self ..), fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

theorem answersCorrectOn_append {σ₀ : SymbolField} {hb : BlockAligned σ₀} {i : Nat} {a : ParityRequest → Parity}
    {l₁ l₂ : List ParityRequest} (h : AnswersCorrectOn σ₀ hb i a (l₁ ++ l₂)) :
    AnswersCorrectOn σ₀ hb i a l₁ ∧ AnswersCorrectOn σ₀ hb i a l₂ :=
  ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)), fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩

/-! ## Events: questions and parity inputs in their actual order -/

/-- One recorded event: an oracle question with its answer, or a parity request with its supplied answer. -/
inductive Event where
  | query (q : Query)
  | input (req : ParityRequest) (v : Parity)

/-- Lawfulness: the oracle-domain restrictions on questions; a parity input is a separate explicit event. -/
def Event.Lawful (R : StoredArcState) : Event → Prop
  | .query q => q.Lawful R
  | .input _ _ => True

/-- A second oracle pair and answer function agree with a recorded event when they return the recorded
answer there. -/
def Event.AgreesWith (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (a' : ParityRequest → Parity) : Event → Prop
  | .query q => q.AgreesWith R o' ov'
  | .input req v => a' req = v

/-- The events of a recorded input: one `input` event, or none. -/
def inputEvents : Option (ParityRequest × Parity) → List Event
  | some (req, v) => [.input req v]
  | none => []

/-- The requests of a recorded input. -/
def requestsOfInput : Option (ParityRequest × Parity) → List ParityRequest
  | some (req, _) => [req]
  | none => []

theorem query_not_mem_inputEvents : ∀ (x : Option (ParityRequest × Parity)) (q : Query),
    Event.query q ∉ inputEvents x
  | none, _ => fun h => by cases h
  | some (req, v), q => fun h => by
    have h' : Event.query q ∈ [Event.input req v] := h
    rw [List.mem_singleton] at h'
    cases h'

theorem mem_inputEvents_input : ∀ (x : Option (ParityRequest × Parity)) (req : ParityRequest) (v : Parity),
    Event.input req v ∈ inputEvents x ↔ x = some (req, v)
  | none, _, _ => by
    constructor
    · intro h; cases h
    · intro h; cases h
  | some (req', v'), req, v => by
    show Event.input req v ∈ [Event.input req' v'] ↔ _
    rw [List.mem_singleton]
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl

theorem inputEvents_length (x : Option (ParityRequest × Parity)) : (inputEvents x).length ≤ 1 := by
  cases x with
  | none => exact Nat.zero_le 1
  | some p => obtain ⟨req, v⟩ := p; exact Nat.le_refl 1

theorem inputEvents_lawful (R : StoredArcState) (x : Option (ParityRequest × Parity)) :
    ∀ ev ∈ inputEvents x, ev.Lawful R := by
  cases x with
  | none => intro ev h; cases h
  | some p =>
    obtain ⟨req, v⟩ := p
    intro ev h
    have h' : ev ∈ [Event.input req v] := h
    rw [List.mem_singleton] at h'
    subst h'
    trivial

/-! ## The completed trace -/

/-- The result of a completed trace: the raw trace result (outcome, observed path, raw cache), the raw
transcript, the recorded parity input (request and supplied answer) if one was requested, and the augmented
cache. -/
structure Completed where
  raw : TraceResult
  transcript : List Query
  input : Option (ParityRequest × Parity)
  cache : CurveCache

/-- The returned label: the supplied answer after a closure, otherwise the raw value. -/
def Completed.value (r : Completed) : Option Parity :=
  match r.input with
  | some (_, v) => some v
  | none => r.raw.outcome.value

/-- The recorded events in their actual order: the trace's questions, then the parity request with its answer. -/
def Completed.events (r : Completed) : List Event := r.transcript.map Event.query ++ inputEvents r.input

/-- The requests emitted by the step. -/
def Completed.requests (r : Completed) : List ParityRequest := requestsOfInput r.input

theorem Completed.mem_events_query (r : Completed) (q : Query) : Event.query q ∈ r.events ↔ q ∈ r.transcript := by
  unfold Completed.events
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q', hq', hqq⟩ | h)
    · cases hqq
      exact hq'
    · exact absurd h (query_not_mem_inputEvents _ q)
  · intro h
    exact Or.inl ⟨q, h, rfl⟩

theorem Completed.mem_events_input (r : Completed) (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ r.events ↔ r.input = some (req, v) := by
  unfold Completed.events
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, _, hq⟩ | h)
    · cases hq
    · exact (mem_inputEvents_input _ req v).mp h
  · intro h
    exact Or.inr ((mem_inputEvents_input _ req v).mpr h)

theorem Completed.events_length (r : Completed) : r.events.length ≤ r.transcript.length + 1 := by
  unfold Completed.events
  rw [List.length_append, List.length_map]
  have := inputEvents_length r.input
  omega

theorem Completed.requests_length (r : Completed) : r.requests.length ≤ 1 := by
  unfold Completed.requests
  cases r.input with
  | none => exact Nat.zero_le 1
  | some p => obtain ⟨req, v⟩ := p; exact Nat.le_refl 1

theorem Completed.mem_requests (r : Completed) (req : ParityRequest) :
    req ∈ r.requests ↔ ∃ v, r.input = some (req, v) := by
  unfold Completed.requests
  cases hin : r.input with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨v, h⟩; cases h
  | some p =>
    obtain ⟨req', v'⟩ := p
    show req ∈ [req'] ↔ _
    rw [List.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨v', rfl⟩
    · rintro ⟨v, h⟩
      cases h
      rfl

/-- **The completed trace.** The instrumented trace runs; a request is formed only from a closed result; its
supplied answer is recorded and inserted at the keys of the recorded closed path. -/
noncomputable def traceCX (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) : Completed :=
  let r := traceCQ R o ov ctx c fuel
  match requestOf r.1 with
  | some req => ⟨r.1, r.2, some (req, a req), r.1.cache.insert req.path (a req)⟩
  | none => ⟨r.1, r.2, none, r.1.cache⟩

section Completed
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

theorem traceCX_closed (req : ParityRequest) (hreq : requestOf (traceCQ R o ov ctx c fuel).1 = some req) :
    traceCX R o ov a ctx c fuel =
      ⟨(traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2, some (req, a req),
        (traceCQ R o ov ctx c fuel).1.cache.insert req.path (a req)⟩ := by
  simp only [traceCX, hreq]

theorem traceCX_open (hreq : requestOf (traceCQ R o ov ctx c fuel).1 = none) :
    traceCX R o ov a ctx c fuel =
      ⟨(traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2, none, (traceCQ R o ov ctx c fuel).1.cache⟩ := by
  simp only [traceCX, hreq]

/-- The raw result is retained: it is the uninstrumented trace. -/
theorem traceCX_raw : (traceCX R o ov a ctx c fuel).raw = traceC R o ov ctx c fuel := by
  cases hreq : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none =>
    rw [traceCX_open R o ov a ctx c fuel hreq]
    exact traceCQ_fst R o ov ctx c fuel
  | some req =>
    rw [traceCX_closed R o ov a ctx c fuel req hreq]
    exact traceCQ_fst R o ov ctx c fuel

/-- The raw transcript is retained. -/
theorem traceCX_transcript : (traceCX R o ov a ctx c fuel).transcript = (traceCQ R o ov ctx c fuel).2 := by
  cases hreq : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none => rw [traceCX_open R o ov a ctx c fuel hreq]
  | some req => rw [traceCX_closed R o ov a ctx c fuel req hreq]

/-- A bit is requested after operational closure, for the request of the raw result. -/
theorem traceCX_input_closed (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).input =
      some (⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩,
        a ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩) := by
  have hreq : requestOf (traceCQ R o ov ctx c fuel).1 =
      some ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩ := by
    rw [traceCQ_fst]
    exact traceC_request R o ov ctx c fuel h
  rw [traceCX_closed R o ov a ctx c fuel _ hreq]

/-- No bit is requested otherwise. -/
theorem traceCX_input_none (h : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).input = none := by
  have hreq : requestOf (traceCQ R o ov ctx c fuel).1 = none := by
    rw [traceCQ_fst]
    exact traceC_request_none R o ov ctx c fuel h
  rw [traceCX_open R o ov a ctx c fuel hreq]

/-- A recorded input is the request of a closed raw result with its supplied answer. -/
theorem traceCX_input_some (req : ParityRequest) (v : Parity)
    (hin : (traceCX R o ov a ctx c fuel).input = some (req, v)) :
    (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R o ctx.start ∧
      req.path = (traceC R o ov ctx c fuel).path ∧ v = a req := by
  cases hreq : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none =>
    rw [traceCX_open R o ov a ctx c fuel hreq] at hin
    cases hin
  | some req' =>
    rw [traceCX_closed R o ov a ctx c fuel req' hreq] at hin
    have hpair := Option.some.inj hin
    have h1 : req' = req := (Prod.mk.inj hpair).1
    have h2 : a req' = v := (Prod.mk.inj hpair).2
    subst h1
    rw [traceCQ_fst] at hreq
    obtain ⟨hc, he, hp⟩ := traceC_request_some R o ov ctx c fuel req' hreq
    exact ⟨hc, he, hp, h2.symm⟩

/-- **Exhaustion is explicit and requests nothing**: no input, no value, the cache unchanged. -/
theorem traceCX_exhausted (e : LatticeHalfEdge) (s : Nat)
    (h : (traceC R o ov ctx c fuel).outcome = .exhausted e s) :
    (traceCX R o ov a ctx c fuel).input = none ∧ (traceCX R o ov a ctx c fuel).value = none ∧
      (traceCX R o ov a ctx c fuel).cache = c := by
  have hne : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    rw [h]
    intro h'
    cases h'
  have hreq : requestOf (traceCQ R o ov ctx c fuel).1 = none := by
    rw [traceCQ_fst]
    exact traceC_request_none R o ov ctx c fuel hne
  have hnone : (traceC R o ov ctx c fuel).outcome.value = none := by
    rw [h]
    rfl
  have hcache : (traceC R o ov ctx c fuel).cache = c :=
    cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hnone
  rw [traceCX_open R o ov a ctx c fuel hreq]
  refine ⟨rfl, ?_, ?_⟩
  · show (traceCQ R o ov ctx c fuel).1.outcome.value = none
    rw [traceCQ_fst]
    exact hnone
  · show (traceCQ R o ov ctx c fuel).1.cache = c
    rw [traceCQ_fst]
    exact hcache

/-- After a closure the value is the supplied answer. -/
theorem traceCX_value_closed (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).value =
      some (a ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩) := by
  unfold Completed.value
  rw [traceCX_input_closed R o ov a ctx c fuel h]

/-- Otherwise the value is the raw value. -/
theorem traceCX_value_open (h : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).value = (traceC R o ov ctx c fuel).outcome.value := by
  unfold Completed.value
  rw [traceCX_input_none R o ov a ctx c fuel h, traceCX_raw]

/-- A returned value is a raw value (hit, core anchor, E) or the recorded supplied answer — the two sources
are distinguished by the input field. -/
theorem traceCX_value_some (v : Parity) (hv : (traceCX R o ov a ctx c fuel).value = some v) :
    ((traceCX R o ov a ctx c fuel).input = none ∧ (traceC R o ov ctx c fuel).outcome.value = some v) ∨
      ∃ req, (traceCX R o ov a ctx c fuel).input = some (req, v) := by
  by_cases h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · right
    rw [traceCX_value_closed R o ov a ctx c fuel h] at hv
    cases hv
    exact ⟨_, traceCX_input_closed R o ov a ctx c fuel h⟩
  · left
    rw [traceCX_value_open R o ov a ctx c fuel h] at hv
    exact ⟨traceCX_input_none R o ov a ctx c fuel h, hv⟩

/-- After a closure the augmented cache is the initial cache with the supplied label at the keys of the
recorded closed path, and nothing else (the raw cache of a closed trace is the initial cache). -/
theorem traceCX_cache_closed (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).cache =
      c.insert (traceC R o ov ctx c fuel).path (a ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩) := by
  have hreq : requestOf (traceCQ R o ov ctx c fuel).1 =
      some ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩ := by
    rw [traceCQ_fst]
    exact traceC_request R o ov ctx c fuel h
  rw [traceCX_closed R o ov a ctx c fuel _ hreq]
  show (traceCQ R o ov ctx c fuel).1.cache.insert _ _ = _
  rw [traceCQ_fst]
  have hnone : (traceC R o ov ctx c fuel).outcome.value = none := by
    rw [h]
    rfl
  have hcache : (traceC R o ov ctx c fuel).cache = c :=
    cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hnone
  rw [hcache]

/-- Otherwise the cache is the raw cache. -/
theorem traceCX_cache_open (h : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceCX R o ov a ctx c fuel).cache = (traceC R o ov ctx c fuel).cache := by
  have hreq : requestOf (traceCQ R o ov ctx c fuel).1 = none := by
    rw [traceCQ_fst]
    exact traceC_request_none R o ov ctx c fuel h
  rw [traceCX_open R o ov a ctx c fuel hreq]
  show (traceCQ R o ov ctx c fuel).1.cache = _
  rw [traceCQ_fst]

/-- Every entry of the augmented cache is an initial entry or an observed key of the raw path carrying the
returned value. -/
theorem traceCX_inserted (p : LatticeHalfEdge × Parity) (hp : p ∈ (traceCX R o ov a ctx c fuel).cache.entries) :
    p ∈ c.entries ∨ (p.1 ∈ (traceC R o ov ctx c fuel).path ∧ (traceCX R o ov a ctx c fuel).value = some p.2) := by
  by_cases h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceCX_cache_closed R o ov a ctx c fuel h] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h'
    · right
      refine ⟨hk, ?_⟩
      rw [traceCX_value_closed R o ov a ctx c fuel h, hv]
    · exact Or.inl h'
  · rw [traceCX_cache_open R o ov a ctx c fuel h] at hp
    rcases traceC_inserted_observed o ov ctx c fuel p hp with h' | ⟨hk, hv⟩
    · exact Or.inl h'
    · right
      refine ⟨hk, ?_⟩
      rw [traceCX_value_open R o ov a ctx c fuel h]
      exact hv

/-- The events of the completed step: the raw transcript's questions, then the input if any. -/
theorem traceCX_events :
    (traceCX R o ov a ctx c fuel).events =
      (traceCQ R o ov ctx c fuel).2.map Event.query ++ inputEvents (traceCX R o ov a ctx c fuel).input := by
  unfold Completed.events
  rw [traceCX_transcript]

/-- **Lawful access.** Every question event keeps the oracle-domain restrictions; a parity input is a
separate explicit event. -/
theorem traceCX_events_lawful : ∀ ev ∈ (traceCX R o ov a ctx c fuel).events, ev.Lawful R := by
  intro ev hev
  rw [traceCX_events, List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, hqe⟩ | h
  · subst hqe
    exact traceCQ_lawful R o ov ctx c fuel q hq
  · exact inputEvents_lawful R _ ev h

/-- At most two query events per directed state, one for the normalisation, and one parity input. -/
theorem traceCX_events_length : (traceCX R o ov a ctx c fuel).events.length ≤ 2 * (fuel + 1) + 2 := by
  have h1 := Completed.events_length (traceCX R o ov a ctx c fuel)
  rw [traceCX_transcript] at h1
  have h2 := transcriptC_length_le R o ov ctx c fuel
  omega

/-- At most one request per step. -/
theorem traceCX_requests_length : (traceCX R o ov a ctx c fuel).requests.length ≤ 1 :=
  Completed.requests_length _

end Completed

/-! ## Cached-key presence and reuse -/

/-- A key present in the cache stays present (with some value) after any insertion. -/
theorem lookup_insert_present (c : CurveCache) (keys : List LatticeHalfEdge) (w : Parity) (k : LatticeHalfEdge)
    (h : ∃ v, c.lookup k = some v) : ∃ v', (c.insert keys w).lookup k = some v' := by
  obtain ⟨v, hv⟩ := h
  exact CurveCache.lookup_isSome_of_mem _ k v
    (CurveCache.mem_insert_of_mem c keys w (k, v) (CurveCache.lookup_some_mem c k v hv))

/-- An inserted key is found with the inserted label (the insertion is prepended). -/
theorem lookup_insert_mem (c : CurveCache) (keys : List LatticeHalfEdge) (w : Parity) (k : LatticeHalfEdge)
    (hk : k ∈ keys) : (c.insert keys w).lookup k = some w := by
  show CurveCache.lookupList (keys.map (fun k => (k, w)) ++ c.entries) k = some w
  induction keys with
  | nil => cases hk
  | cons k' rest ih =>
    rw [List.map_cons, List.cons_append]
    unfold CurveCache.lookupList
    by_cases hkk : k' = k
    · simp only [hkk, ↓reduceIte]
    · simp only [hkk, ↓reduceIte]
      apply ih
      rcases List.mem_cons.mp hk with h | h
      · exact absurd h.symm hkk
      · exact h

section Reuse
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- Cached-key presence is preserved by the raw trace. -/
theorem traceC_preserves_key (k : LatticeHalfEdge) (h : ∃ v, c.lookup k = some v) :
    ∃ v', (traceC R o ov ctx c fuel).cache.lookup k = some v' := by
  cases hval : (traceC R o ov ctx c fuel).outcome.value with
  | none =>
    have hc : (traceC R o ov ctx c fuel).cache = c :=
      cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    rw [hc]
    exact h
  | some v =>
    have hc : (traceC R o ov ctx c fuel).cache = c.insert (traceC R o ov ctx c fuel).path v :=
      cache_of_value R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    rw [hc]
    exact lookup_insert_present c _ v k h

/-- Cached-key presence is preserved by the completed step. -/
theorem traceCX_preserves_key (k : LatticeHalfEdge) (h : ∃ v, c.lookup k = some v) :
    ∃ v', (traceCX R o ov a ctx c fuel).cache.lookup k = some v' := by
  by_cases hc : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceCX_cache_closed R o ov a ctx c fuel hc]
    exact lookup_insert_present c _ _ k h
  · rw [traceCX_cache_open R o ov a ctx c fuel hc]
    exact traceC_preserves_key R o ov ctx c fuel k h

/-- The events of a step without an input are its questions alone. -/
theorem traceCX_events_of_no_input (h : (traceCX R o ov a ctx c fuel).input = none) :
    (traceCX R o ov a ctx c fuel).events = (traceCQ R o ov ctx c fuel).2.map Event.query := by
  rw [traceCX_events, h]
  exact List.append_nil _

/-- **The normalisation question before an immediate hit.** When the normalised start is cached, the raw
outcome is the hit at that state and the transcript is the normalisation's alone (at most one rotor question
at the starting cell). -/
theorem traceCQ_hit_first (v : Parity) (hl : c.lookup (normalise R o ctx.start) = some v) :
    (traceCQ R o ov ctx c fuel).1.outcome = .cacheHit (normalise R o ctx.start) v ∧
      (traceCQ R o ov ctx c fuel).2 = (normaliseQ R o ctx.start).2 := by
  unfold traceCQ
  rw [normaliseQ_fst, traceFromCQ_hit R o ov ctx _ c fuel _ 0 [] v hl]
  exact ⟨rfl, List.append_nil _⟩

theorem traceCX_hit_first_events (v : Parity) (hl : c.lookup (normalise R o ctx.start) = some v) :
    (traceCX R o ov a ctx c fuel).events = (normaliseQ R o ctx.start).2.map Event.query ∧
      (normaliseQ R o ctx.start).2.length ≤ 1 := by
  obtain ⟨hout, htr⟩ := traceCQ_hit_first R o ov ctx c fuel v hl
  have hne : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    rw [← traceCQ_fst, hout]
    intro h
    cases h
  refine ⟨?_, normaliseQ_length R o ctx.start⟩
  rw [traceCX_events_of_no_input R o ov a ctx c fuel (traceCX_input_none R o ov a ctx c fuel hne), htr]

end Reuse

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Insertion after a closed trace labels every entry representative of the component** (from
`traceC_closed_path_covers`): at an actual return with a correct rotor oracle, every entry half-edge on the
starting curve is found in the augmented cache with the supplied answer. -/
theorem traceCX_closed_labels (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceCX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) :
    (traceCX R o ov a ctx c fuel).cache.lookup q = some v := by
  obtain ⟨re, rp⟩ := req
  obtain ⟨hc, he, hp, hv⟩ := traceCX_input_some R o ov a ctx c fuel ⟨re, rp⟩ v hin
  simp only at he hp
  subst he hp hv
  rw [traceCX_cache_closed R o ov a ctx c fuel hc]
  exact lookup_insert_mem c _ _ q (traceC_closed_path_covers hR hb o ho ov ctx c fuel hc q hq hconn)

/-- **No further external parity answer on a labelled component.** A context whose starting curve carries a
cached entry (an entry representative with any stored value) emits no request, whatever the budget: a closing
trace would have missed at that key within one period. The runtime only looks keys up. -/
theorem traceCX_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (k : LatticeHalfEdge) (hk : ∃ v, c.lookup k = some v)
    (hke : TruchetOrientation.isEntry k = true) (hkc : (tiling (lapIter i σ₀)).CurveConnected ctx.start k) :
    (traceCX R o ov a ctx c fuel).input = none := by
  apply traceCX_input_none
  intro hcl
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodC R o ov ctx (normalise R o ctx.start) c fuel
    (normalise R o ctx.start) 0 [] hcl
  rw [lookupTiling_eq hR hb o ho] at hpow hinv
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  have hkc' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) k :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hkc
  obtain ⟨n, hn, hnk⟩ := (L.entry_iff (normalise_entry R o ctx.start) k hke).mp hkc'
  have hmiss := (hinv n (by omega)).1
  rw [hnk] at hmiss
  obtain ⟨v, hv⟩ := hk
  rw [hv] at hmiss
  cases hmiss

/-- With the period as budget, such a context receives a value from the cache or the anchors — no request. -/
theorem traceCX_reuse_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (k : LatticeHalfEdge) (hk : ∃ v, c.lookup k = some v)
    (hke : TruchetOrientation.isEntry k = true) (hkc : (tiling (lapIter i σ₀)).CurveConnected ctx.start k)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat) (hf : L.length ≤ fuel) :
    (traceCX R o ov a ctx c fuel).input = none ∧ ∃ v', (traceCX R o ov a ctx c fuel).value = some v' := by
  have hin := traceCX_no_request hR hb o ho ov a ctx c fuel k hk hke hkc
  refine ⟨hin, ?_⟩
  obtain ⟨v, hv⟩ := hk
  obtain ⟨v', hv'⟩ := traceC_reuse hR hb o ho ov ctx c k v (CurveCache.lookup_some_mem c k v hv) hke hkc L fuel hf
  have hne : (traceC R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    intro h
    rw [h] at hv'
    cases hv'
  rw [traceCX_value_open R o ov a ctx c fuel hne]
  exact ⟨v', hv'⟩

end Actual

/-! ## Determinism for arbitrary oracle and answer functions -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- **Finite-footprint determinism of the completed step.** Oracle and answer functions that return the
recorded answers on the recorded events of one execution give the same raw result, transcript, input and
augmented cache. -/
theorem traceCX_det (h : ∀ ev ∈ (traceCX R o ov a ctx c fuel).events, ev.AgreesWith R o' ov' a') :
    traceCX R o' ov' a' ctx c fuel = traceCX R o ov a ctx c fuel := by
  have hq : ∀ q ∈ (traceCQ R o ov ctx c fuel).2, q.AgreesWith R o' ov' := by
    intro q hq
    have hmem : Event.query q ∈ (traceCX R o ov a ctx c fuel).events := by
      rw [Completed.mem_events_query, traceCX_transcript]
      exact hq
    exact h _ hmem
  have hraw := traceCQ_det R o o' ov ov' ctx c fuel hq
  cases hreq : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none =>
    have hreq' : requestOf (traceCQ R o' ov' ctx c fuel).1 = none := by
      rw [hraw]
      exact hreq
    rw [traceCX_open R o' ov' a' ctx c fuel hreq', traceCX_open R o ov a ctx c fuel hreq, hraw]
  | some req =>
    have hreq' : requestOf (traceCQ R o' ov' ctx c fuel).1 = some req := by
      rw [hraw]
      exact hreq
    have hin : (traceCX R o ov a ctx c fuel).input = some (req, a req) := by
      rw [traceCX_closed R o ov a ctx c fuel req hreq]
    have ha : a' req = a req := h _ ((Completed.mem_events_input _ req (a req)).mpr hin)
    rw [traceCX_closed R o' ov' a' ctx c fuel req hreq', traceCX_closed R o ov a ctx c fuel req hreq, hraw, ha]

end Determinism

end TurmiteLean.Parity
