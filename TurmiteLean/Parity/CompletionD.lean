import TurmiteLean.Parity.TracingDQueries
import TurmiteLean.Parity.ParityInput

/-!
# D-aware conditional completion: the request of a D-aware trace and the completed step

The D-aware tracer `traceD` (cache hit, E, core anchors B1–B3/C, the local D detector, then exhaustion or the
advance) leaves a trace that CLOSES without an anchor unresolved; a D outcome supplies the curve label 0
directly. This module is the D-aware counterpart of the completion layer of `ParityInput`: the same
`ParityRequest`, the same `Event` type and the same answer-correctness predicates are reused.

* `requestOfD` constructs a request from a `TraceResultD` alone — when the outcome is `closedWithoutAnchor`,
  the entry is the last recorded state (the normalised start, `traceD_path_getLastOpt`, from the exact-path
  result) and the path is the recorded path; any other outcome — a D outcome included — emits nothing
  (`traceD_request`, `traceD_request_none`, `traceD_request_iff`). At an actual return the recorded closed path
  covers every entry representative of the component (`traceD_closed_path_covers`, from the exact path and
  the period minimality; `requestD_covers`) — proved BEFORE that coverage is used to justify caching a supplied
  label (`traceDX_closed_labels`).
* `traceDX` wraps the instrumented trace `traceDQ`: it retains the raw outcome, path and transcript, requests
  a bit ONLY after operational closure (`traceDX_input_closed`, `traceDX_input_none`; exhaustion requests
  nothing and leaves the cache unchanged, `traceDX_exhausted`; a D outcome requests nothing and returns 0,
  `traceDX_axis`), records the request with its answer as a separate field (never an anchor result), inserts
  the supplied label only at the keys of the recorded closed path (`traceDX_cache_closed`), and otherwise
  passes the raw cache through. `CompletedD.events` records the geometry/visitedness questions and the parity
  request with its answer in their actual order.

Reuse: insertion after a closed trace labels every entry representative of the component
(`traceDX_closed_labels`); cached-key presence is preserved through a step (`traceD_preserves_key`,
`traceDX_preserves_key`); a later context whose starting curve carries a cached entry emits no request
(`traceDX_no_request`) and, with the period as budget, returns a value (`traceDX_reuse_value`); the
normalisation rotor question before an immediate hit is accounted for (`traceDQ_hit_first`,
`traceDX_hit_first_events`). **The request population and the mirror line** (actual geometry only — a
realising record, block alignment and a correct rotor oracle; no reflection invariance, no answer correctness,
no budget premise): every emitted request concerns a component that does NOT meet the mirror line
(`traceDX_request_not_meetsLine`, from `traceD_closed_not_meetsLine`); under adequate fuel a context whose
component meets the line resolves without a request (`traceDX_meetsLine_no_request`) — through the cache, E
or a core anchor before D, or through D. Determinism: `traceDX_det` for arbitrary oracle AND answer functions.

This population is not identified with the final minimal M7 residual: the mirror reduction remains deferred.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The request of a D-aware trace -/

/-- The request of a D-aware trace result: emitted only when the outcome is a closure without anchor; the
entry is the last recorded state (the normalised start) and the path the recorded path. -/
noncomputable def requestOfD (r : TraceResultD) : Option ParityRequest :=
  if r.outcome = .closedWithoutAnchor then
    match r.path.getLast? with
    | some e => some ⟨e, r.path⟩
    | none => none
  else none

theorem requestOfD_closed (r : TraceResultD) (h : r.outcome = .closedWithoutAnchor) (e : LatticeHalfEdge)
    (he : r.path.getLast? = some e) : requestOfD r = some ⟨e, r.path⟩ := by
  have hc : (r.outcome = TraceOutcomeD.closedWithoutAnchor) = True := eq_true h
  simp only [requestOfD, hc, ↓reduceIte, he]

theorem requestOfD_not_closed (r : TraceResultD) (h : r.outcome ≠ .closedWithoutAnchor) : requestOfD r = none := by
  have hc : (r.outcome = TraceOutcomeD.closedWithoutAnchor) = False := eq_false h
  simp only [requestOfD, hc, ↓reduceIte]

/-- A request is emitted only by a closed result, with its last recorded state and its path. -/
theorem requestOfD_some (r : TraceResultD) (req : ParityRequest) (h : requestOfD r = some req) :
    r.outcome = .closedWithoutAnchor ∧ r.path.getLast? = some req.entry ∧ req.path = r.path := by
  by_cases hc : r.outcome = .closedWithoutAnchor
  · refine ⟨hc, ?_⟩
    cases hl : r.path.getLast? with
    | none =>
      have hc' : (r.outcome = TraceOutcomeD.closedWithoutAnchor) = True := eq_true hc
      simp only [requestOfD, hc', ↓reduceIte, hl] at h
      cases h
    | some e =>
      rw [requestOfD_closed r hc e hl] at h
      cases h
      exact ⟨rfl, rfl⟩
  · rw [requestOfD_not_closed r hc] at h
    cases h

theorem requestOfD_entry_mem (r : TraceResultD) (req : ParityRequest) (h : requestOfD r = some req) :
    req.entry ∈ req.path := by
  obtain ⟨_, hl, hp⟩ := requestOfD_some r req h
  rw [hp]
  exact List.mem_of_getLast? hl

section Trace
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)

/-- The last recorded state of a D-aware trace is its normalised start (from the exact path). -/
theorem traceD_path_getLastOpt (fuel : Nat) :
    (traceD R o ov ctx c fuel).path.getLast? = some (normalise R o ctx.start) := by
  obtain ⟨t, _, hpath, _⟩ := traceD_path_exact R o ov ctx c fuel
  rw [hpath, List.getLast?_reverse]
  cases t <;> rfl

/-- **Eligibility and content from the execution.** A closed D-aware trace emits the request made of its
normalised start and its recorded path. -/
theorem traceD_request (fuel : Nat) (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    requestOfD (traceD R o ov ctx c fuel) = some ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩ :=
  requestOfD_closed _ h _ (traceD_path_getLastOpt R o ov ctx c fuel)

/-- No other outcome — a D outcome included — emits a request. -/
theorem traceD_request_none (fuel : Nat) (h : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    requestOfD (traceD R o ov ctx c fuel) = none :=
  requestOfD_not_closed _ h

theorem traceD_request_some (fuel : Nat) (req : ParityRequest)
    (h : requestOfD (traceD R o ov ctx c fuel) = some req) :
    (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R o ctx.start ∧
      req.path = (traceD R o ov ctx c fuel).path := by
  obtain ⟨hc, hl, hp⟩ := requestOfD_some _ req h
  refine ⟨hc, ?_, hp⟩
  rw [traceD_path_getLastOpt] at hl
  exact (Option.some.inj hl).symm

/-- A request is emitted exactly when the trace closed. -/
theorem traceD_request_iff (fuel : Nat) :
    (∃ req, requestOfD (traceD R o ov ctx c fuel) = some req) ↔
      (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor := by
  constructor
  · rintro ⟨req, h⟩
    exact (traceD_request_some R o ov ctx c fuel req h).1
  · intro h
    exact ⟨_, traceD_request R o ov ctx c fuel h⟩

end Trace

section Coverage
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Closed D-aware traces record every entry representative of the component.** At an actual return with a
correct rotor oracle, a closed trace has probed Q^0 e₀, …, Q^t e₀ with Q^(t+1) e₀ = e₀, so t + 1 is a positive
period, at least the minimal one; every entry half-edge of the component is Q^n e₀ for some n below the
minimal period, hence is in the recorded path. -/
theorem traceD_closed_path_covers (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true)
    (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : q ∈ (traceD R o ov ctx c fuel).path := by
  obtain ⟨t, _, hpath, hterm⟩ := traceD_path_exact R o ov ctx c fuel
  rw [h] at hterm
  obtain ⟨hper, _⟩ := hterm
  rw [lookupTiling_eq hR hb o ho] at hper hpath
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  have hLt : L.length ≤ t + 1 := L.length_le (t + 1) (by omega) hper
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hconn
  obtain ⟨n, hn, hnq⟩ := (L.entry_iff (normalise_entry R o ctx.start) q hq).mp hq'
  rw [hpath, List.mem_reverse, visitedPrefix_mem]
  exact ⟨n, by omega, hnq⟩

/-- **Coverage.** The path of an emitted request contains every entry representative of the starting
component. -/
theorem requestD_covers (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOfD (traceD R o ov ctx c fuel) = some req) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true)
    (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : q ∈ req.path := by
  obtain ⟨hc, _, hp⟩ := traceD_request_some R o ov ctx c fuel req h
  rw [hp]
  exact traceD_closed_path_covers hR hb o ho ov ctx c fuel hc q hq hconn

/-- Every key of an emitted request lies on the starting curve and is an entry representative. -/
theorem requestD_path_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOfD (traceD R o ov ctx c fuel) = some req) (k : LatticeHalfEdge)
    (hk : k ∈ req.path) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start k ∧ TruchetOrientation.isEntry k = true := by
  obtain ⟨_, _, hp⟩ := traceD_request_some R o ov ctx c fuel req h
  rw [hp] at hk
  exact traceD_path_on_curve hR hb o ho ov ctx c fuel k hk

/-- The requested entry lies on the starting curve. -/
theorem requestD_entry_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (req : ParityRequest) (h : requestOfD (traceD R o ov ctx c fuel) = some req) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start req.entry ∧ TruchetOrientation.isEntry req.entry = true :=
  requestD_path_on_curve hR hb o ho ov ctx c fuel req h req.entry (requestOfD_entry_mem _ req h)

end Coverage

/-! ## The completed D-aware trace -/

/-- The result of a completed D-aware trace: the raw trace result (outcome, observed path, raw cache), the raw
transcript, the recorded parity input (request and supplied answer) if one was requested, and the augmented
cache. -/
structure CompletedD where
  raw : TraceResultD
  transcript : List Query
  input : Option (ParityRequest × Parity)
  cache : CurveCache

/-- The returned label: the supplied answer after a closure, otherwise the raw value (D's constant 0
included). -/
def CompletedD.value (r : CompletedD) : Option Parity :=
  match r.input with
  | some (_, v) => some v
  | none => r.raw.outcome.value

/-- The recorded events in their actual order: the trace's questions, then the parity request with its answer. -/
def CompletedD.events (r : CompletedD) : List Event := r.transcript.map Event.query ++ inputEvents r.input

/-- The requests emitted by the step. -/
def CompletedD.requests (r : CompletedD) : List ParityRequest := requestsOfInput r.input

theorem CompletedD.mem_events_query (r : CompletedD) (q : Query) : Event.query q ∈ r.events ↔ q ∈ r.transcript := by
  unfold CompletedD.events
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q', hq', hqq⟩ | h)
    · cases hqq
      exact hq'
    · exact absurd h (query_not_mem_inputEvents _ q)
  · intro h
    exact Or.inl ⟨q, h, rfl⟩

theorem CompletedD.mem_events_input (r : CompletedD) (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ r.events ↔ r.input = some (req, v) := by
  unfold CompletedD.events
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, _, hq⟩ | h)
    · cases hq
    · exact (mem_inputEvents_input _ req v).mp h
  · intro h
    exact Or.inr ((mem_inputEvents_input _ req v).mpr h)

theorem CompletedD.events_length (r : CompletedD) : r.events.length ≤ r.transcript.length + 1 := by
  unfold CompletedD.events
  rw [List.length_append, List.length_map]
  have := inputEvents_length r.input
  omega

theorem CompletedD.requests_length (r : CompletedD) : r.requests.length ≤ 1 := by
  unfold CompletedD.requests
  cases r.input with
  | none => exact Nat.zero_le 1
  | some p => obtain ⟨req, v⟩ := p; exact Nat.le_refl 1

theorem CompletedD.mem_requests (r : CompletedD) (req : ParityRequest) :
    req ∈ r.requests ↔ ∃ v, r.input = some (req, v) := by
  unfold CompletedD.requests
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

/-- **The completed D-aware trace.** The instrumented D-aware trace runs; a request is formed only from a
closed result; its supplied answer is recorded and inserted at the keys of the recorded closed path. -/
noncomputable def traceDX (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) : CompletedD :=
  let r := traceDQ R o ov ctx c fuel
  match requestOfD r.1 with
  | some req => ⟨r.1, r.2, some (req, a req), r.1.cache.insert req.path (a req)⟩
  | none => ⟨r.1, r.2, none, r.1.cache⟩

section Completed
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

theorem traceDX_closed (req : ParityRequest) (hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = some req) :
    traceDX R o ov a ctx c fuel =
      ⟨(traceDQ R o ov ctx c fuel).1, (traceDQ R o ov ctx c fuel).2, some (req, a req),
        (traceDQ R o ov ctx c fuel).1.cache.insert req.path (a req)⟩ := by
  simp only [traceDX, hreq]

theorem traceDX_open (hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = none) :
    traceDX R o ov a ctx c fuel =
      ⟨(traceDQ R o ov ctx c fuel).1, (traceDQ R o ov ctx c fuel).2, none, (traceDQ R o ov ctx c fuel).1.cache⟩ := by
  simp only [traceDX, hreq]

/-- The raw result is retained: it is the uninstrumented D-aware trace. -/
theorem traceDX_raw : (traceDX R o ov a ctx c fuel).raw = traceD R o ov ctx c fuel := by
  cases hreq : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none =>
    rw [traceDX_open R o ov a ctx c fuel hreq]
    exact traceDQ_fst R o ov ctx c fuel
  | some req =>
    rw [traceDX_closed R o ov a ctx c fuel req hreq]
    exact traceDQ_fst R o ov ctx c fuel

/-- The raw transcript is retained. -/
theorem traceDX_transcript : (traceDX R o ov a ctx c fuel).transcript = (traceDQ R o ov ctx c fuel).2 := by
  cases hreq : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none => rw [traceDX_open R o ov a ctx c fuel hreq]
  | some req => rw [traceDX_closed R o ov a ctx c fuel req hreq]

/-- A bit is requested after operational closure, for the request of the raw result. -/
theorem traceDX_input_closed (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).input =
      some (⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩,
        a ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩) := by
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 =
      some ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩ := by
    rw [traceDQ_fst]
    exact traceD_request R o ov ctx c fuel h
  rw [traceDX_closed R o ov a ctx c fuel _ hreq]

/-- No bit is requested otherwise. -/
theorem traceDX_input_none (h : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).input = none := by
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = none := by
    rw [traceDQ_fst]
    exact traceD_request_none R o ov ctx c fuel h
  rw [traceDX_open R o ov a ctx c fuel hreq]

/-- A recorded input is the request of a closed raw result with its supplied answer. -/
theorem traceDX_input_some (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R o ctx.start ∧
      req.path = (traceD R o ov ctx c fuel).path ∧ v = a req := by
  cases hreq : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none =>
    rw [traceDX_open R o ov a ctx c fuel hreq] at hin
    cases hin
  | some req' =>
    rw [traceDX_closed R o ov a ctx c fuel req' hreq] at hin
    have hpair := Option.some.inj hin
    have h1 : req' = req := (Prod.mk.inj hpair).1
    have h2 : a req' = v := (Prod.mk.inj hpair).2
    subst h1
    rw [traceDQ_fst] at hreq
    obtain ⟨hc, he, hp⟩ := traceD_request_some R o ov ctx c fuel req' hreq
    exact ⟨hc, he, hp, h2.symm⟩

/-- **Exhaustion is explicit and requests nothing**: no input, no value, the cache unchanged. -/
theorem traceDX_exhausted (e : LatticeHalfEdge) (s : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .exhausted e s) :
    (traceDX R o ov a ctx c fuel).input = none ∧ (traceDX R o ov a ctx c fuel).value = none ∧
      (traceDX R o ov a ctx c fuel).cache = c := by
  have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    rw [h]
    intro h'
    cases h'
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = none := by
    rw [traceDQ_fst]
    exact traceD_request_none R o ov ctx c fuel hne
  have hnone : (traceD R o ov ctx c fuel).outcome.value = none := by
    rw [h]
    rfl
  have hcache : (traceD R o ov ctx c fuel).cache = c :=
    cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hnone
  rw [traceDX_open R o ov a ctx c fuel hreq]
  refine ⟨rfl, ?_, ?_⟩
  · show (traceDQ R o ov ctx c fuel).1.outcome.value = none
    rw [traceDQ_fst]
    exact hnone
  · show (traceDQ R o ov ctx c fuel).1.cache = c
    rw [traceDQ_fst]
    exact hcache

/-- **A D outcome requests nothing and returns the label 0**, inserted at the recorded path. -/
theorem traceDX_axis (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (traceD R o ov ctx c fuel).outcome = .foundAxis e' w) :
    (traceDX R o ov a ctx c fuel).input = none ∧ (traceDX R o ov a ctx c fuel).value = some 0 ∧
      (traceDX R o ov a ctx c fuel).cache = c.insert (traceD R o ov ctx c fuel).path 0 := by
  have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    rw [h]
    intro h'
    cases h'
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = none := by
    rw [traceDQ_fst]
    exact traceD_request_none R o ov ctx c fuel hne
  have hval : (traceD R o ov ctx c fuel).outcome.value = some 0 := by
    rw [h]
    rfl
  have hcache : (traceD R o ov ctx c fuel).cache = c.insert (traceD R o ov ctx c fuel).path 0 :=
    cache_of_valueD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] 0 hval
  rw [traceDX_open R o ov a ctx c fuel hreq]
  refine ⟨rfl, ?_, ?_⟩
  · show (traceDQ R o ov ctx c fuel).1.outcome.value = some 0
    rw [traceDQ_fst]
    exact hval
  · show (traceDQ R o ov ctx c fuel).1.cache = _
    rw [traceDQ_fst]
    exact hcache

/-- After a closure the value is the supplied answer. -/
theorem traceDX_value_closed (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).value =
      some (a ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩) := by
  unfold CompletedD.value
  rw [traceDX_input_closed R o ov a ctx c fuel h]

/-- Otherwise the value is the raw value. -/
theorem traceDX_value_open (h : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).value = (traceD R o ov ctx c fuel).outcome.value := by
  unfold CompletedD.value
  rw [traceDX_input_none R o ov a ctx c fuel h, traceDX_raw]

/-- A returned value is a raw value (hit, core anchor, E, D) or the recorded supplied answer — the two sources
are distinguished by the input field. -/
theorem traceDX_value_some (v : Parity) (hv : (traceDX R o ov a ctx c fuel).value = some v) :
    ((traceDX R o ov a ctx c fuel).input = none ∧ (traceD R o ov ctx c fuel).outcome.value = some v) ∨
      ∃ req, (traceDX R o ov a ctx c fuel).input = some (req, v) := by
  by_cases h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · right
    rw [traceDX_value_closed R o ov a ctx c fuel h] at hv
    cases hv
    exact ⟨_, traceDX_input_closed R o ov a ctx c fuel h⟩
  · left
    rw [traceDX_value_open R o ov a ctx c fuel h] at hv
    exact ⟨traceDX_input_none R o ov a ctx c fuel h, hv⟩

/-- After a closure the augmented cache is the initial cache with the supplied label at the keys of the
recorded closed path, and nothing else. -/
theorem traceDX_cache_closed (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).cache =
      c.insert (traceD R o ov ctx c fuel).path (a ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩) := by
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 =
      some ⟨normalise R o ctx.start, (traceD R o ov ctx c fuel).path⟩ := by
    rw [traceDQ_fst]
    exact traceD_request R o ov ctx c fuel h
  rw [traceDX_closed R o ov a ctx c fuel _ hreq]
  show (traceDQ R o ov ctx c fuel).1.cache.insert _ _ = _
  rw [traceDQ_fst]
  have hnone : (traceD R o ov ctx c fuel).outcome.value = none := by
    rw [h]
    rfl
  have hcache : (traceD R o ov ctx c fuel).cache = c :=
    cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hnone
  rw [hcache]

/-- Otherwise the cache is the raw cache. -/
theorem traceDX_cache_open (h : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (traceDX R o ov a ctx c fuel).cache = (traceD R o ov ctx c fuel).cache := by
  have hreq : requestOfD (traceDQ R o ov ctx c fuel).1 = none := by
    rw [traceDQ_fst]
    exact traceD_request_none R o ov ctx c fuel h
  rw [traceDX_open R o ov a ctx c fuel hreq]
  show (traceDQ R o ov ctx c fuel).1.cache = _
  rw [traceDQ_fst]

/-- **Insertions are restricted to recorded keys.** Every entry of the augmented cache is an initial entry or
an observed key of the raw path carrying the returned value; inspecting a tile mate creates no key. -/
theorem traceDX_inserted (p : LatticeHalfEdge × Parity) (hp : p ∈ (traceDX R o ov a ctx c fuel).cache.entries) :
    p ∈ c.entries ∨ (p.1 ∈ (traceD R o ov ctx c fuel).path ∧ (traceDX R o ov a ctx c fuel).value = some p.2) := by
  by_cases h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceDX_cache_closed R o ov a ctx c fuel h] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h'
    · right
      refine ⟨hk, ?_⟩
      rw [traceDX_value_closed R o ov a ctx c fuel h, hv]
    · exact Or.inl h'
  · rw [traceDX_cache_open R o ov a ctx c fuel h] at hp
    rcases traceD_inserted_observed R o ov ctx c fuel p hp with h' | ⟨hk, hv⟩
    · exact Or.inl h'
    · right
      refine ⟨hk, ?_⟩
      rw [traceDX_value_open R o ov a ctx c fuel h]
      exact hv

/-- The events of the completed step: the raw transcript's questions, then the input if any. -/
theorem traceDX_events :
    (traceDX R o ov a ctx c fuel).events =
      (traceDQ R o ov ctx c fuel).2.map Event.query ++ inputEvents (traceDX R o ov a ctx c fuel).input := by
  unfold CompletedD.events
  rw [traceDX_transcript]

/-- **Lawful access.** Every question event keeps the oracle-domain restrictions; a parity input is a
separate explicit event. -/
theorem traceDX_events_lawful : ∀ ev ∈ (traceDX R o ov a ctx c fuel).events, ev.Lawful R := by
  intro ev hev
  rw [traceDX_events, List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, hqe⟩ | h
  · subst hqe
    exact traceDQ_lawful R o ov ctx c fuel q hq
  · exact inputEvents_lawful R _ ev h

/-- At most two query events per directed state (the probe and the shared tile read, recorded at zero fuel
too), one for the normalisation, and one parity input. -/
theorem traceDX_events_length : (traceDX R o ov a ctx c fuel).events.length ≤ 2 * (fuel + 1) + 2 := by
  have h1 := CompletedD.events_length (traceDX R o ov a ctx c fuel)
  rw [traceDX_transcript] at h1
  have h2 := transcriptD_length_le R o ov ctx c fuel
  omega

/-- At most one request per step. -/
theorem traceDX_requests_length : (traceDX R o ov a ctx c fuel).requests.length ≤ 1 :=
  CompletedD.requests_length _

end Completed

/-! ## Cached-key presence and reuse -/

section Reuse
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- Cached-key presence is preserved by the raw D-aware trace. -/
theorem traceD_preserves_key (k : LatticeHalfEdge) (h : ∃ v, c.lookup k = some v) :
    ∃ v', (traceD R o ov ctx c fuel).cache.lookup k = some v' := by
  cases hval : (traceD R o ov ctx c fuel).outcome.value with
  | none =>
    have hc : (traceD R o ov ctx c fuel).cache = c :=
      cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    rw [hc]
    exact h
  | some v =>
    have hc : (traceD R o ov ctx c fuel).cache = c.insert (traceD R o ov ctx c fuel).path v :=
      cache_of_valueD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    rw [hc]
    exact lookup_insert_present c _ v k h

/-- Cached-key presence is preserved by the completed step. -/
theorem traceDX_preserves_key (k : LatticeHalfEdge) (h : ∃ v, c.lookup k = some v) :
    ∃ v', (traceDX R o ov a ctx c fuel).cache.lookup k = some v' := by
  by_cases hc : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceDX_cache_closed R o ov a ctx c fuel hc]
    exact lookup_insert_present c _ _ k h
  · rw [traceDX_cache_open R o ov a ctx c fuel hc]
    exact traceD_preserves_key R o ov ctx c fuel k h

/-- The events of a step without an input are its questions alone. -/
theorem traceDX_events_of_no_input (h : (traceDX R o ov a ctx c fuel).input = none) :
    (traceDX R o ov a ctx c fuel).events = (traceDQ R o ov ctx c fuel).2.map Event.query := by
  rw [traceDX_events, h]
  exact List.append_nil _

/-- **The normalisation question before an immediate hit.** When the normalised start is cached, the raw
outcome is the hit at that state and the transcript is the normalisation's alone. -/
theorem traceDQ_hit_first (v : Parity) (hl : c.lookup (normalise R o ctx.start) = some v) :
    (traceDQ R o ov ctx c fuel).1.outcome = .cacheHit (normalise R o ctx.start) v ∧
      (traceDQ R o ov ctx c fuel).2 = (normaliseQ R o ctx.start).2 := by
  unfold traceDQ
  rw [normaliseQ_fst, traceFromDQ_hit R o ov ctx _ c fuel _ 0 [] v hl]
  exact ⟨rfl, List.append_nil _⟩

theorem traceDX_hit_first_events (v : Parity) (hl : c.lookup (normalise R o ctx.start) = some v) :
    (traceDX R o ov a ctx c fuel).events = (normaliseQ R o ctx.start).2.map Event.query ∧
      (normaliseQ R o ctx.start).2.length ≤ 1 := by
  obtain ⟨hout, htr⟩ := traceDQ_hit_first R o ov ctx c fuel v hl
  have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    rw [← traceDQ_fst, hout]
    intro h
    cases h
  refine ⟨?_, normaliseQ_length R o ctx.start⟩
  rw [traceDX_events_of_no_input R o ov a ctx c fuel (traceDX_input_none R o ov a ctx c fuel hne), htr]

end Reuse

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Insertion after a closed trace labels every entry representative of the component** (from
`traceD_closed_path_covers`). -/
theorem traceDX_closed_labels (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) :
    (traceDX R o ov a ctx c fuel).cache.lookup q = some v := by
  obtain ⟨re, rp⟩ := req
  obtain ⟨hc, he, hp, hv⟩ := traceDX_input_some R o ov a ctx c fuel ⟨re, rp⟩ v hin
  simp only at he hp
  subst he hp hv
  rw [traceDX_cache_closed R o ov a ctx c fuel hc]
  exact lookup_insert_mem c _ _ q (traceD_closed_path_covers hR hb o ho ov ctx c fuel hc q hq hconn)

/-- **No further external parity answer on a labelled component.** A context whose starting curve carries a
cached entry emits no request, whatever the budget: a closing trace would have missed at that key within one
period. -/
theorem traceDX_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (k : LatticeHalfEdge) (hk : ∃ v, c.lookup k = some v)
    (hke : TruchetOrientation.isEntry k = true) (hkc : (tiling (lapIter i σ₀)).CurveConnected ctx.start k) :
    (traceDX R o ov a ctx c fuel).input = none := by
  apply traceDX_input_none
  intro hcl
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodD R o ov ctx (normalise R o ctx.start) c fuel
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
theorem traceDX_reuse_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (k : LatticeHalfEdge) (hk : ∃ v, c.lookup k = some v)
    (hke : TruchetOrientation.isEntry k = true) (hkc : (tiling (lapIter i σ₀)).CurveConnected ctx.start k)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat) (hf : L.length ≤ fuel) :
    (traceDX R o ov a ctx c fuel).input = none ∧ ∃ v', (traceDX R o ov a ctx c fuel).value = some v' := by
  have hin := traceDX_no_request hR hb o ho ov a ctx c fuel k hk hke hkc
  refine ⟨hin, ?_⟩
  rcases traceD_complete hR hb o ho ov ctx c L fuel hf with ⟨v', hv'⟩ | hcl
  · have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
      intro h
      rw [h] at hv'
      cases hv'
    rw [traceDX_value_open R o ov a ctx c fuel hne]
    exact ⟨v', hv'⟩
  · exfalso
    have h := traceDX_input_closed R o ov a ctx c fuel hcl
    rw [hin] at h
    cases h

/-- **Every emitted request concerns a component that does not meet the mirror line** (actual geometry only:
a realising record, block alignment and a correct rotor oracle — no reflection invariance, no answer
correctness, no budget premise). -/
theorem traceDX_request_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ¬ MeetsLine (tiling (lapIter i σ₀)) ctx.start ∧ ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry := by
  obtain ⟨hc, he, _, _⟩ := traceDX_input_some R o ov a ctx c fuel req v hin
  have hnot := traceD_closed_not_meetsLine hR hb o ho ov ctx c fuel hc
  refine ⟨hnot, ?_⟩
  rw [he]
  intro hm
  exact hnot ((meetsLine_iff_of_connected (tiling (lapIter i σ₀)) (normalise_connected_actual hR hb o ho ctx.start)).mpr hm)

/-- **A component meeting the line resolves without an external request under adequate fuel** — through the
cache, E or a core anchor before D, or through D. -/
theorem traceDX_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) (hmeet : MeetsLine (tiling (lapIter i σ₀)) ctx.start) :
    (traceDX R o ov a ctx c fuel).input = none ∧ ∃ v, (traceDX R o ov a ctx c fuel).value = some v := by
  obtain ⟨v, hv⟩ := traceD_meetsLine_value hR hb o ho ov ctx c L fuel hf hmeet
  have hne : (traceD R o ov ctx c fuel).outcome ≠ .closedWithoutAnchor := by
    intro h
    rw [h] at hv
    cases hv
  refine ⟨traceDX_input_none R o ov a ctx c fuel hne, ?_⟩
  rw [traceDX_value_open R o ov a ctx c fuel hne]
  exact ⟨v, hv⟩

end Actual

/-! ## Determinism for arbitrary oracle and answer functions -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity) (ctx : DecisionContext)
  (c : CurveCache) (fuel : Nat)

/-- **Finite-footprint determinism of the completed D-aware step.** Oracle and answer functions that return
the recorded answers on the recorded events of one execution give the same raw result (D witness included),
transcript, input and augmented cache. -/
theorem traceDX_det (h : ∀ ev ∈ (traceDX R o ov a ctx c fuel).events, ev.AgreesWith R o' ov' a') :
    traceDX R o' ov' a' ctx c fuel = traceDX R o ov a ctx c fuel := by
  have hq : ∀ q ∈ (traceDQ R o ov ctx c fuel).2, q.AgreesWith R o' ov' := by
    intro q hq
    have hmem : Event.query q ∈ (traceDX R o ov a ctx c fuel).events := by
      rw [CompletedD.mem_events_query, traceDX_transcript]
      exact hq
    exact h _ hmem
  have hraw := traceDQ_det R o o' ov ov' ctx c fuel hq
  cases hreq : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none =>
    have hreq' : requestOfD (traceDQ R o' ov' ctx c fuel).1 = none := by
      rw [hraw]
      exact hreq
    rw [traceDX_open R o' ov' a' ctx c fuel hreq', traceDX_open R o ov a ctx c fuel hreq, hraw]
  | some req =>
    have hreq' : requestOfD (traceDQ R o' ov' ctx c fuel).1 = some req := by
      rw [hraw]
      exact hreq
    have hin : (traceDX R o ov a ctx c fuel).input = some (req, a req) := by
      rw [traceDX_closed R o ov a ctx c fuel req hreq]
    have ha : a' req = a req := h _ ((CompletedD.mem_events_input _ req (a req)).mpr hin)
    rw [traceDX_closed R o' ov' a' ctx c fuel req hreq', traceDX_closed R o ov a ctx c fuel req hreq, hraw, ha]

end Determinism

end TurmiteLean.Parity
