import TurmiteLean.Parity.CompletionProvenance

/-!
# Execution erasure: forgetting parity labels while retaining control flow, and answer-independent control
flow of the completed fold

The erasure keeps everything operational and forgets only parity labels: `CurveCache.keys` (the cache's key
list, order and duplicates kept, values dropped); `ShapeC` / `TraceOutcomeC.shape` (the outcome's constructor
and location — the hit state, the core-anchor cell and side, the E state, closure, and the exhausted state
WITH its step count — the value dropped); `TraceResult.erase` (shape, the recorded path, the cache keys);
`Completed.erase` (the erased raw result, the raw geometry/visitedness transcript with its answers, the
request without its answer, the augmented cache's keys); `ReceiptX.erase` (context, budget, keys before, the
erased result — the request's position is its receipt); `Event.erase` (a question kept with its answer, an
input reduced to its request); `eraseFold`. All are functions of operational data: no actual history and no
semantic component membership enter.

**The cache relation** (`lookup_none_iff_keys`, `lookup_present_iff_keys`, `lookup_none_of_keys_eq`,
`lookup_present_of_keys_eq`): equal key lists give equivalent lookup presence or absence even when the
looked-up values differ; `keys_insert` derives the key list of an insertion.

**Answer-independent control flow.** `traceFromCQ_erase` / `traceCQ_erase` / `traceC_erase`: for a fixed
record, oracles, context and budget, two initial caches with EQUAL KEY LISTS give the same erased raw result
and the SAME transcript — the possible normalisation rotor question before an immediate hit included — and
equal resulting key lists; `traceCX_erase`: the same for the completed step under ARBITRARY answer functions
(the request is a function of the erased raw result, `requestOf_of_erase`); `foldX_erase` /
`foldX_answer_indep`: changing the parity-answer function preserves the erased execution — the ordered
request list (`foldX_requests_indep`), the observed paths (`foldX_paths_indep`), the geometry/visitedness
transcripts (`foldX_transcripts_indep`), the erased outcome shapes (`foldX_shapes_indep`, exhaustion kept
explicit with its state and step count), the receipt structure (`foldX_structure_indep`), the final cache
keys (`foldX_keys_indep`) and the erased event transcript (`foldX_events_indep`). The induction derives the
equality of each next key list from the preceding step; nothing assumes that the evolving caches agree, and
nothing assumes answer correctness or agreement between the two answer functions' values. The result concerns
dependence on parity answers only: the schedule may still depend on the record, its stored parity fields,
the geometry and visitedness answers, the supplied contexts and the budgets.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Structural projections -/

/-- The erased outcome: constructor and location, parity label dropped; exhaustion keeps its state and step
count. -/
inductive ShapeC where
  | cacheHit (e : LatticeHalfEdge)
  | foundCoreAnchor (w : Cell) (k : Side)
  | foundDecisionAnchor (e : LatticeHalfEdge)
  | closedWithoutAnchor
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

def TraceOutcomeC.shape : TraceOutcomeC → ShapeC
  | .cacheHit e _ => .cacheHit e
  | .foundCoreAnchor w k _ => .foundCoreAnchor w k
  | .foundDecisionAnchor e _ => .foundDecisionAnchor e
  | .closedWithoutAnchor => .closedWithoutAnchor
  | .exhausted e s => .exhausted e s

theorem shape_closed_iff (oc : TraceOutcomeC) :
    oc.shape = .closedWithoutAnchor ↔ oc = .closedWithoutAnchor := by
  cases oc <;> simp [TraceOutcomeC.shape]

/-- The key list of a cache: order and duplicates kept, labels dropped. -/
def CurveCache.keys (c : CurveCache) : List LatticeHalfEdge := c.entries.map Prod.fst

theorem keys_map_fst : ∀ (keys : List LatticeHalfEdge) (v : Parity),
    (keys.map (fun k => (k, v))).map Prod.fst = keys
  | [], _ => rfl
  | k :: rest, v => by rw [List.map_cons, List.map_cons, keys_map_fst rest v]

/-- The key list of an insertion: the inserted keys in order, then the old keys. -/
theorem CurveCache.keys_insert (c : CurveCache) (keys : List LatticeHalfEdge) (v : Parity) :
    (c.insert keys v).keys = keys ++ c.keys := by
  show ((keys.map (fun k => (k, v)) ++ c.entries).map Prod.fst) = keys ++ c.entries.map Prod.fst
  rw [List.map_append, keys_map_fst]

/-! ## The cache relation: presence depends on the keys alone -/

theorem lookupList_none_iff : ∀ (l : List (LatticeHalfEdge × Parity)) (e : LatticeHalfEdge),
    CurveCache.lookupList l e = none ↔ e ∉ l.map Prod.fst
  | [], e => by
    constructor
    · intro _ h; cases h
    · intro _; rfl
  | (k, v) :: rest, e => by
    unfold CurveCache.lookupList
    rw [List.map_cons, List.mem_cons]
    by_cases hk : k = e
    · simp only [hk, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; exact absurd (Or.inl (by trivial)) h
    · simp only [hk, ↓reduceIte]
      rw [lookupList_none_iff rest e]
      constructor
      · intro h h'
        rcases h' with h' | h'
        · exact hk h'.symm
        · exact h h'
      · intro h h'
        exact h (Or.inr h')

theorem CurveCache.lookup_none_iff_keys (c : CurveCache) (e : LatticeHalfEdge) : c.lookup e = none ↔ e ∉ c.keys :=
  lookupList_none_iff c.entries e

theorem CurveCache.lookup_present_iff_keys (c : CurveCache) (e : LatticeHalfEdge) :
    (∃ v, c.lookup e = some v) ↔ e ∈ c.keys := by
  constructor
  · rintro ⟨v, hv⟩
    apply Classical.byContradiction
    intro hne
    have h := (CurveCache.lookup_none_iff_keys c e).mpr hne
    rw [hv] at h
    cases h
  · intro h
    cases hl : c.lookup e with
    | none => exact absurd h ((CurveCache.lookup_none_iff_keys c e).mp hl)
    | some v => exact ⟨v, rfl⟩

/-- **Equal key lists give equivalent lookup absence.** -/
theorem lookup_none_of_keys_eq {c c' : CurveCache} (hk : c.keys = c'.keys) (e : LatticeHalfEdge) :
    c.lookup e = none ↔ c'.lookup e = none := by
  rw [CurveCache.lookup_none_iff_keys, CurveCache.lookup_none_iff_keys, hk]

/-- **Equal key lists give equivalent lookup presence**, whatever the looked-up values. -/
theorem lookup_present_of_keys_eq {c c' : CurveCache} (hk : c.keys = c'.keys) (e : LatticeHalfEdge) :
    (∃ v, c.lookup e = some v) ↔ (∃ v, c'.lookup e = some v) := by
  rw [CurveCache.lookup_present_iff_keys, CurveCache.lookup_present_iff_keys, hk]

/-! ## Erased results -/

/-- The erased trace result: the outcome's shape, the recorded path, the cache's keys. -/
structure ErasedResult where
  shape : ShapeC
  path : List LatticeHalfEdge
  keys : List LatticeHalfEdge

def TraceResult.erase (r : TraceResult) : ErasedResult := ⟨r.outcome.shape, r.path, r.cache.keys⟩

/-- The request is a function of the erased raw result (closure is a shape, the path is kept). -/
theorem requestOf_closed_nil (r : TraceResult) (h : r.outcome = .closedWithoutAnchor) (he : r.path.getLast? = none) :
    requestOf r = none := by
  have hc : (r.outcome = TraceOutcomeC.closedWithoutAnchor) = True := eq_true h
  simp only [requestOf, hc, ↓reduceIte, he]

theorem requestOf_of_erase (r r' : TraceResult) (h : r.erase = r'.erase) : requestOf r = requestOf r' := by
  have hs : r.outcome.shape = r'.outcome.shape := congrArg ErasedResult.shape h
  have hp : r.path = r'.path := congrArg ErasedResult.path h
  by_cases hc : r.outcome = .closedWithoutAnchor
  · have hc' : r'.outcome = .closedWithoutAnchor := by
      rw [← shape_closed_iff, ← hs, shape_closed_iff]
      exact hc
    cases hl : r.path.getLast? with
    | none =>
      rw [requestOf_closed_nil r hc hl, requestOf_closed_nil r' hc' (by rw [← hp]; exact hl)]
    | some e =>
      rw [requestOf_closed r hc e hl, requestOf_closed r' hc' e (by rw [← hp]; exact hl), hp]
  · have hc' : r'.outcome ≠ .closedWithoutAnchor := by
      intro h'
      apply hc
      rw [← shape_closed_iff, hs, shape_closed_iff]
      exact h'
    rw [requestOf_not_closed r hc, requestOf_not_closed r' hc']

/-! ## The trace under caches with equal key lists -/

section Trace
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) (c c' : CurveCache)

/-- **Answer-independent raw control flow.** Caches with equal key lists give the same erased result (shape,
path and resulting keys) and the same transcript at every state. -/
theorem traceFromCQ_erase (hk : c.keys = c'.keys) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).1.erase = (traceFromCQ R o ov ctx e₀ c' fuel e steps path).1.erase ∧
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).2 = (traceFromCQ R o ov ctx e₀ c' fuel e steps path).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · have hl' : c'.lookup e = none := (lookup_none_of_keys_eq hk e).mp hl
      by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c 0 e steps path hl hE, traceFromCQ_E R o ov ctx e₀ c' 0 e steps path hl' hE]
        refine ⟨?_, rfl⟩
        simp only [TraceResult.erase, CurveCache.keys_insert, hk]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          rw [traceFromCQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp,
            traceFromCQ_zero_none R o ov ctx e₀ c' e steps path qs hl' hE hp]
          refine ⟨?_, rfl⟩
          simp only [TraceResult.erase, hk]
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp,
            traceFromCQ_found R o ov ctx e₀ c' 0 e steps path v' qs hl' hE hp]
          refine ⟨?_, rfl⟩
          simp only [TraceResult.erase, CurveCache.keys_insert, hk]
    · obtain ⟨v', hl'⟩ := (lookup_present_of_keys_eq hk e).mp ⟨v, hl⟩
      rw [traceFromCQ_hit R o ov ctx e₀ c 0 e steps path v hl, traceFromCQ_hit R o ov ctx e₀ c' 0 e steps path v' hl']
      refine ⟨?_, rfl⟩
      simp only [TraceResult.erase, TraceOutcomeC.shape, CurveCache.keys_insert, hk]
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · have hl' : c'.lookup e = none := (lookup_none_of_keys_eq hk e).mp hl
      by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromCQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromCQ_E R o ov ctx e₀ c' (fuel + 1) e steps path hl' hE]
        refine ⟨?_, rfl⟩
        simp only [TraceResult.erase, CurveCache.keys_insert, hk]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          by_cases hc : (traceStepQ R o e).1 = e₀
          · rw [traceFromCQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hc,
              traceFromCQ_succ_closed R o ov ctx e₀ c' fuel e steps path qs hl' hE hp hc]
            refine ⟨?_, rfl⟩
            simp only [TraceResult.erase, hk]
          · rw [traceFromCQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hc,
              traceFromCQ_succ_cont R o ov ctx e₀ c' fuel e steps path qs hl' hE hp hc]
            obtain ⟨ih1, ih2⟩ := ih (traceStepQ R o e).1 (steps + 1) (e :: path)
            refine ⟨ih1, ?_⟩
            show _ ++ _ ++ _ = _ ++ _ ++ _
            rw [ih2]
        | some v' =>
          rw [traceFromCQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp,
            traceFromCQ_found R o ov ctx e₀ c' (fuel + 1) e steps path v' qs hl' hE hp]
          refine ⟨?_, rfl⟩
          simp only [TraceResult.erase, CurveCache.keys_insert, hk]
    · obtain ⟨v', hl'⟩ := (lookup_present_of_keys_eq hk e).mp ⟨v, hl⟩
      rw [traceFromCQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromCQ_hit R o ov ctx e₀ c' (fuel + 1) e steps path v' hl']
      refine ⟨?_, rfl⟩
      simp only [TraceResult.erase, TraceOutcomeC.shape, CurveCache.keys_insert, hk]

/-- The public instrumented tracer: the same erased result and the same transcript (the normalisation
question included) on caches with equal key lists. -/
theorem traceCQ_erase (hk : c.keys = c'.keys) (fuel : Nat) :
    (traceCQ R o ov ctx c fuel).1.erase = (traceCQ R o ov ctx c' fuel).1.erase ∧
    (traceCQ R o ov ctx c fuel).2 = (traceCQ R o ov ctx c' fuel).2 := by
  obtain ⟨h1, h2⟩ := traceFromCQ_erase R o ov ctx (normaliseQ R o ctx.start).1 c c' hk fuel
    (normaliseQ R o ctx.start).1 0 []
  refine ⟨h1, ?_⟩
  show (normaliseQ R o ctx.start).2 ++ _ = (normaliseQ R o ctx.start).2 ++ _
  rw [h2]

theorem traceC_erase (hk : c.keys = c'.keys) (fuel : Nat) :
    (traceC R o ov ctx c fuel).erase = (traceC R o ov ctx c' fuel).erase := by
  rw [← traceCQ_fst, ← traceCQ_fst]
  exact (traceCQ_erase R o ov ctx c c' hk fuel).1

end Trace

/-! ## Erased events, completed steps, receipts and the fold -/

/-- An erased event: a question with its answer, or a request without its answer. -/
inductive ErasedEvent where
  | query (q : Query)
  | input (req : ParityRequest)

def Event.erase : Event → ErasedEvent
  | .query q => .query q
  | .input req _ => .input req

def erasedInputEvents : Option ParityRequest → List ErasedEvent
  | some req => [.input req]
  | none => []

theorem inputEvents_erase (x : Option (ParityRequest × Parity)) :
    (inputEvents x).map Event.erase = erasedInputEvents (x.map Prod.fst) := by
  cases x with
  | none => rfl
  | some p => obtain ⟨req, v⟩ := p; rfl

/-- The erased completed step: erased raw result, the raw transcript, the request, the augmented keys. -/
structure ErasedCompleted where
  raw : ErasedResult
  transcript : List Query
  request : Option ParityRequest
  keys : List LatticeHalfEdge

def Completed.erase (r : Completed) : ErasedCompleted := ⟨r.raw.erase, r.transcript, r.input.map Prod.fst, r.cache.keys⟩

/-- The events of an erased step: its questions, then its request. -/
def ErasedCompleted.events (er : ErasedCompleted) : List ErasedEvent :=
  er.transcript.map ErasedEvent.query ++ erasedInputEvents er.request

theorem Completed.events_erase (r : Completed) : r.events.map Event.erase = r.erase.events := by
  unfold Completed.events ErasedCompleted.events
  rw [List.map_append, List.map_map, inputEvents_erase]
  rfl

theorem events_erase_of_erase {r r' : Completed} (h : r.erase = r'.erase) :
    r.events.map Event.erase = r'.events.map Event.erase := by
  rw [Completed.events_erase, Completed.events_erase, h]

/-- The requests of a step are a function of its erasure. -/
def requestsOfErased : Option ParityRequest → List ParityRequest
  | some req => [req]
  | none => []

theorem requests_erase (r : Completed) : r.requests = requestsOfErased r.erase.request := by
  show requestsOfInput r.input = requestsOfErased (r.input.map Prod.fst)
  cases r.input with
  | none => rfl
  | some p => obtain ⟨req, v⟩ := p; rfl

/-- The erased receipt: context, budget, keys before, the erased result (its position is the receipt's). -/
structure ErasedReceipt where
  ctx : DecisionContext
  fuel : Nat
  keysBefore : List LatticeHalfEdge
  result : ErasedCompleted

def ReceiptX.erase (rc : ReceiptX) : ErasedReceipt := ⟨rc.ctx, rc.fuel, rc.cacheBefore.keys, rc.result.erase⟩

/-- The requests of erased receipts, in order. -/
def ErasedReceipt.requests : List ErasedReceipt → List ParityRequest
  | [] => []
  | er :: ers => requestsOfErased er.result.request ++ ErasedReceipt.requests ers

theorem receipts_requests_erase : ∀ (rs : List ReceiptX),
    ReceiptX.requests rs = ErasedReceipt.requests (rs.map ReceiptX.erase)
  | [] => rfl
  | rc :: rs => by
    show rc.result.requests ++ ReceiptX.requests rs = requestsOfErased (ReceiptX.erase rc).result.request ++ _
    rw [receipts_requests_erase rs, requests_erase]
    rfl

/-- The erased execution of a fold result. -/
def eraseFold (x : List ReceiptX × CurveCache × List Event) : List ErasedReceipt × List LatticeHalfEdge × List ErasedEvent :=
  (x.1.map ReceiptX.erase, x.2.1.keys, x.2.2.map Event.erase)

section Step
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c c' : CurveCache) (fuel : Nat)

/-- **Answer-independent completed step.** Caches with equal key lists and ARBITRARY answer functions give
the same erased completed result; in particular the same request and equal augmented key lists. -/
theorem traceCX_erase (hk : c.keys = c'.keys) (a a' : ParityRequest → Parity) :
    (traceCX R o ov a ctx c fuel).erase = (traceCX R o ov a' ctx c' fuel).erase := by
  obtain ⟨hres, htr⟩ := traceCQ_erase R o ov ctx c c' hk fuel
  have hreq := requestOf_of_erase _ _ hres
  have hkeys : (traceCQ R o ov ctx c fuel).1.cache.keys = (traceCQ R o ov ctx c' fuel).1.cache.keys :=
    congrArg ErasedResult.keys hres
  cases hr : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none =>
    have hr' : requestOf (traceCQ R o ov ctx c' fuel).1 = none := by
      rw [← hreq]
      exact hr
    rw [traceCX_open R o ov a ctx c fuel hr, traceCX_open R o ov a' ctx c' fuel hr']
    show (⟨(traceCQ R o ov ctx c fuel).1.erase, (traceCQ R o ov ctx c fuel).2, none,
        (traceCQ R o ov ctx c fuel).1.cache.keys⟩ : ErasedCompleted) =
      ⟨(traceCQ R o ov ctx c' fuel).1.erase, (traceCQ R o ov ctx c' fuel).2, none,
        (traceCQ R o ov ctx c' fuel).1.cache.keys⟩
    rw [hres, htr, hkeys]
  | some req =>
    have hr' : requestOf (traceCQ R o ov ctx c' fuel).1 = some req := by
      rw [← hreq]
      exact hr
    rw [traceCX_closed R o ov a ctx c fuel req hr, traceCX_closed R o ov a' ctx c' fuel req hr']
    show (⟨(traceCQ R o ov ctx c fuel).1.erase, (traceCQ R o ov ctx c fuel).2, some req,
        ((traceCQ R o ov ctx c fuel).1.cache.insert req.path (a req)).keys⟩ : ErasedCompleted) =
      ⟨(traceCQ R o ov ctx c' fuel).1.erase, (traceCQ R o ov ctx c' fuel).2, some req,
        ((traceCQ R o ov ctx c' fuel).1.cache.insert req.path (a' req)).keys⟩
    rw [hres, htr, CurveCache.keys_insert, CurveCache.keys_insert, hkeys]

end Step

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity)

/-- **Answer-independent control flow of the fold.** For a fixed record, oracles, contexts and budgets, two
initial caches with equal key lists and two arbitrary answer functions give the same erased receipts, the
same final key list and the same erased event transcript; the key list passed to each next context is
derived from the preceding step. -/
theorem foldX_erase : ∀ (items : List (DecisionContext × Nat)) (c c' : CurveCache), c.keys = c'.keys →
    (foldX R o ov a items c).1.map ReceiptX.erase = (foldX R o ov a' items c').1.map ReceiptX.erase ∧
    (foldX R o ov a items c).2.1.keys = (foldX R o ov a' items c').2.1.keys ∧
    (foldX R o ov a items c).2.2.map Event.erase = (foldX R o ov a' items c').2.2.map Event.erase := by
  intro items
  induction items with
  | nil =>
    intro c c' hk
    exact ⟨rfl, hk, rfl⟩
  | cons x rest ih =>
    intro c c' hk
    obtain ⟨ctx, fuel⟩ := x
    have hx := traceCX_erase R o ov ctx c c' fuel hk a a'
    have hkx : (traceCX R o ov a ctx c fuel).cache.keys = (traceCX R o ov a' ctx c' fuel).cache.keys :=
      congrArg ErasedCompleted.keys hx
    obtain ⟨ih1, ih2, ih3⟩ := ih (traceCX R o ov a ctx c fuel).cache (traceCX R o ov a' ctx c' fuel).cache hkx
    rw [foldX_cons, foldX_cons]
    refine ⟨?_, ih2, ?_⟩
    · rw [List.map_cons, List.map_cons, ih1]
      show (⟨ctx, fuel, c.keys, (traceCX R o ov a ctx c fuel).erase⟩ : ErasedReceipt) :: _ =
        ⟨ctx, fuel, c'.keys, (traceCX R o ov a' ctx c' fuel).erase⟩ :: _
      rw [hk, hx]
    · rw [List.map_append, List.map_append, ih3, events_erase_of_erase hx]

/-- The same, as one equation on the erased execution. -/
theorem foldX_erase_eq (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    eraseFold (foldX R o ov a items c) = eraseFold (foldX R o ov a' items c') := by
  obtain ⟨h1, h2, h3⟩ := foldX_erase R o ov a a' items c c' hk
  show (_, _, _) = (_, _, _)
  rw [h1, h2, h3]

/-- **Changing the parity-answer function preserves the erased execution** (same initial cache). -/
theorem foldX_answer_indep (items : List (DecisionContext × Nat)) (c : CurveCache) :
    eraseFold (foldX R o ov a items c) = eraseFold (foldX R o ov a' items c) :=
  foldX_erase_eq R o ov a a' items c c rfl

/-- The ordered request list is answer-independent. -/
theorem foldX_requests_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    ReceiptX.requests (foldX R o ov a items c).1 = ReceiptX.requests (foldX R o ov a' items c').1 := by
  rw [receipts_requests_erase, receipts_requests_erase, (foldX_erase R o ov a a' items c c' hk).1]

/-- The observed raw paths are answer-independent. -/
theorem foldX_paths_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).1.map (fun rc => rc.result.raw.path) =
      (foldX R o ov a' items c').1.map (fun rc => rc.result.raw.path) := by
  have h := congrArg (List.map (fun er : ErasedReceipt => er.result.raw.path)) (foldX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The geometry/visitedness transcripts are answer-independent. -/
theorem foldX_transcripts_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).1.map (fun rc => rc.result.transcript) =
      (foldX R o ov a' items c').1.map (fun rc => rc.result.transcript) := by
  have h := congrArg (List.map (fun er : ErasedReceipt => er.result.transcript)) (foldX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The erased outcome shapes (exhaustion explicit, with its state and step count) are answer-independent. -/
theorem foldX_shapes_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).1.map (fun rc => rc.result.raw.outcome.shape) =
      (foldX R o ov a' items c').1.map (fun rc => rc.result.raw.outcome.shape) := by
  have h := congrArg (List.map (fun er : ErasedReceipt => er.result.raw.shape)) (foldX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The receipt structure (contexts, budgets, keys before) is answer-independent. -/
theorem foldX_structure_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) =
      (foldX R o ov a' items c').1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) := by
  have h := congrArg (List.map (fun er : ErasedReceipt => (er.ctx, er.fuel, er.keysBefore)))
    (foldX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The final cache keys are answer-independent. -/
theorem foldX_keys_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).2.1.keys = (foldX R o ov a' items c').2.1.keys :=
  (foldX_erase R o ov a a' items c c' hk).2.1

/-- The erased event transcript (questions with their answers, requests in position) is answer-independent. -/
theorem foldX_events_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldX R o ov a items c).2.2.map Event.erase = (foldX R o ov a' items c').2.2.map Event.erase :=
  (foldX_erase R o ov a a' items c c' hk).2.2

end Fold

end TurmiteLean.Parity
