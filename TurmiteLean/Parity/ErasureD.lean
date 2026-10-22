import TurmiteLean.Parity.CompletionFoldD
import TurmiteLean.Parity.Erasure

/-!
# Execution erasure of the D-aware fold: forgetting parity labels while retaining control flow, and
answer-independent control flow of the completed D-aware fold

The erasure keeps everything operational and forgets only parity labels: `ShapeD` / `TraceOutcomeD.shape`
(the outcome's constructor and location — the hit state, the core-anchor cell and side, the E state, the D
STATE WITH ITS ENDPOINT WITNESS, closure, and the exhausted state with its step count — the value dropped);
`TraceResultD.erase` (shape, the recorded path, the cache keys — `CurveCache.keys`, order and duplicates
kept); `CompletedD.erase` (the erased raw result, the raw geometry/visitedness transcript with its answers,
the request without its answer, the augmented cache's keys); `ReceiptDX.erase`; `eraseFoldD`. The erased
event type `ErasedEvent` and `Event.erase` are reused. All are functions of operational data.

**Answer-independent control flow.** `traceFromDQ_erase` / `traceDQ_erase` / `traceD_erase`: for a fixed
record, oracles, context and budget, two initial caches with EQUAL KEY LISTS give the same erased raw result
(the D state and witness included) and the SAME transcript — the normalisation question, the probes and the
shared tile reads, at zero fuel included — and equal resulting key lists: the D-aware execution's erased
behaviour depends on cache-key presence, not on cached label values. `traceDX_erase`: the same for the
completed step under ARBITRARY answer functions (the request is a function of the erased raw result,
`requestOfD_of_erase`); `foldDX_erase` / `foldDX_answer_indep`: changing the parity-answer function preserves
the erased execution — the ordered request list (`foldDX_requests_indep`), the observed paths
(`foldDX_paths_indep`), the query transcripts (`foldDX_transcripts_indep`), the erased outcome shapes with
their D states and witnesses and the explicit exhaustion data (`foldDX_shapes_indep`), the receipt structure
(`foldDX_structure_indep`), the final cache keys (`foldDX_keys_indep`) and the erased event transcript
(`foldDX_events_indep`). The induction derives the equality of each next key list from the preceding step;
nothing assumes that the evolving caches agree, and nothing assumes answer correctness.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Structural projections -/

/-- The erased D-aware outcome: constructor and location, parity label dropped; the D state keeps its endpoint
witness; exhaustion keeps its state and step count. -/
inductive ShapeD where
  | cacheHit (e : LatticeHalfEdge)
  | foundCoreAnchor (w : Cell) (k : Side)
  | foundDecisionAnchor (e : LatticeHalfEdge)
  | foundAxis (e : LatticeHalfEdge) (which : AxisEnd)
  | closedWithoutAnchor
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

def TraceOutcomeD.shape : TraceOutcomeD → ShapeD
  | .cacheHit e _ => .cacheHit e
  | .foundCoreAnchor w k _ => .foundCoreAnchor w k
  | .foundDecisionAnchor e _ => .foundDecisionAnchor e
  | .foundAxis e w => .foundAxis e w
  | .closedWithoutAnchor => .closedWithoutAnchor
  | .exhausted e s => .exhausted e s

theorem shapeD_closed_iff (oc : TraceOutcomeD) :
    oc.shape = .closedWithoutAnchor ↔ oc = .closedWithoutAnchor := by
  cases oc <;> simp [TraceOutcomeD.shape]

/-- The erased D-aware trace result: the outcome's shape, the recorded path, the cache's keys. -/
structure ErasedResultD where
  shape : ShapeD
  path : List LatticeHalfEdge
  keys : List LatticeHalfEdge

def TraceResultD.erase (r : TraceResultD) : ErasedResultD := ⟨r.outcome.shape, r.path, r.cache.keys⟩

/-- The request is a function of the erased raw result (closure is a shape, the path is kept). -/
theorem requestOfD_closed_nil (r : TraceResultD) (h : r.outcome = .closedWithoutAnchor) (he : r.path.getLast? = none) :
    requestOfD r = none := by
  have hc : (r.outcome = TraceOutcomeD.closedWithoutAnchor) = True := eq_true h
  simp only [requestOfD, hc, ↓reduceIte, he]

theorem requestOfD_of_erase (r r' : TraceResultD) (h : r.erase = r'.erase) : requestOfD r = requestOfD r' := by
  have hs : r.outcome.shape = r'.outcome.shape := congrArg ErasedResultD.shape h
  have hp : r.path = r'.path := congrArg ErasedResultD.path h
  by_cases hc : r.outcome = .closedWithoutAnchor
  · have hc' : r'.outcome = .closedWithoutAnchor := by
      rw [← shapeD_closed_iff, ← hs, shapeD_closed_iff]
      exact hc
    cases hl : r.path.getLast? with
    | none =>
      rw [requestOfD_closed_nil r hc hl, requestOfD_closed_nil r' hc' (by rw [← hp]; exact hl)]
    | some e =>
      rw [requestOfD_closed r hc e hl, requestOfD_closed r' hc' e (by rw [← hp]; exact hl), hp]
  · have hc' : r'.outcome ≠ .closedWithoutAnchor := by
      intro h'
      apply hc
      rw [← shapeD_closed_iff, hs, shapeD_closed_iff]
      exact h'
    rw [requestOfD_not_closed r hc, requestOfD_not_closed r' hc']

/-! ## The D-aware trace under caches with equal key lists -/

section Trace
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) (c c' : CurveCache)

/-- **Answer-independent raw control flow.** Caches with equal key lists give the same erased result (shape
with its D witness, path and resulting keys) and the same transcript at every state. -/
theorem traceFromDQ_erase (hk : c.keys = c'.keys) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromDQ R o ov ctx e₀ c fuel e steps path).1.erase = (traceFromDQ R o ov ctx e₀ c' fuel e steps path).1.erase ∧
    (traceFromDQ R o ov ctx e₀ c fuel e steps path).2 = (traceFromDQ R o ov ctx e₀ c' fuel e steps path).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · have hl' : c'.lookup e = none := (lookup_none_of_keys_eq hk e).mp hl
      by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE, traceFromDQ_E R o ov ctx e₀ c' 0 e steps path hl' hE]
        refine ⟨?_, rfl⟩
        simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs,
              traceFromDQ_axisSelf R o ov ctx e₀ c' 0 e steps path qs hl' hE hp hs]
            refine ⟨?_, rfl⟩
            simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht,
                traceFromDQ_axisMate R o ov ctx e₀ c' 0 e steps path qs hl' hE hp hs ht]
              refine ⟨?_, rfl⟩
              simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
            · rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht,
                traceFromDQ_zero_none R o ov ctx e₀ c' e steps path qs hl' hE hp hs ht]
              refine ⟨?_, rfl⟩
              simp only [TraceResultD.erase, hk]
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp,
            traceFromDQ_found R o ov ctx e₀ c' 0 e steps path v' qs hl' hE hp]
          refine ⟨?_, rfl⟩
          simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
    · obtain ⟨v', hl'⟩ := (lookup_present_of_keys_eq hk e).mp ⟨v, hl⟩
      rw [traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl, traceFromDQ_hit R o ov ctx e₀ c' 0 e steps path v' hl']
      refine ⟨?_, rfl⟩
      simp only [TraceResultD.erase, TraceOutcomeD.shape, CurveCache.keys_insert, hk]
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · have hl' : c'.lookup e = none := (lookup_none_of_keys_eq hk e).mp hl
      by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromDQ_E R o ov ctx e₀ c' (fuel + 1) e steps path hl' hE]
        refine ⟨?_, rfl⟩
        simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs,
              traceFromDQ_axisSelf R o ov ctx e₀ c' (fuel + 1) e steps path qs hl' hE hp hs]
            refine ⟨?_, rfl⟩
            simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht,
                traceFromDQ_axisMate R o ov ctx e₀ c' (fuel + 1) e steps path qs hl' hE hp hs ht]
              refine ⟨?_, rfl⟩
              simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
            · by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc,
                  traceFromDQ_succ_closed R o ov ctx e₀ c' fuel e steps path qs hl' hE hp hs ht hc]
                refine ⟨?_, rfl⟩
                simp only [TraceResultD.erase, hk]
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc,
                  traceFromDQ_succ_cont R o ov ctx e₀ c' fuel e steps path qs hl' hE hp hs ht hc]
                obtain ⟨ih1, ih2⟩ := ih (cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩) (steps + 1) (e :: path)
                refine ⟨ih1, ?_⟩
                show _ ++ _ ++ _ = _ ++ _ ++ _
                rw [ih2]
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp,
            traceFromDQ_found R o ov ctx e₀ c' (fuel + 1) e steps path v' qs hl' hE hp]
          refine ⟨?_, rfl⟩
          simp only [TraceResultD.erase, CurveCache.keys_insert, hk]
    · obtain ⟨v', hl'⟩ := (lookup_present_of_keys_eq hk e).mp ⟨v, hl⟩
      rw [traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl,
        traceFromDQ_hit R o ov ctx e₀ c' (fuel + 1) e steps path v' hl']
      refine ⟨?_, rfl⟩
      simp only [TraceResultD.erase, TraceOutcomeD.shape, CurveCache.keys_insert, hk]

/-- The public instrumented D-aware tracer: the same erased result and the same transcript (the normalisation
question included) on caches with equal key lists. -/
theorem traceDQ_erase (hk : c.keys = c'.keys) (fuel : Nat) :
    (traceDQ R o ov ctx c fuel).1.erase = (traceDQ R o ov ctx c' fuel).1.erase ∧
    (traceDQ R o ov ctx c fuel).2 = (traceDQ R o ov ctx c' fuel).2 := by
  obtain ⟨h1, h2⟩ := traceFromDQ_erase R o ov ctx (normaliseQ R o ctx.start).1 c c' hk fuel
    (normaliseQ R o ctx.start).1 0 []
  refine ⟨h1, ?_⟩
  show (normaliseQ R o ctx.start).2 ++ _ = (normaliseQ R o ctx.start).2 ++ _
  rw [h2]

theorem traceD_erase (hk : c.keys = c'.keys) (fuel : Nat) :
    (traceD R o ov ctx c fuel).erase = (traceD R o ov ctx c' fuel).erase := by
  rw [← traceDQ_fst, ← traceDQ_fst]
  exact (traceDQ_erase R o ov ctx c c' hk fuel).1

end Trace

/-! ## Erased completed steps, receipts and the fold -/

/-- The erased completed D-aware step: erased raw result, the raw transcript, the request, the augmented
keys. -/
structure ErasedCompletedD where
  raw : ErasedResultD
  transcript : List Query
  request : Option ParityRequest
  keys : List LatticeHalfEdge

def CompletedD.erase (r : CompletedD) : ErasedCompletedD := ⟨r.raw.erase, r.transcript, r.input.map Prod.fst, r.cache.keys⟩

/-- The events of an erased step: its questions, then its request. -/
def ErasedCompletedD.events (er : ErasedCompletedD) : List ErasedEvent :=
  er.transcript.map ErasedEvent.query ++ erasedInputEvents er.request

theorem CompletedD.events_erase (r : CompletedD) : r.events.map Event.erase = r.erase.events := by
  unfold CompletedD.events ErasedCompletedD.events
  rw [List.map_append, List.map_map, inputEvents_erase]
  rfl

theorem eventsD_erase_of_erase {r r' : CompletedD} (h : r.erase = r'.erase) :
    r.events.map Event.erase = r'.events.map Event.erase := by
  rw [CompletedD.events_erase, CompletedD.events_erase, h]

/-- The requests of a step are a function of its erasure. -/
theorem requestsD_erase (r : CompletedD) : r.requests = requestsOfErased r.erase.request := by
  show requestsOfInput r.input = requestsOfErased (r.input.map Prod.fst)
  cases r.input with
  | none => rfl
  | some p => obtain ⟨req, v⟩ := p; rfl

/-- The erased receipt: context, budget, keys before, the erased result (its position is the receipt's). -/
structure ErasedReceiptD where
  ctx : DecisionContext
  fuel : Nat
  keysBefore : List LatticeHalfEdge
  result : ErasedCompletedD

def ReceiptDX.erase (rc : ReceiptDX) : ErasedReceiptD := ⟨rc.ctx, rc.fuel, rc.cacheBefore.keys, rc.result.erase⟩

/-- The requests of erased receipts, in order. -/
def ErasedReceiptD.requests : List ErasedReceiptD → List ParityRequest
  | [] => []
  | er :: ers => requestsOfErased er.result.request ++ ErasedReceiptD.requests ers

theorem receiptsD_requests_erase : ∀ (rs : List ReceiptDX),
    ReceiptDX.requests rs = ErasedReceiptD.requests (rs.map ReceiptDX.erase)
  | [] => rfl
  | rc :: rs => by
    show rc.result.requests ++ ReceiptDX.requests rs = requestsOfErased (ReceiptDX.erase rc).result.request ++ _
    rw [receiptsD_requests_erase rs, requestsD_erase]
    rfl

/-- The erased execution of a D-aware fold result. -/
def eraseFoldD (x : List ReceiptDX × CurveCache × List Event) :
    List ErasedReceiptD × List LatticeHalfEdge × List ErasedEvent :=
  (x.1.map ReceiptDX.erase, x.2.1.keys, x.2.2.map Event.erase)

section Step
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c c' : CurveCache) (fuel : Nat)

/-- **Answer-independent completed step.** Caches with equal key lists and ARBITRARY answer functions give
the same erased completed result; in particular the same request and equal augmented key lists. -/
theorem traceDX_erase (hk : c.keys = c'.keys) (a a' : ParityRequest → Parity) :
    (traceDX R o ov a ctx c fuel).erase = (traceDX R o ov a' ctx c' fuel).erase := by
  obtain ⟨hres, htr⟩ := traceDQ_erase R o ov ctx c c' hk fuel
  have hreq := requestOfD_of_erase _ _ hres
  have hkeys : (traceDQ R o ov ctx c fuel).1.cache.keys = (traceDQ R o ov ctx c' fuel).1.cache.keys :=
    congrArg ErasedResultD.keys hres
  cases hr : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none =>
    have hr' : requestOfD (traceDQ R o ov ctx c' fuel).1 = none := by
      rw [← hreq]
      exact hr
    rw [traceDX_open R o ov a ctx c fuel hr, traceDX_open R o ov a' ctx c' fuel hr']
    show (⟨(traceDQ R o ov ctx c fuel).1.erase, (traceDQ R o ov ctx c fuel).2, none,
        (traceDQ R o ov ctx c fuel).1.cache.keys⟩ : ErasedCompletedD) =
      ⟨(traceDQ R o ov ctx c' fuel).1.erase, (traceDQ R o ov ctx c' fuel).2, none,
        (traceDQ R o ov ctx c' fuel).1.cache.keys⟩
    rw [hres, htr, hkeys]
  | some req =>
    have hr' : requestOfD (traceDQ R o ov ctx c' fuel).1 = some req := by
      rw [← hreq]
      exact hr
    rw [traceDX_closed R o ov a ctx c fuel req hr, traceDX_closed R o ov a' ctx c' fuel req hr']
    show (⟨(traceDQ R o ov ctx c fuel).1.erase, (traceDQ R o ov ctx c fuel).2, some req,
        ((traceDQ R o ov ctx c fuel).1.cache.insert req.path (a req)).keys⟩ : ErasedCompletedD) =
      ⟨(traceDQ R o ov ctx c' fuel).1.erase, (traceDQ R o ov ctx c' fuel).2, some req,
        ((traceDQ R o ov ctx c' fuel).1.cache.insert req.path (a' req)).keys⟩
    rw [hres, htr, CurveCache.keys_insert, CurveCache.keys_insert, hkeys]

end Step

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity)

/-- **Answer-independent control flow of the D-aware fold.** For a fixed record, oracles, contexts and
budgets, two initial caches with equal key lists and two arbitrary answer functions give the same erased
receipts, the same final key list and the same erased event transcript; the key list passed to each next
context is derived from the preceding step. -/
theorem foldDX_erase : ∀ (items : List (DecisionContext × Nat)) (c c' : CurveCache), c.keys = c'.keys →
    (foldDX R o ov a items c).1.map ReceiptDX.erase = (foldDX R o ov a' items c').1.map ReceiptDX.erase ∧
    (foldDX R o ov a items c).2.1.keys = (foldDX R o ov a' items c').2.1.keys ∧
    (foldDX R o ov a items c).2.2.map Event.erase = (foldDX R o ov a' items c').2.2.map Event.erase := by
  intro items
  induction items with
  | nil =>
    intro c c' hk
    exact ⟨rfl, hk, rfl⟩
  | cons x rest ih =>
    intro c c' hk
    obtain ⟨ctx, fuel⟩ := x
    have hx := traceDX_erase R o ov ctx c c' fuel hk a a'
    have hkx : (traceDX R o ov a ctx c fuel).cache.keys = (traceDX R o ov a' ctx c' fuel).cache.keys :=
      congrArg ErasedCompletedD.keys hx
    obtain ⟨ih1, ih2, ih3⟩ := ih (traceDX R o ov a ctx c fuel).cache (traceDX R o ov a' ctx c' fuel).cache hkx
    rw [foldDX_cons, foldDX_cons]
    refine ⟨?_, ih2, ?_⟩
    · rw [List.map_cons, List.map_cons, ih1]
      show (⟨ctx, fuel, c.keys, (traceDX R o ov a ctx c fuel).erase⟩ : ErasedReceiptD) :: _ =
        ⟨ctx, fuel, c'.keys, (traceDX R o ov a' ctx c' fuel).erase⟩ :: _
      rw [hk, hx]
    · rw [List.map_append, List.map_append, ih3, eventsD_erase_of_erase hx]

/-- The same, as one equation on the erased execution. -/
theorem foldDX_erase_eq (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    eraseFoldD (foldDX R o ov a items c) = eraseFoldD (foldDX R o ov a' items c') := by
  obtain ⟨h1, h2, h3⟩ := foldDX_erase R o ov a a' items c c' hk
  show (_, _, _) = (_, _, _)
  rw [h1, h2, h3]

/-- **Changing the parity-answer function preserves the erased execution** (same initial cache). -/
theorem foldDX_answer_indep (items : List (DecisionContext × Nat)) (c : CurveCache) :
    eraseFoldD (foldDX R o ov a items c) = eraseFoldD (foldDX R o ov a' items c) :=
  foldDX_erase_eq R o ov a a' items c c rfl

/-- The ordered request list is answer-independent. -/
theorem foldDX_requests_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    ReceiptDX.requests (foldDX R o ov a items c).1 = ReceiptDX.requests (foldDX R o ov a' items c').1 := by
  rw [receiptsD_requests_erase, receiptsD_requests_erase, (foldDX_erase R o ov a a' items c c' hk).1]

/-- The observed raw paths are answer-independent. -/
theorem foldDX_paths_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).1.map (fun rc => rc.result.raw.path) =
      (foldDX R o ov a' items c').1.map (fun rc => rc.result.raw.path) := by
  have h := congrArg (List.map (fun er : ErasedReceiptD => er.result.raw.path)) (foldDX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The geometry/visitedness transcripts are answer-independent. -/
theorem foldDX_transcripts_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).1.map (fun rc => rc.result.transcript) =
      (foldDX R o ov a' items c').1.map (fun rc => rc.result.transcript) := by
  have h := congrArg (List.map (fun er : ErasedReceiptD => er.result.transcript)) (foldDX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The erased outcome shapes — the D states with their endpoint witnesses and the explicit exhaustion data
included — are answer-independent. -/
theorem foldDX_shapes_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).1.map (fun rc => rc.result.raw.outcome.shape) =
      (foldDX R o ov a' items c').1.map (fun rc => rc.result.raw.outcome.shape) := by
  have h := congrArg (List.map (fun er : ErasedReceiptD => er.result.raw.shape)) (foldDX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The receipt structure (contexts, budgets, keys before) is answer-independent. -/
theorem foldDX_structure_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) =
      (foldDX R o ov a' items c').1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) := by
  have h := congrArg (List.map (fun er : ErasedReceiptD => (er.ctx, er.fuel, er.keysBefore)))
    (foldDX_erase R o ov a a' items c c' hk).1
  rw [List.map_map, List.map_map] at h
  exact h

/-- The final cache keys are answer-independent. -/
theorem foldDX_keys_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).2.1.keys = (foldDX R o ov a' items c').2.1.keys :=
  (foldDX_erase R o ov a a' items c c' hk).2.1

/-- The erased event transcript (questions with their answers, requests in position) is answer-independent. -/
theorem foldDX_events_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (foldDX R o ov a items c).2.2.map Event.erase = (foldDX R o ov a' items c').2.2.map Event.erase :=
  (foldDX_erase R o ov a a' items c c' hk).2.2

end Fold

end TurmiteLean.Parity
