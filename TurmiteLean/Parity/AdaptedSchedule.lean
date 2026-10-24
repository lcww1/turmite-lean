import TurmiteLean.Parity.AdaptedFoldProvenance
import TurmiteLean.Parity.MirrorCompression

/-!
# The reviewed answer-independent request schedule, finite-vector factorisation and mirror-orbit compression
at the new record with the re-entry adapters

`adaptedScheduleD R o ov R′ items := scheduleD R′ (rotorAdapter R o R′) (visAdapter R ov R′) items`: the
reviewed empty-cache D-aware schedule INSTANTIATED at the new record, for fixed R, R′, the ORIGINAL oracles
`o`, `ov` and a supplied (context, budget) list; `adaptedCompressedFold R o ov R′ items w := compressedFold R′
(rotorAdapter R o R′) (visAdapter R ov R′) items w` likewise. No operational definition and no theorem
statement of the reviewed schedule, vector or compression layer is changed; wrappers and supporting proofs
only. The adapters retain the original record and the original external oracles.

* **The schedule** is the request list of the adapted empty-cache fold for EVERY answer function
  (`adaptedScheduleD_eq`); it is named through the empty-cache dummy fold (`adaptedScheduleD_dummy`); it
  consumes the supplied list in order, duplicates and positional budgets included, never deduplicated
  (`adaptedScheduleD_cons`, `adaptedScheduleD_repeat`, `adaptedScheduleD_position`); it is bounded by the
  number of items (`adaptedScheduleD_length`).
* **Fixed-item erasure**, lifted from `ErasureD`: request lists, observed paths, logical transcripts, erased
  outcome shapes (D states with their witnesses, exhaustion data), receipt structure, cache keys and the erased
  event list are independent of the supplied label values (`adaptedFold_requests_indep`,
  `adaptedFold_paths_indep`, `adaptedFold_transcripts_indep`, `adaptedFold_shapes_indep`,
  `adaptedFold_structure_indep`, `adaptedFold_keys_indep`, `adaptedFold_events_indep`, `adaptedFold_erase`);
  the LOGICAL query sequence (`eventQueries`) and the erased UNDERLYING event list and its query sequence
  likewise (`adaptedFold_queries_indep`, `adaptedFoldUnderlying_erase_indep`,
  `adaptedFoldUnderlying_queries_indep`, through the generic `underlyingEvents_erase_congr`). Parity-input
  VALUES remain answer-dependent: the input sequence is the schedule paired with the answer function's own
  values (`adaptedFold_input_sequence`), and two answer functions differing at a scheduled request give
  DIFFERENT full event lists (`adaptedFold_events_answer_dependent`). The independence holds for FIXED items
  and a fixed record; upstream payloads and generated item lists may depend on earlier answers, and no
  answer-independent joint pipeline schedule is claimed.
* **Preparation**, exposed separately: the logical footprint `adaptedPrepFootprint` (the reviewed
  `prepFootprint` at R′ — the events of the adapted empty-cache dummy fold) and the underlying footprint
  `adaptedPrepUnderlying` (its ordered translation into the questions sent to the ORIGINAL oracles); lawful
  original-domain access, the inherited bound, and dummy bookkeeping inputs 0 that need no correctness premise
  (`adaptedPrepFootprint_inputs`, `adaptedPrep_input_sequence`). The completed fold starts from the EMPTY cache,
  never from the dummy fold's (`adaptedCompleted_from_empty`); both phases are accounted chronologically
  (`adaptedChronological`, `adaptedChronologicalUnderlying`: the preparation, THEN the completed fold) with the
  total bound `eventBudgetX items + eventBudgetX items`; preparation events cannot disappear from the total.
* **Finite-vector factorisation and indexing** (`RequestScheduleD`): reconstruction after encoding,
  agreement on the finite schedule suffices, default irrelevance outside it, the correspondence among
  schedule positions, emitted requests, input events, vector coordinates and recorded receipt values, the empty
  schedule, repeated contexts and the Fin bounds. Positional injectivity is a hypothesis wherever it is needed;
  at an actual return it is DERIVED (`AdaptedScheduleCorrectness.lean`).
* **Mirror-orbit compression** (`MirrorCompression`): the round trips (compression after expansion is the
  identity; expansion after compression exactly under `ClassConstant`), exact projection of the compressed
  interface to the adapted empty-cache fold with the decoded expanded vector, receipts, provenance, explicit
  exhaustion, D witnesses, input roots with their scheduled position, compressed coordinate and
  representative; request-event counts are kept distinct from coordinate counts. No factorisation through
  compressed coordinates is claimed for an incompatible answer function. No operational mirror caching.
* **Footprint determinism with explicit transport**, derived in order: agreement on the FIRST preparation's
  UNDERLYING queries; agreement at its logical queries and the same preparation; equal schedules (through the
  reviewed `scheduleD_det`); equal layouts, dimensions and representatives (coordinates through `Fin.cast`);
  `transportVec` / `transportFullVec` along the schedule equality; equal decoded answer functions; agreement
  at the completed fold's logical events (inputs derived from the transported decoded vector); equal receipts,
  final cache, completed execution and underlying events; equal accounting of both phases and of their
  concatenation. Different vectors require their coordinate agreement through the cast, stated explicitly.
  For an authentic handed state the upstream assembly outputs are equal FIRST (`assemble_det`), and the
  schedule and vector transport is performed at that equal state and payload.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Generic helpers: query sequences, the erased translation, receipts' inputs, transports -/

/-- The logical query sequence of an event list: its questions in order, parity inputs dropped. -/
def eventQueries : List Event → List Query
  | [] => []
  | .query q :: evs => q :: eventQueries evs
  | .input _ _ :: evs => eventQueries evs

/-- The questions of an erased event list, in order. -/
def erasedQueries : List ErasedEvent → List Query
  | [] => []
  | .query q :: evs => q :: erasedQueries evs
  | .input _ :: evs => erasedQueries evs

/-- The query sequence is a function of the erased events. -/
theorem eventQueries_eq_erased : ∀ (evs : List Event), eventQueries evs = erasedQueries (evs.map Event.erase)
  | [] => rfl
  | .query q :: evs => by
    show q :: eventQueries evs = q :: erasedQueries (evs.map Event.erase)
    rw [eventQueries_eq_erased evs]
  | .input _ _ :: evs => eventQueries_eq_erased evs

theorem mem_eventQueries : ∀ (evs : List Event) (q : Query), q ∈ eventQueries evs ↔ Event.query q ∈ evs
  | [], q => by
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | .query q' :: evs, q => by
    show q ∈ q' :: eventQueries evs ↔ Event.query q ∈ Event.query q' :: evs
    rw [List.mem_cons, List.mem_cons, mem_eventQueries evs q]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Event.query h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Event.query.inj h)
      · exact Or.inr h
  | .input req v :: evs, q => by
    show q ∈ eventQueries evs ↔ Event.query q ∈ Event.input req v :: evs
    rw [List.mem_cons, mem_eventQueries evs q]
    constructor
    · intro h
      exact Or.inr h
    · rintro (h | h)
      · cases h
      · exact h

theorem eventQueries_lawful (R' : StoredArcState) (evs : List Event) (h : ∀ ev ∈ evs, ev.Lawful R') :
    ∀ q ∈ eventQueries evs, q.Lawful R' :=
  fun q hq => h (Event.query q) ((mem_eventQueries evs q).mp hq)

/-- A recorded input whose value is the answer function's: its list form is its request paired with that
value. -/
theorem input_toList_values (a : ParityRequest → Parity) (x : Option (ParityRequest × Parity))
    (h : ∀ req v, x = some (req, v) → v = a req) : x.toList = (requestsOfInput x).map (fun req => (req, a req)) := by
  cases x with
  | none => rfl
  | some p =>
    obtain ⟨req, v⟩ := p
    show [(req, v)] = [(req, a req)]
    rw [h req v rfl]

/-- Receipts whose recorded inputs carry the answer function's values: their input sequence is their request
sequence paired with those values. -/
theorem receipts_inputs_values (a : ParityRequest → Parity) : ∀ (rs : List ReceiptDX),
    (∀ rc ∈ rs, ∀ req v, rc.result.input = some (req, v) → v = a req) →
    ReceiptDX.inputs rs = (ReceiptDX.requests rs).map (fun req => (req, a req))
  | [], _ => rfl
  | rc :: rs, h => by
    show rc.result.input.toList ++ ReceiptDX.inputs rs =
      (requestsOfInput rc.result.input ++ ReceiptDX.requests rs).map (fun req => (req, a req))
    rw [List.map_append, input_toList_values a _ (h rc (List.mem_cons_self ..)),
      receipts_inputs_values a rs (fun rc' hrc' => h rc' (List.mem_cons_of_mem _ hrc'))]

/-- **Explicit transport of a full vector** along an equality of request lists, through `Fin.cast`. -/
def transportFullVec {S S' : List ParityRequest} (hS : S' = S) (vec : Fin S.length → Parity) : Fin S'.length → Parity :=
  fun k => vec (Fin.cast (congrArg List.length hS) k)

theorem transportFullVec_decode {S S' : List ParityRequest} (hS : S' = S) (vec : Fin S.length → Parity) :
    decode S' (transportFullVec hS vec) = decode S vec := by
  subst hS
  rfl

theorem transportVec_expand {S S' : List ParityRequest} (hS : S' = S) (w : Fin (cdim S) → Parity) :
    expand S' (transportVec hS w) = transportFullVec hS (expand S w) := by
  subst hS
  rfl

/-- **Dependent coordinates transport along a PROVED equality of request lists**: the compressed coordinate of
a position, cast, is the coordinate of the cast position. -/
theorem coord_transport {S S' : List ParityRequest} (hS : S' = S) (a : Fin S'.length) :
    Fin.cast (congrArg cdim hS) (coord S' a) = coord S (Fin.cast (congrArg List.length hS) a) := by
  subst hS
  rfl

/-- Representatives transport likewise. -/
theorem repFin_transport {S S' : List ParityRequest} (hS : S' = S) (k : Fin (cdim S')) :
    Fin.cast (congrArg List.length hS) (repFin S' k) = repFin S (Fin.cast (congrArg cdim hS) k) := by
  subst hS
  rfl

section Translation
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **The erased translation depends only on the erased logical events**: a logical query's translation is
determined by its requested cell, not by its recorded answer, and input values are erased. -/
theorem underlyingEvents_erase_congr : ∀ (evs evs' : List Event) (h : ∀ ev ∈ evs, ev.Lawful R')
    (h' : ∀ ev ∈ evs', ev.Lawful R'), evs.map Event.erase = evs'.map Event.erase →
    (underlyingEvents R o ov R' evs h).map Event.erase = (underlyingEvents R o ov R' evs' h').map Event.erase
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, he => by cases he
  | _ :: _, [], _, _, he => by cases he
  | .query q :: evs, .query q' :: evs', h, h', he => by
    have he' := List.cons.inj he
    have hq : q = q' := ErasedEvent.query.inj he'.1
    subst hq
    have ih := underlyingEvents_erase_congr evs evs' (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
      (fun ev hev => h' ev (List.mem_cons_of_mem _ hev)) he'.2
    rw [underlyingEvents_query, underlyingEvents_query, List.map_append, List.map_append, ih]
  | .query _ :: _, .input _ _ :: _, _, _, he => by
    have he' := List.cons.inj he
    cases he'.1
  | .input _ _ :: _, .query _ :: _, _, _, he => by
    have he' := List.cons.inj he
    cases he'.1
  | .input req v :: evs, .input req' v' :: evs', h, h', he => by
    have he' := List.cons.inj he
    have hr : req = req' := ErasedEvent.input.inj he'.1
    subst hr
    have ih := underlyingEvents_erase_congr evs evs' (fun ev hev => h ev (List.mem_cons_of_mem _ hev))
      (fun ev hev => h' ev (List.mem_cons_of_mem _ hev)) he'.2
    rw [underlyingEvents_input, underlyingEvents_input, List.map_cons, List.map_cons, ih]
    show ErasedEvent.input req :: _ = ErasedEvent.input req :: _
    rfl

end Translation

/-! ## The schedule at the new record -/

section Schedule
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- The reviewed empty-cache D-aware request schedule INSTANTIATED at the new record with the re-entry
adapters. -/
noncomputable def adaptedScheduleD (items : List (DecisionContext × Nat)) : List ParityRequest :=
  scheduleD R' (rotorAdapter R o R') (visAdapter R ov R') items

theorem adaptedScheduleD_def (items : List (DecisionContext × Nat)) :
    adaptedScheduleD R o ov R' items = scheduleD R' (rotorAdapter R o R') (visAdapter R ov R') items := rfl

/-- **Named through the empty-cache dummy fold**: the requests of the adapted empty-cache fold under the constant
`dummyAnswer` — a naming device, never asserted correct. -/
theorem adaptedScheduleD_dummy (items : List (DecisionContext × Nat)) :
    adaptedScheduleD R o ov R' items = ReceiptDX.requests (adaptedFoldDXFromEmpty R o ov R' dummyAnswer items).1 := rfl

/-- **The schedule is the request list of the adapted empty-cache fold for EVERY answer function.** -/
theorem adaptedScheduleD_eq (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ReceiptDX.requests (adaptedFoldDXFromEmpty R o ov R' a items).1 = adaptedScheduleD R o ov R' items :=
  scheduleD_eq R' (rotorAdapter R o R') (visAdapter R ov R') a items

/-- The schedule has at most one request per supplied item. -/
theorem adaptedScheduleD_length (items : List (DecisionContext × Nat)) :
    (adaptedScheduleD R o ov R' items).length ≤ items.length :=
  scheduleD_length R' (rotorAdapter R o R') (visAdapter R ov R') items

theorem adaptedScheduleD_nil : adaptedScheduleD R o ov R' [] = [] := rfl

/-- **Item order**: the schedule of a nonempty list is the first item's requests at the empty cache, then the
requests of the rest from the augmented cache the first item left — the supplied list is consumed in order. -/
theorem adaptedScheduleD_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) :
    adaptedScheduleD R o ov R' ((ctx, fuel) :: rest) =
      (adaptedTraceDX R o ov R' dummyAnswer ctx CurveCache.empty fuel).requests ++
        ReceiptDX.requests (adaptedFoldDX R o ov R' dummyAnswer rest
          (adaptedTraceDX R o ov R' dummyAnswer ctx CurveCache.empty fuel).cache).1 := rfl

/-- **A repeated context is not deduplicated**: its second occurrence is traced again, from the cache the first
occurrence left, and contributes its own (possibly empty) requests in its own position. -/
theorem adaptedScheduleD_repeat (ctx : DecisionContext) (fuel : Nat) :
    adaptedScheduleD R o ov R' [(ctx, fuel), (ctx, fuel)] =
      (adaptedTraceDX R o ov R' dummyAnswer ctx CurveCache.empty fuel).requests ++
        (adaptedTraceDX R o ov R' dummyAnswer ctx
          (adaptedTraceDX R o ov R' dummyAnswer ctx CurveCache.empty fuel).cache fuel).requests := by
  rw [adaptedScheduleD_cons]
  show _ ++ ((adaptedTraceDX R o ov R' dummyAnswer ctx
    (adaptedTraceDX R o ov R' dummyAnswer ctx CurveCache.empty fuel).cache fuel).requests ++ []) = _
  rw [List.append_nil]

/-- **Positional budgets and order**: the receipt at position j of the adapted empty-cache fold (for ANY answer
function) carries the j-th supplied item — its context and its budget — and its request, when it emits one,
is the schedule entry at position `requestsBeforeD receipts j`. -/
theorem adaptedScheduleD_position (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (j : Nat)
    (rc : ReceiptDX) (hj : (adaptedFoldDXFromEmpty R o ov R' a items).1[j]? = some rc) :
    items[j]? = some (rc.ctx, rc.fuel) ∧
      ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
        (adaptedScheduleD R o ov R' items)[requestsBeforeD (adaptedFoldDXFromEmpty R o ov R' a items).1 j]? = some req := by
  refine ⟨?_, fun req v hin => ?_⟩
  · have h : (adaptedFoldDXFromEmpty R o ov R' a items).1.map (fun rc => (rc.ctx, rc.fuel)) = items :=
      adaptedReceipts_align R o ov R' a items CurveCache.empty
    rw [← h, List.getElem?_map, hj, Option.map_some]
  · have h := requestsD_position _ j rc hj req v hin
    rw [adaptedScheduleD_eq R o ov R' a items] at h
    exact h

end Schedule

/-! ## Fixed-item erasure at the new record -/

section Erasure
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a a' : ParityRequest → Parity)

/-- **Answer-independent control flow of the adapted fold**: two ARBITRARY answer functions, from initial caches
with equal key lists, give the same erased execution — erased receipts (contexts, budgets, keys before,
erased raw results with their D witnesses and exhaustion data, paths, logical transcripts, requests without
values, keys), final keys and erased events. -/
theorem adaptedFold_erase (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    eraseFoldD (adaptedFoldDX R o ov R' a items c) = eraseFoldD (adaptedFoldDX R o ov R' a' items c') :=
  foldDX_erase_eq R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The ordered request lists are answer-independent. -/
theorem adaptedFold_requests_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1 = ReceiptDX.requests (adaptedFoldDX R o ov R' a' items c').1 :=
  foldDX_requests_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The observed paths are answer-independent. -/
theorem adaptedFold_paths_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).1.map (fun rc => rc.result.raw.path) =
      (adaptedFoldDX R o ov R' a' items c').1.map (fun rc => rc.result.raw.path) :=
  foldDX_paths_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The receipts' logical transcripts are answer-independent. -/
theorem adaptedFold_transcripts_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).1.map (fun rc => rc.result.transcript) =
      (adaptedFoldDX R o ov R' a' items c').1.map (fun rc => rc.result.transcript) :=
  foldDX_transcripts_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The erased outcome shapes — D states with their endpoint witnesses and exhaustion data — are
answer-independent. -/
theorem adaptedFold_shapes_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).1.map (fun rc => rc.result.raw.outcome.shape) =
      (adaptedFoldDX R o ov R' a' items c').1.map (fun rc => rc.result.raw.outcome.shape) :=
  foldDX_shapes_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The receipt structure (contexts, budgets, keys before) is answer-independent. -/
theorem adaptedFold_structure_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) =
      (adaptedFoldDX R o ov R' a' items c').1.map (fun rc => (rc.ctx, rc.fuel, rc.cacheBefore.keys)) :=
  foldDX_structure_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The final cache keys are answer-independent. -/
theorem adaptedFold_keys_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).2.1.keys = (adaptedFoldDX R o ov R' a' items c').2.1.keys :=
  foldDX_keys_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- The erased logical event list (questions with their answers, requests in position, values erased) is
answer-independent. -/
theorem adaptedFold_events_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldDX R o ov R' a items c).2.2.map Event.erase = (adaptedFoldDX R o ov R' a' items c').2.2.map Event.erase :=
  foldDX_events_indep R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c c' hk

/-- **The logical query sequence is answer-independent.** -/
theorem adaptedFold_queries_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    eventQueries (adaptedFoldDX R o ov R' a items c).2.2 = eventQueries (adaptedFoldDX R o ov R' a' items c').2.2 := by
  rw [eventQueries_eq_erased, eventQueries_eq_erased, adaptedFold_events_indep R o ov R' a a' items c c' hk]

/-- **The erased underlying event list is answer-independent**: the same underlying questions with their
answers, and the same requests in the same positions. -/
theorem adaptedFoldUnderlying_erase_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    (adaptedFoldUnderlying R o ov R' a items c).map Event.erase = (adaptedFoldUnderlying R o ov R' a' items c').map Event.erase :=
  underlyingEvents_erase_congr R o ov R' (adaptedFoldDX R o ov R' a items c).2.2 (adaptedFoldDX R o ov R' a' items c').2.2
    (adaptedFold_logical_lawful R o ov R' a items c) (adaptedFold_logical_lawful R o ov R' a' items c')
    (adaptedFold_events_indep R o ov R' a a' items c c' hk)

/-- **The underlying query sequence is answer-independent.** -/
theorem adaptedFoldUnderlying_queries_indep (items : List (DecisionContext × Nat)) (c c' : CurveCache) (hk : c.keys = c'.keys) :
    eventQueries (adaptedFoldUnderlying R o ov R' a items c) = eventQueries (adaptedFoldUnderlying R o ov R' a' items c') := by
  rw [eventQueries_eq_erased, eventQueries_eq_erased, adaptedFoldUnderlying_erase_indep R o ov R' a a' items c c' hk]

/-- **Parity-input values remain answer-dependent**: every input event of the adapted fold carries the
answer function's own value at its request. -/
theorem adaptedFold_input_value (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ (adaptedFoldDX R o ov R' a items c).2.2) : v = a req :=
  foldDX_input_value R' (rotorAdapter R o R') (visAdapter R ov R') a items c req v h

/-- The recorded inputs are the emitted requests paired with the answer function's values, in order. -/
theorem adaptedFold_inputs_values (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ReceiptDX.inputs (adaptedFoldDX R o ov R' a items c).1 =
      (ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1).map (fun req => (req, a req)) :=
  receipts_inputs_values a _ (fun rc hrc req v hin => by
    rw [adaptedReceipt_exec R o ov R' a items c rc hrc] at hin
    exact (adaptedTraceDX_input_some R o ov R' a rc.ctx rc.cacheBefore rc.fuel req v hin).2.2.2)

/-- **The input sequence of the adapted empty-cache fold**, logical and underlying alike: the schedule in order,
each request paired with the answer function's own value — the request component answer-independent, the
value component the answer function's. -/
theorem adaptedFold_input_sequence (items : List (DecisionContext × Nat)) :
    eventInputs (adaptedFoldDXFromEmpty R o ov R' a items).2.2 = (adaptedScheduleD R o ov R' items).map (fun req => (req, a req)) ∧
    eventInputs (adaptedFoldUnderlying R o ov R' a items CurveCache.empty) =
      (adaptedScheduleD R o ov R' items).map (fun req => (req, a req)) := by
  have e1 : eventInputs (adaptedFoldDX R o ov R' a items CurveCache.empty).2.2 =
      ReceiptDX.inputs (adaptedFoldDX R o ov R' a items CurveCache.empty).1 := by
    rw [adaptedTranscript_combined, eventInputs_combined]
  have e2 := adaptedFold_inputs_values R o ov R' a items CurveCache.empty
  have e3 : ReceiptDX.requests (adaptedFoldDX R o ov R' a items CurveCache.empty).1 = adaptedScheduleD R o ov R' items :=
    adaptedScheduleD_eq R o ov R' a items
  rw [e3] at e2
  refine ⟨e1.trans e2, ?_⟩
  rw [adaptedFoldUnderlying_inputs]
  exact e1.trans e2

/-- **Full event lists are NOT answer-independent**: two answer functions that differ at a scheduled request
produce different full event lists (the input values differ). -/
theorem adaptedFold_events_answer_dependent (items : List (DecisionContext × Nat)) (req : ParityRequest)
    (hreq : req ∈ adaptedScheduleD R o ov R' items) (hne : a req ≠ a' req) :
    (adaptedFoldDXFromEmpty R o ov R' a items).2.2 ≠ (adaptedFoldDXFromEmpty R o ov R' a' items).2.2 := by
  intro heq
  have h1 := (adaptedFold_input_sequence R o ov R' a items).1
  have h2 := (adaptedFold_input_sequence R o ov R' a' items).1
  rw [heq, h2] at h1
  have h3 := List.map_inj_left.mp h1 req hreq
  exact hne (congrArg Prod.snd h3).symm

end Erasure

/-! ## The preparation, exposed separately, and the accounting of both phases -/

section Preparation
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **The logical preparation footprint**: the reviewed `prepFootprint` at R′ with the adapters — the events of
the adapted empty-cache dummy fold (logical queries lawful for R′, bookkeeping inputs). -/
noncomputable def adaptedPrepFootprint (items : List (DecisionContext × Nat)) : List Event :=
  prepFootprint R' (rotorAdapter R o R') (visAdapter R ov R') items

theorem adaptedPrepFootprint_def (items : List (DecisionContext × Nat)) :
    adaptedPrepFootprint R o ov R' items = (adaptedFoldDXFromEmpty R o ov R' dummyAnswer items).2.2 := rfl

theorem adaptedPrepFootprint_lawful (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedPrepFootprint R o ov R' items, ev.Lawful R' :=
  adaptedFold_logical_lawful R o ov R' dummyAnswer items CurveCache.empty

/-- **The underlying preparation footprint**: the questions the dummy fold actually sends to the ORIGINAL
oracles, in order, with its bookkeeping inputs in position. -/
noncomputable def adaptedPrepUnderlying (items : List (DecisionContext × Nat)) : List Event :=
  adaptedFoldUnderlying R o ov R' dummyAnswer items CurveCache.empty

/-- **Ordered translation**: it is the translation of the logical preparation footprint. -/
theorem adaptedPrepUnderlying_eq_translate (items : List (DecisionContext × Nat)) :
    adaptedPrepUnderlying R o ov R' items =
      underlyingEvents R o ov R' (adaptedPrepFootprint R o ov R' items) (adaptedPrepFootprint_lawful R o ov R' items) := rfl

/-- It is the concatenation of the dummy fold's adapted completion footprints at their actual incoming caches. -/
theorem adaptedPrepUnderlying_flatMap (items : List (DecisionContext × Nat)) :
    adaptedPrepUnderlying R o ov R' items =
      (adaptedFoldDXFromEmpty R o ov R' dummyAnswer items).1.flatMap
        (fun rc => adaptedUnderlyingEvents R o ov R' dummyAnswer rc.ctx rc.cacheBefore rc.fuel) :=
  adaptedFoldUnderlying_flatMap R o ov R' dummyAnswer items CurveCache.empty

/-- **Lawful access in the ORIGINAL domains**: every underlying rotor question outside `R.Material`, every
underlying visitedness question outside `R.erase.NDom`. -/
theorem adaptedPrepUnderlying_lawful (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedPrepUnderlying R o ov R' items, ev.Lawful R :=
  adaptedFoldUnderlying_lawful R o ov R' dummyAnswer items CurveCache.empty

/-- The inherited bound on the logical preparation footprint. -/
theorem adaptedPrepFootprint_length (items : List (DecisionContext × Nat)) :
    (adaptedPrepFootprint R o ov R' items).length ≤ eventBudgetX items :=
  adaptedFold_logical_length R o ov R' dummyAnswer items CurveCache.empty

theorem adaptedPrepUnderlying_length (items : List (DecisionContext × Nat)) :
    (adaptedPrepUnderlying R o ov R' items).length ≤ (adaptedPrepFootprint R o ov R' items).length :=
  adaptedFoldUnderlying_length R o ov R' dummyAnswer items CurveCache.empty

/-- The inherited bound on the underlying preparation footprint (events, not distinct cells). -/
theorem adaptedPrepUnderlying_bound (items : List (DecisionContext × Nat)) :
    (adaptedPrepUnderlying R o ov R' items).length ≤ eventBudgetX items :=
  adaptedFoldUnderlying_bound R o ov R' dummyAnswer items CurveCache.empty

/-- **Preparation inputs carry dummy bookkeeping values**: every parity-input event of the logical preparation
footprint carries 0, the constant `dummyAnswer` — not a residual label; no label-correctness premise. -/
theorem adaptedPrepFootprint_inputs (items : List (DecisionContext × Nat)) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ adaptedPrepFootprint R o ov R' items) : v = 0 :=
  adaptedFold_input_value R o ov R' dummyAnswer items CurveCache.empty req v h

theorem adaptedPrepUnderlying_inputs (items : List (DecisionContext × Nat)) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ adaptedPrepUnderlying R o ov R' items) : v = 0 :=
  adaptedPrepFootprint_inputs R o ov R' items req v
    ((mem_underlyingEvents_input R o ov R' (adaptedPrepFootprint R o ov R' items)
      (adaptedPrepFootprint_lawful R o ov R' items) req v).mp h)

/-- The preparation's input sequence, logical and underlying: the schedule in order, each request with the dummy
value 0. -/
theorem adaptedPrep_input_sequence (items : List (DecisionContext × Nat)) :
    eventInputs (adaptedPrepFootprint R o ov R' items) = (adaptedScheduleD R o ov R' items).map (fun req => (req, 0)) ∧
    eventInputs (adaptedPrepUnderlying R o ov R' items) = (adaptedScheduleD R o ov R' items).map (fun req => (req, 0)) :=
  adaptedFold_input_sequence R o ov R' dummyAnswer items

/-- **The completed fold is not seeded with the dummy fold's cache**: its receipts are threaded from the EMPTY
cache. -/
theorem adaptedCompleted_from_empty (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ThreadedDX CurveCache.empty (adaptedFoldDXFromEmpty R o ov R' a items).1 (adaptedFoldDXFromEmpty R o ov R' a items).2.1 :=
  adaptedReceipts_threaded R o ov R' a items CurveCache.empty

/-- The first receipt of the completed fold is traced at the EMPTY cache. -/
theorem adaptedCompleted_first_cache (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (rc : ReceiptDX)
    (h : (adaptedFoldDXFromEmpty R o ov R' a items).1[0]? = some rc) : rc.cacheBefore = CurveCache.empty := by
  cases items with
  | nil => cases h
  | cons x rest =>
    obtain ⟨ctx, fuel⟩ := x
    have h' : some (⟨ctx, fuel, CurveCache.empty, adaptedTraceDX R o ov R' a ctx CurveCache.empty fuel⟩ : ReceiptDX) =
        some rc := h
    rw [← Option.some.inj h']

/-- **The chronological logical accounting of both phases**: the preparation footprint, THEN the completed
fold's events. -/
noncomputable def adaptedChronological (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) : List Event :=
  adaptedPrepFootprint R o ov R' items ++ (adaptedFoldDXFromEmpty R o ov R' a items).2.2

/-- The chronological underlying accounting: the underlying preparation footprint, THEN the completed fold's
underlying events. -/
noncomputable def adaptedChronologicalUnderlying (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    List Event :=
  adaptedPrepUnderlying R o ov R' items ++ adaptedFoldUnderlying R o ov R' a items CurveCache.empty

theorem adaptedChronological_lawful (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedChronological R o ov R' a items, ev.Lawful R' := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact adaptedPrepFootprint_lawful R o ov R' items ev h
  · exact adaptedFold_logical_lawful R o ov R' a items CurveCache.empty ev h

/-- Lawful access in the ORIGINAL domains for both phases. -/
theorem adaptedChronologicalUnderlying_lawful (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ∀ ev ∈ adaptedChronologicalUnderlying R o ov R' a items, ev.Lawful R := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact adaptedPrepUnderlying_lawful R o ov R' items ev h
  · exact adaptedFoldUnderlying_lawful R o ov R' a items CurveCache.empty ev h

/-- **The underlying accounting is the ordered translation of the logical accounting.** -/
theorem adaptedChronologicalUnderlying_eq_translate (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    adaptedChronologicalUnderlying R o ov R' a items =
      underlyingEvents R o ov R' (adaptedChronological R o ov R' a items) (adaptedChronological_lawful R o ov R' a items) :=
  (underlyingEvents_of_eq_append R o ov R' (adaptedChronological R o ov R' a items) (adaptedPrepFootprint R o ov R' items)
    (adaptedFoldDXFromEmpty R o ov R' a items).2.2 rfl (adaptedChronological_lawful R o ov R' a items)
    (adaptedPrepFootprint_lawful R o ov R' items) (adaptedFold_logical_lawful R o ov R' a items CurveCache.empty)).symm

theorem adaptedChronological_length (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    (adaptedChronological R o ov R' a items).length =
      (adaptedPrepFootprint R o ov R' items).length + (adaptedFoldDXFromEmpty R o ov R' a items).2.2.length :=
  List.length_append

theorem adaptedChronologicalUnderlying_length (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    (adaptedChronologicalUnderlying R o ov R' a items).length =
      (adaptedPrepUnderlying R o ov R' items).length + (adaptedFoldUnderlying R o ov R' a items CurveCache.empty).length :=
  List.length_append

/-- **The total bound**: the preparation's cost plus the completed fold's. -/
theorem adaptedChronological_bound (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    (adaptedChronological R o ov R' a items).length ≤ eventBudgetX items + eventBudgetX items := by
  rw [adaptedChronological_length]
  have h1 := adaptedPrepFootprint_length R o ov R' items
  have h2 : (adaptedFoldDXFromEmpty R o ov R' a items).2.2.length ≤ eventBudgetX items :=
    adaptedFold_logical_length R o ov R' a items CurveCache.empty
  omega

theorem adaptedChronologicalUnderlying_bound (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    (adaptedChronologicalUnderlying R o ov R' a items).length ≤ eventBudgetX items + eventBudgetX items := by
  rw [adaptedChronologicalUnderlying_length]
  have h1 := adaptedPrepUnderlying_bound R o ov R' items
  have h2 : (adaptedFoldUnderlying R o ov R' a items CurveCache.empty).length ≤ eventBudgetX items :=
    adaptedFoldUnderlying_bound R o ov R' a items CurveCache.empty
  omega

/-- **Preparation events cannot disappear from the total**: the preparation footprint is a prefix of the
chronological accounting, logical and underlying. -/
theorem adaptedChronological_prep_prefix (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    adaptedPrepFootprint R o ov R' items <+: adaptedChronological R o ov R' a items ∧
    adaptedPrepUnderlying R o ov R' items <+: adaptedChronologicalUnderlying R o ov R' a items :=
  ⟨List.prefix_append _ _, List.prefix_append _ _⟩

theorem adaptedChronological_mem (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (ev : Event) :
    ev ∈ adaptedChronological R o ov R' a items ↔
      ev ∈ adaptedPrepFootprint R o ov R' items ∨ ev ∈ (adaptedFoldDXFromEmpty R o ov R' a items).2.2 :=
  List.mem_append

theorem adaptedChronologicalUnderlying_mem (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (ev : Event) :
    ev ∈ adaptedChronologicalUnderlying R o ov R' a items ↔
      ev ∈ adaptedPrepUnderlying R o ov R' items ∨ ev ∈ adaptedFoldUnderlying R o ov R' a items CurveCache.empty :=
  List.mem_append

end Preparation

/-! ## Finite-vector factorisation and indexing on the adapted schedule -/

section Vector
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **Answer functions agreeing on the adapted fold's own requests give identical completed executions** (any
initial cache). -/
theorem adaptedFoldDX_ext (a a' : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (h : ∀ req ∈ ReceiptDX.requests (adaptedFoldDX R o ov R' a items c).1, a req = a' req) :
    adaptedFoldDX R o ov R' a' items c = adaptedFoldDX R o ov R' a items c :=
  foldDX_ext R' (rotorAdapter R o R') (visAdapter R ov R') a a' items c h

/-- **Agreement on the finite adapted schedule suffices.** -/
theorem adaptedFoldDX_ext_schedule (items : List (DecisionContext × Nat)) (a a' : ParityRequest → Parity)
    (h : ∀ req ∈ adaptedScheduleD R o ov R' items, a req = a' req) :
    adaptedFoldDXFromEmpty R o ov R' a' items = adaptedFoldDXFromEmpty R o ov R' a items :=
  foldDX_ext_schedule R' (rotorAdapter R o R') (visAdapter R ov R') items a a' h

/-- **Reconstruction**: encoding on the adapted schedule, then decoding, reproduces the COMPLETE adapted
execution — receipts with their D witnesses, supplied answers, decisions, cache and events. -/
theorem adaptedFoldDX_decode_encode (items : List (DecisionContext × Nat)) (a : ParityRequest → Parity) :
    adaptedFoldDXFromEmpty R o ov R'
        (decode (adaptedScheduleD R o ov R' items) (encode (adaptedScheduleD R o ov R' items) a)) items =
      adaptedFoldDXFromEmpty R o ov R' a items :=
  foldDX_decode_encode R' (rotorAdapter R o R') (visAdapter R ov R') items a

/-- **Default irrelevance outside the schedule**: an answer function agreeing with a reconstruction on the
schedule gives the same execution. -/
theorem adaptedDecode_outside_irrelevant (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (a' : ParityRequest → Parity)
    (h : ∀ req ∈ adaptedScheduleD R o ov R' items, decode (adaptedScheduleD R o ov R' items) vec req = a' req) :
    adaptedFoldDXFromEmpty R o ov R' a' items =
      adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items :=
  decodeD_outside_irrelevant R' (rotorAdapter R o R') (visAdapter R ov R') items vec a' h

/-- Outside the schedule the reconstruction is the (irrelevant) default. -/
theorem adaptedDecode_default (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (req : ParityRequest)
    (h : req ∉ adaptedScheduleD R o ov R' items) : decode (adaptedScheduleD R o ov R' items) vec req = 0 :=
  decode_default _ vec req h

/-- **The empty schedule**: no supplied value matters — every answer function gives the same completed
execution. -/
theorem adaptedFold_schedule_nil (items : List (DecisionContext × Nat)) (h : adaptedScheduleD R o ov R' items = [])
    (a a' : ParityRequest → Parity) : adaptedFoldDXFromEmpty R o ov R' a' items = adaptedFoldDXFromEmpty R o ov R' a items :=
  adaptedFoldDX_ext_schedule R o ov R' items a a' (fun req hreq => by
    rw [h] at hreq
    cases hreq)

/-- **Fin bounds**: the compressed dimension is at most the vector length, which is at most the number of
items. -/
theorem adaptedScheduleD_bounds (items : List (DecisionContext × Nat)) :
    cdim (adaptedScheduleD R o ov R' items) ≤ (adaptedScheduleD R o ov R' items).length ∧
      (adaptedScheduleD R o ov R' items).length ≤ items.length :=
  ⟨cdim_le _, adaptedScheduleD_length R o ov R' items⟩

/-- For every vector the vector fold emits exactly the scheduled requests, in order. -/
theorem adaptedFold_vector_requests (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    ReceiptDX.requests (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 =
      adaptedScheduleD R o ov R' items :=
  adaptedScheduleD_eq R o ov R' _ items

/-- **Coordinates of emitted requests**: every recorded input of the vector fold is a scheduled request with the
coordinate at its first schedule position as its supplied value. -/
theorem adaptedFold_vector_inputs (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    ∀ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1,
      ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
        ∃ k : Fin (adaptedScheduleD R o ov R' items).length, (adaptedScheduleD R o ov R' items)[k.1]'k.2 = req ∧ v = vec k :=
  foldDX_vector_inputs R' (rotorAdapter R o R') (visAdapter R ov R') items vec

/-- **Every coordinate is used** — under the positional-injectivity hypothesis: the k-th scheduled request is
emitted by some receipt with the k-th coordinate as its recorded value. -/
theorem adaptedFold_vector_coordinate (items : List (DecisionContext × Nat))
    (hinj : PosInjective (adaptedScheduleD R o ov R' items))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (k : Fin (adaptedScheduleD R o ov R' items).length) :
    ∃ rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1,
      rc.result.input = some ((adaptedScheduleD R o ov R' items)[k.1]'k.2, vec k) :=
  foldDX_vector_coordinate R' (rotorAdapter R o R') (visAdapter R ov R') items hinj vec k

/-- **Order**: the request recorded by the receipt at position j is the schedule entry at position
`requestsBeforeD receipts j`. -/
theorem adaptedFold_vector_order (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    (adaptedScheduleD R o ov R' items)[requestsBeforeD
      (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j]? = some req :=
  foldDX_vector_order R' (rotorAdapter R o R') (visAdapter R ov R') items vec j rc hj req v hin

/-- The schedule position of an emitted request is a valid Fin index. -/
theorem adaptedFold_vector_order_lt (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    requestsBeforeD (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1 j <
      (adaptedScheduleD R o ov R' items).length :=
  (List.getElem?_eq_some_iff.mp (adaptedFold_vector_order R o ov R' items vec j rc hj req v hin)).1

/-- **Input events ↔ schedule positions**: the input sequence of the vector fold, logical and underlying, is the
schedule in order, each request with its decoded coordinate. -/
theorem adaptedFold_vector_input_sequence (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    eventInputs (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2 =
        (adaptedScheduleD R o ov R' items).map (fun req => (req, decode (adaptedScheduleD R o ov R' items) vec req)) ∧
      eventInputs (adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty) =
        (adaptedScheduleD R o ov R' items).map (fun req => (req, decode (adaptedScheduleD R o ov R' items) vec req)) :=
  adaptedFold_input_sequence R o ov R' _ items

/-- **Input events ↔ coordinates** — under the positional-injectivity hypothesis: the k-th input event is the
k-th scheduled request with the k-th coordinate. -/
theorem adaptedFold_vector_input_getElem (items : List (DecisionContext × Nat))
    (hinj : PosInjective (adaptedScheduleD R o ov R' items))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (k : Fin (adaptedScheduleD R o ov R' items).length) :
    (eventInputs (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).2.2)[k.1]? =
      some ((adaptedScheduleD R o ov R' items)[k.1]'k.2, vec k) := by
  rw [(adaptedFold_vector_input_sequence R o ov R' items vec).1, List.getElem?_map, List.getElem?_eq_getElem k.2,
    Option.map_some, decode_getElem _ hinj vec k.1 k.2]

/-- **Supplied values recorded in receipts**: a receipt's recorded supplied value is its returned value and the
vector coordinate at its request's first schedule position. -/
theorem adaptedFold_vector_receipt_value (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (rc : ReceiptDX)
    (hrc : rc ∈ (adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items).1)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    rc.result.value = some v ∧
      ∃ k : Fin (adaptedScheduleD R o ov R' items).length, (adaptedScheduleD R o ov R' items)[k.1]'k.2 = req ∧ v = vec k := by
  refine ⟨?_, adaptedFold_vector_inputs R o ov R' items vec rc hrc req v hin⟩
  unfold CompletedD.value
  rw [hin]

end Vector

/-! ## The mirror-orbit compressed interface at the new record -/

section Compression
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- The compressed dimension of the adapted schedule: one coordinate per recognised orbit of this schedule. -/
noncomputable def adaptedCdim (items : List (DecisionContext × Nat)) : Nat := cdim (adaptedScheduleD R o ov R' items)

theorem adaptedCdim_def (items : List (DecisionContext × Nat)) :
    adaptedCdim R o ov R' items = cdim (adaptedScheduleD R o ov R' items) := rfl

theorem adaptedCdim_nil : adaptedCdim R o ov R' [] = 0 := rfl

theorem adaptedCdim_le (items : List (DecisionContext × Nat)) : adaptedCdim R o ov R' items ≤ items.length :=
  Nat.le_trans (cdim_le _) (adaptedScheduleD_length R o ov R' items)

/-- **The compressed interface at R′**: the reviewed `compressedFold`, instantiated with the adapters. -/
noncomputable def adaptedCompressedFold (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) : List ReceiptDX × CurveCache × List Event :=
  compressedFold R' (rotorAdapter R o R') (visAdapter R ov R') items w

theorem adaptedCompressedFold_def (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    adaptedCompressedFold R o ov R' items w = compressedFold R' (rotorAdapter R o R') (visAdapter R ov R') items w := rfl

/-- **Exact projection**: the compressed interface is the adapted empty-cache fold with the decoded expanded
vector. -/
theorem adaptedCompressedFold_eq (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    adaptedCompressedFold R o ov R' items w =
      adaptedFoldDXFromEmpty R o ov R'
        (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items := rfl

/-- **Compression after expansion is the identity.** -/
theorem adaptedCompress_expand (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    compress (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) = w :=
  compress_expand _ w

/-- **Expansion after compression requires `ClassConstant`.** -/
theorem adaptedExpand_compress (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (h : ClassConstant (adaptedScheduleD R o ov R' items) vec) :
    expand (adaptedScheduleD R o ov R' items) (compress (adaptedScheduleD R o ov R' items) vec) = vec :=
  expand_compress _ vec h

/-- The converse: a full vector recovered by its compression is class-constant. -/
theorem adaptedClassConstant_of_expand_compress (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (h : expand (adaptedScheduleD R o ov R' items) (compress (adaptedScheduleD R o ov R' items) vec) = vec) :
    ClassConstant (adaptedScheduleD R o ov R' items) vec :=
  classConstant_of_expand_compress _ vec h

theorem adaptedClassConstant_expand (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ClassConstant (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) :=
  classConstant_expand _ w

/-- **A compatible full vector and its compression give exactly the same completed execution.** -/
theorem adaptedCompressedFold_eq_full (items : List (DecisionContext × Nat))
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) (h : ClassConstant (adaptedScheduleD R o ov R' items) vec) :
    adaptedCompressedFold R o ov R' items (compress (adaptedScheduleD R o ov R' items) vec) =
      adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items :=
  compressedFold_eq_full R' (rotorAdapter R o R') (visAdapter R ov R') items vec h

/-- **An answer function factors through the compressed coordinates when its encoding is class-constant** — the
hypothesis is required; nothing is claimed for an incompatible answer function. -/
theorem adaptedCompressedFold_encode (items : List (DecisionContext × Nat)) (a : ParityRequest → Parity)
    (h : ClassConstant (adaptedScheduleD R o ov R' items) (encode (adaptedScheduleD R o ov R' items) a)) :
    adaptedCompressedFold R o ov R' items (compress (adaptedScheduleD R o ov R' items) (encode (adaptedScheduleD R o ov R' items) a)) =
      adaptedFoldDXFromEmpty R o ov R' a items :=
  (adaptedCompressedFold_eq_full R o ov R' items _ h).trans (adaptedFoldDX_decode_encode R o ov R' items a)

/-- **The request events are the schedule** — one event per scheduled request, whatever the number of
coordinates. -/
theorem adaptedCompressed_requests (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ReceiptDX.requests (adaptedCompressedFold R o ov R' items w).1 = adaptedScheduleD R o ov R' items :=
  compressed_requests R' (rotorAdapter R o R') (visAdapter R ov R') items w

/-- **Request-event counts and coordinate counts are distinct quantities**: the events number the schedule
length; the coordinates are at most that. -/
theorem adaptedCompressed_counts (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    (ReceiptDX.requests (adaptedCompressedFold R o ov R' items w).1).length = (adaptedScheduleD R o ov R' items).length ∧
      cdim (adaptedScheduleD R o ov R' items) ≤ (ReceiptDX.requests (adaptedCompressedFold R o ov R' items w).1).length := by
  rw [adaptedCompressed_requests]
  exact ⟨rfl, cdim_le _⟩

/-- The receipts align with the supplied list, duplicates included. -/
theorem adaptedCompressed_receipts_align (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    (adaptedCompressedFold R o ov R' items w).1.map (fun rc => (rc.ctx, rc.fuel)) = items :=
  adaptedReceipts_align R o ov R' _ items CurveCache.empty

/-- **Exhaustion stays explicit** in the compressed interface. -/
theorem adaptedCompressed_exhaustion_explicit (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore :=
  compressed_exhaustion_explicit R' (rotorAdapter R o R') (visAdapter R ov R') items w

/-- **D outcomes stay explicit, with their witnesses** in the adapted rotor field. -/
theorem adaptedCompressed_axis_explicit (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∀ (e' : LatticeHalfEdge) (wit : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' wit →
      rc.result.input = none ∧ rc.result.value = some 0 ∧
      rc.result.cache = rc.cacheBefore.insert rc.result.raw.path 0 ∧
      ∃ n, n ≤ rc.fuel ∧
        (lookupTiling R' (rotorAdapter R o R')).curveGraph.power n (normalise R' (rotorAdapter R o R') rc.ctx.start) = e' ∧
        rc.cacheBefore.lookup e' = none ∧ AxisWitness R' (rotorAdapter R o R') e' wit :=
  compressed_axis_explicit R' (rotorAdapter R o R') (visAdapter R ov R') items w

/-- **Cache provenance with coordinates**: every final entry and every cache-hit value has an empty-cache
derivation, and every recorded input is a scheduled request carrying its expanded coordinate. -/
theorem adaptedCompressed_provenance (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    (∀ p ∈ (adaptedCompressedFold R o ov R' items w).2.1.entries,
      ProvDXE (adaptedCompressedFold R o ov R' items w).1 (adaptedCompressedFold R o ov R' items w).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (adaptedCompressedFold R o ov R' items w).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDXE (adaptedCompressedFold R o ov R' items w).1 j e' v) ∧
    InputsAreCoordinatesD (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)
      (adaptedCompressedFold R o ov R' items w).1 :=
  vectorD_provenance R' (rotorAdapter R o R') (visAdapter R ov R') items _

/-- **Input roots keep their scheduled position, compressed coordinate and representative**: the recorded input
of a receipt is the scheduled request at a position a, its supplied value is the coordinate `w (coord a)`, and
that coordinate's representative is `rep a`. -/
theorem adaptedCompressed_input_root_coordinate (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedCompressedFold R o ov R' items w).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    ∃ a : Fin (adaptedScheduleD R o ov R' items).length, (adaptedScheduleD R o ov R' items)[a.1]'a.2 = req ∧
      v = w (coord (adaptedScheduleD R o ov R' items) a) ∧
      (reps (adaptedScheduleD R o ov R' items))[(coord (adaptedScheduleD R o ov R' items) a).1]'(coord (adaptedScheduleD R o ov R' items) a).2 =
        rep (adaptedScheduleD R o ov R' items) a.1 :=
  compressed_input_root_coordinate R' (rotorAdapter R o R') (visAdapter R ov R') items w j rc hj req v hin

/-- The scheduled position of an input root: receipt j's request is the schedule entry at `requestsBeforeD`. -/
theorem adaptedCompressed_input_root_position (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedCompressedFold R o ov R' items w).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    (adaptedScheduleD R o ov R' items)[requestsBeforeD (adaptedCompressedFold R o ov R' items w).1 j]? = some req :=
  adaptedFold_vector_order R o ov R' items _ j rc hj req v hin

/-- A D root carries its recorded state, its endpoint witness and the label 0. -/
theorem adaptedCompressed_axis_root (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (adaptedCompressedFold R o ov R' items w).1[j]? = some rc) (e' : LatticeHalfEdge) (wit : AxisEnd)
    (hout : rc.result.raw.outcome = .foundAxis e' wit) :
    rc.result.input = none ∧ rc.result.value = some 0 ∧
      ∃ n, n ≤ rc.fuel ∧
        (lookupTiling R' (rotorAdapter R o R')).curveGraph.power n (normalise R' (rotorAdapter R o R') rc.ctx.start) = e' ∧
        AxisWitness R' (rotorAdapter R o R') e' wit :=
  vectorD_axis_root R' (rotorAdapter R o R') (visAdapter R ov R') items _ j rc hj e' wit hout

/-- **The completion check of the compressed interface**: returned-value availability of every receipt. -/
noncomputable def adaptedCompressedComplete (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) : Bool :=
  adaptedFoldComplete R o ov R' (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w))
    items CurveCache.empty

theorem adaptedCompressedComplete_iff (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    adaptedCompressedComplete R o ov R' items w = true ↔
      ∀ rc ∈ (adaptedCompressedFold R o ov R' items w).1, ∃ v, rc.result.value = some v :=
  adaptedFoldComplete_iff R o ov R' _ items CurveCache.empty

/-- An exhausted receipt makes the check false: exhaustion stays explicit. -/
theorem adaptedCompressedComplete_false_of_exhausted (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (rc : ReceiptDX)
    (h : rc ∈ (adaptedCompressedFold R o ov R' items w).1) (e : LatticeHalfEdge) (s : Nat)
    (hex : rc.result.raw.outcome = .exhausted e s) : adaptedCompressedComplete R o ov R' items w = false :=
  adaptedFoldComplete_false_of_exhausted R o ov R' _ items CurveCache.empty rc h e s hex

/-- **The chronological accounting of the compressed interface**: the preparation, THEN the compressed fold. -/
noncomputable def adaptedCompressedChronological (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) : List Event :=
  adaptedChronological R o ov R' (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items

/-- Its underlying form: the underlying preparation, THEN the compressed fold's underlying events. -/
noncomputable def adaptedCompressedChronologicalUnderlying (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) : List Event :=
  adaptedChronologicalUnderlying R o ov R'
    (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items

theorem adaptedCompressedChronological_eq (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    adaptedCompressedChronological R o ov R' items w =
      adaptedPrepFootprint R o ov R' items ++ (adaptedCompressedFold R o ov R' items w).2.2 := rfl

theorem adaptedCompressedChronologicalUnderlying_eq (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    adaptedCompressedChronologicalUnderlying R o ov R' items w =
      adaptedPrepUnderlying R o ov R' items ++
        adaptedFoldUnderlying R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty := rfl

/-- **The total bound**, the preparation's cost included. -/
theorem adaptedCompressedChronological_bound (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    (adaptedCompressedChronological R o ov R' items w).length ≤ eventBudgetX items + eventBudgetX items ∧
      (adaptedCompressedChronologicalUnderlying R o ov R' items w).length ≤ eventBudgetX items + eventBudgetX items :=
  ⟨adaptedChronological_bound R o ov R' _ items, adaptedChronologicalUnderlying_bound R o ov R' _ items⟩

/-- **The two kinds of input in the total**: bookkeeping zeros of the preparation, and the decoded compressed
coordinates of the completed fold. -/
theorem adaptedCompressedChronological_inputs (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (req : ParityRequest) (v : Parity)
    (h : Event.input req v ∈ adaptedCompressedChronological R o ov R' items w) :
    (Event.input req v ∈ adaptedPrepFootprint R o ov R' items ∧ v = 0) ∨
      (Event.input req v ∈ (adaptedCompressedFold R o ov R' items w).2.2 ∧
        v = decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) req) := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl ⟨h, adaptedPrepFootprint_inputs R o ov R' items req v h⟩
  · exact Or.inr ⟨h, adaptedFold_input_value R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty req v h⟩

end Compression

/-! ## Footprint determinism with explicit transport, derived in order -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState)

/-- **Agreement transport through the adapted fold**: oracles agreeing with every underlying question of the
FIRST adapted fold agree, as adapted oracles, with every logical query of that fold — each receipt's logical
answers are the adapters' own values. No agreement at unqueried cells is assumed. -/
theorem adaptedFold_agrees_of_underlying (a : ParityRequest → Parity) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
      (∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R' a items c → q.AgreesWith R o' ov') →
      ∀ q, Event.query q ∈ (adaptedFoldDX R o ov R' a items c).2.2 →
        q.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R') := by
  intro items
  induction items with
  | nil =>
    intro c _ q hq
    cases hq
  | cons x rest ih =>
    intro c h q hq
    obtain ⟨ctx, fuel⟩ := x
    rw [adaptedFoldUnderlying_cons] at h
    rw [adaptedFoldDX_cons] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [adaptedTraceDX_events, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', heq⟩ | hq
      · have hqq : q' = q := Event.query.inj heq
        rw [← hqq]
        exact adapted_agrees_of_underlying R o o' ov ov' R' ctx c fuel
          (fun q'' hq'' => h q'' (List.mem_append.mpr (Or.inl
            ((mem_adaptedUnderlyingEvents_query R o ov R' a ctx c fuel q'').mpr hq'')))) q' hq'
      · exact absurd hq (query_not_mem_inputEvents _ q)
    · exact ih _ (fun q' hq' => h q' (List.mem_append.mpr (Or.inr hq'))) q hq

/-- **(1) From the FIRST preparation's underlying queries to its logical queries.** -/
theorem adaptedPrep_agrees_of_underlying (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov') :
    ∀ q, Event.query q ∈ adaptedPrepFootprint R o ov R' items →
      q.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R') :=
  adaptedFold_agrees_of_underlying R o o' ov ov' R' dummyAnswer items CurveCache.empty hprep

/-- **(1′) The preparation itself is reproduced**: the same dummy fold, the same logical and underlying
preparation footprints (the bookkeeping inputs agree because they are the dummy values). -/
theorem adaptedPrep_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov') :
    adaptedFoldDXFromEmpty R o' ov' R' dummyAnswer items = adaptedFoldDXFromEmpty R o ov R' dummyAnswer items ∧
      adaptedPrepFootprint R o' ov' R' items = adaptedPrepFootprint R o ov R' items ∧
      adaptedPrepUnderlying R o' ov' R' items = adaptedPrepUnderlying R o ov R' items := by
  have hag : ∀ ev ∈ adaptedFoldUnderlying R o ov R' dummyAnswer items CurveCache.empty, ev.AgreesWith R o' ov' dummyAnswer := by
    intro ev hev
    cases ev with
    | query q => exact hprep q hev
    | input req v => exact (adaptedPrepUnderlying_inputs R o ov R' items req v hev).symm
  have hdet := adaptedFoldDX_det R o o' ov ov' R' dummyAnswer dummyAnswer items CurveCache.empty hag
  exact ⟨hdet, congrArg (fun x => x.2.2) hdet,
    adaptedFoldUnderlying_det R o o' ov ov' R' dummyAnswer dummyAnswer items CurveCache.empty hag⟩

/-- **(2) Equal schedules**, through the reviewed `scheduleD_det` at R′. -/
theorem adaptedScheduleD_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov') :
    adaptedScheduleD R o' ov' R' items = adaptedScheduleD R o ov R' items :=
  scheduleD_det R' (rotorAdapter R o R') (rotorAdapter R o' R') (visAdapter R ov R') (visAdapter R ov' R') items
    (adaptedPrep_agrees_of_underlying R o o' ov ov' R' items hprep)

/-- **(3) Equal layouts, dimensions and representatives.** -/
theorem adaptedLayout_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov') :
    cdim (adaptedScheduleD R o' ov' R' items) = cdim (adaptedScheduleD R o ov R' items) ∧
      reps (adaptedScheduleD R o' ov' R' items) = reps (adaptedScheduleD R o ov R' items) ∧
      ∀ a, rep (adaptedScheduleD R o' ov' R' items) a = rep (adaptedScheduleD R o ov R' items) a :=
  partition_det (adaptedScheduleD_det R o o' ov ov' R' items hprep)

/-- **(3′) The dependent coordinates and representatives**, identified through `Fin.cast` only along the PROVED
schedule equality. -/
theorem adaptedCoord_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (a : Fin (adaptedScheduleD R o' ov' R' items).length) (k : Fin (cdim (adaptedScheduleD R o' ov' R' items))) :
    Fin.cast (congrArg cdim (adaptedScheduleD_det R o o' ov ov' R' items hprep)) (coord (adaptedScheduleD R o' ov' R' items) a) =
        coord (adaptedScheduleD R o ov R' items) (Fin.cast (congrArg List.length (adaptedScheduleD_det R o o' ov ov' R' items hprep)) a) ∧
      Fin.cast (congrArg List.length (adaptedScheduleD_det R o o' ov ov' R' items hprep)) (repFin (adaptedScheduleD R o' ov' R' items) k) =
        repFin (adaptedScheduleD R o ov R' items) (Fin.cast (congrArg cdim (adaptedScheduleD_det R o o' ov ov' R' items hprep)) k) :=
  ⟨coord_transport (adaptedScheduleD_det R o o' ov ov' R' items hprep) a,
    repFin_transport (adaptedScheduleD_det R o o' ov ov' R' items hprep) k⟩

/-- **(4)–(5) Explicit vector transport along the schedule equality, and the equal decoded answer functions.** -/
theorem adaptedDecode_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) :
    decode (adaptedScheduleD R o' ov' R' items)
        (expand (adaptedScheduleD R o' ov' R' items) (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)) =
      decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w) :=
  transport_expand_decode _ w

/-- The same for a full vector, through `transportFullVec`. -/
theorem adaptedDecodeFull_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity) :
    decode (adaptedScheduleD R o' ov' R' items) (transportFullVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) vec) =
      decode (adaptedScheduleD R o ov R' items) vec :=
  transportFullVec_decode _ vec

/-- **(6) Agreement at the completed fold's logical events**: the queries through the adapters, from agreement
on the first completed fold's UNDERLYING queries; the inputs DERIVED from the transported decoded vector — no
input agreement is assumed. -/
theorem adaptedCompressed_agrees (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    ∀ ev ∈ (adaptedCompressedFold R o ov R' items w).2.2,
      ev.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R')
        (decode (adaptedScheduleD R o' ov' R' items)
          (expand (adaptedScheduleD R o' ov' R' items) (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w))) := by
  intro ev hev
  cases ev with
  | query q =>
    exact adaptedFold_agrees_of_underlying R o o' ov ov' R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty hfold q hev
  | input req v =>
    show decode (adaptedScheduleD R o' ov' R' items)
      (expand (adaptedScheduleD R o' ov' R' items) (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)) req = v
    rw [adaptedDecode_det R o o' ov ov' R' items hprep w]
    exact (adaptedFold_input_value R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty req v hev).symm

/-- **(7) The same completed execution** — receipts with their D witnesses, paths, transcripts, inputs and
caches, the final cache and the logical events — through the reviewed `compressedFold_footprint_det` at R′ with
the vector transported along the schedule equality; **and the same underlying events**. -/
theorem adaptedCompressedFold_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w) =
        adaptedCompressedFold R o ov R' items w ∧
      adaptedFoldUnderlying R o' ov' R'
          (decode (adaptedScheduleD R o' ov' R' items)
            (expand (adaptedScheduleD R o' ov' R' items) (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)))
          items CurveCache.empty =
        adaptedFoldUnderlying R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty := by
  have hlog := adaptedCompressed_agrees R o o' ov ov' R' items hprep w hfold
  rw [adaptedDecode_det R o o' ov ov' R' items hprep w] at hlog
  refine ⟨compressedFold_footprint_det R' (rotorAdapter R o R') (rotorAdapter R o' R') (visAdapter R ov R')
    (visAdapter R ov' R') items (adaptedPrep_agrees_of_underlying R o o' ov ov' R' items hprep) w hlog, ?_⟩
  rw [adaptedDecode_det R o o' ov ov' R' items hprep w]
  apply adaptedFoldUnderlying_det R o o' ov ov' R'
  intro ev hev
  cases ev with
  | query q => exact hfold q hev
  | input req v =>
    exact (adaptedFold_input_value R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty req v
      ((mem_underlyingEvents_input R o ov R'
        (adaptedFoldDX R o ov R' (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w))
          items CurveCache.empty).2.2
        (adaptedFold_logical_lawful R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty)
        req v).mp hev)).symm

/-- The receipts, the request list, the final cache and the logical events, separately. -/
theorem adaptedCompressedReceipts_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).1 =
        (adaptedCompressedFold R o ov R' items w).1 ∧
      ReceiptDX.requests (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).1 =
        ReceiptDX.requests (adaptedCompressedFold R o ov R' items w).1 ∧
      (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).2.1 =
        (adaptedCompressedFold R o ov R' items w).2.1 ∧
      (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).2.2 =
        (adaptedCompressedFold R o ov R' items w).2.2 := by
  rw [(adaptedCompressedFold_det R o o' ov ov' R' items hprep w hfold).1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **(8) The accounting of both phases, then their chronological concatenation**: the preparation footprints
(logical and underlying), the completed fold's footprints (logical and underlying) and the two chronological
totals coincide. -/
theorem adaptedCompressedChronological_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    adaptedPrepFootprint R o' ov' R' items = adaptedPrepFootprint R o ov R' items ∧
      adaptedPrepUnderlying R o' ov' R' items = adaptedPrepUnderlying R o ov R' items ∧
      (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).2.2 =
        (adaptedCompressedFold R o ov R' items w).2.2 ∧
      adaptedFoldUnderlying R o' ov' R'
          (decode (adaptedScheduleD R o' ov' R' items)
            (expand (adaptedScheduleD R o' ov' R' items) (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)))
          items CurveCache.empty =
        adaptedFoldUnderlying R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty ∧
      adaptedCompressedChronological R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w) =
        adaptedCompressedChronological R o ov R' items w ∧
      adaptedCompressedChronologicalUnderlying R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w) =
        adaptedCompressedChronologicalUnderlying R o ov R' items w := by
  obtain ⟨_, hp, hpu⟩ := adaptedPrep_det R o o' ov ov' R' items hprep
  obtain ⟨hc, hu⟩ := adaptedCompressedFold_det R o o' ov ov' R' items hprep w hfold
  have hce : (adaptedCompressedFold R o' ov' R' items (transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w)).2.2 =
      (adaptedCompressedFold R o ov R' items w).2.2 := congrArg (fun x => x.2.2) hc
  refine ⟨hp, hpu, hce, hu, ?_, ?_⟩
  · rw [adaptedCompressedChronological_eq, adaptedCompressedChronological_eq, hp, hce]
  · rw [adaptedCompressedChronologicalUnderlying_eq, adaptedCompressedChronologicalUnderlying_eq, hpu, hu]

/-- **Different vectors, with their coordinate agreement stated explicitly**: a second compressed vector on the
second schedule whose every coordinate agrees, through the cast along the PROVED schedule equality, with the first
vector's reproduces the first execution. -/
theorem adaptedCompressedFold_det_of_coords (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (w' : Fin (cdim (adaptedScheduleD R o' ov' R' items)) → Parity)
    (hw : ∀ k : Fin (cdim (adaptedScheduleD R o' ov' R' items)),
      w' k = w (Fin.cast (congrArg cdim (adaptedScheduleD_det R o o' ov ov' R' items hprep)) k))
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    adaptedCompressedFold R o' ov' R' items w' = adaptedCompressedFold R o ov R' items w := by
  have hw' : w' = transportVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) w := funext hw
  rw [hw']
  exact (adaptedCompressedFold_det R o o' ov ov' R' items hprep w hfold).1

/-- **Different vectors, agreement on the recorded footprint only**: agreement on the first completed fold's
underlying queries and the second decoded vector's agreement at the first fold's RECORDED input events (not at
requests that were never emitted) give the same execution and the same underlying events. -/
theorem adaptedCompressedFold_det_of_inputs (items : List (DecisionContext × Nat))
    (w : Fin (cdim (adaptedScheduleD R o ov R' items)) → Parity) (w' : Fin (cdim (adaptedScheduleD R o' ov' R' items)) → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty →
        q.AgreesWith R o' ov')
    (hin : ∀ req v, Event.input req v ∈ (adaptedCompressedFold R o ov R' items w).2.2 →
      decode (adaptedScheduleD R o' ov' R' items) (expand (adaptedScheduleD R o' ov' R' items) w') req = v) :
    adaptedCompressedFold R o' ov' R' items w' = adaptedCompressedFold R o ov R' items w ∧
      adaptedFoldUnderlying R o' ov' R'
          (decode (adaptedScheduleD R o' ov' R' items) (expand (adaptedScheduleD R o' ov' R' items) w')) items CurveCache.empty =
        adaptedFoldUnderlying R o ov R'
          (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty := by
  have hlog : ∀ ev ∈ (adaptedFoldDX R o ov R'
      (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty).2.2,
      ev.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R')
        (decode (adaptedScheduleD R o' ov' R' items) (expand (adaptedScheduleD R o' ov' R' items) w')) := by
    intro ev hev
    cases ev with
    | query q =>
      exact adaptedFold_agrees_of_underlying R o o' ov ov' R'
        (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty hfold q hev
    | input req v => exact hin req v hev
  refine ⟨foldDX_det R' (rotorAdapter R o R') (rotorAdapter R o' R') (visAdapter R ov R') (visAdapter R ov' R') _ _ items
    CurveCache.empty hlog, ?_⟩
  apply adaptedFoldUnderlying_det R o o' ov ov' R'
  intro ev hev
  cases ev with
  | query q => exact hfold q hev
  | input req v =>
    exact hin req v ((mem_underlyingEvents_input R o ov R'
      (adaptedFoldDX R o ov R' (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w))
        items CurveCache.empty).2.2
      (adaptedFold_logical_lawful R o ov R'
        (decode (adaptedScheduleD R o ov R' items) (expand (adaptedScheduleD R o ov R' items) w)) items CurveCache.empty)
      req v).mp hev)

/-- **The full vector interface likewise**: the full vector transported through `transportFullVec` along the
proved schedule equality; inputs derived from the transported decoded vector. -/
theorem adaptedVectorFold_det (items : List (DecisionContext × Nat))
    (hprep : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov R' items → q.AgreesWith R o' ov')
    (vec : Fin (adaptedScheduleD R o ov R' items).length → Parity)
    (hfold : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items
      CurveCache.empty → q.AgreesWith R o' ov') :
    adaptedFoldDXFromEmpty R o' ov' R'
        (decode (adaptedScheduleD R o' ov' R' items) (transportFullVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) vec)) items =
        adaptedFoldDXFromEmpty R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items ∧
      adaptedFoldUnderlying R o' ov' R'
          (decode (adaptedScheduleD R o' ov' R' items) (transportFullVec (adaptedScheduleD_det R o o' ov ov' R' items hprep) vec))
          items CurveCache.empty =
        adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty := by
  rw [adaptedDecodeFull_det R o o' ov ov' R' items hprep vec]
  have hag : ∀ ev ∈ adaptedFoldUnderlying R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty,
      ev.AgreesWith R o' ov' (decode (adaptedScheduleD R o ov R' items) vec) := by
    intro ev hev
    cases ev with
    | query q => exact hfold q hev
    | input req v =>
      exact (adaptedFold_input_value R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty req v
        ((mem_underlyingEvents_input R o ov R'
          (adaptedFoldDX R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty).2.2
          (adaptedFold_logical_lawful R o ov R' (decode (adaptedScheduleD R o ov R' items) vec) items CurveCache.empty)
          req v).mp hev)).symm
  exact ⟨adaptedFoldDX_det R o o' ov ov' R' _ _ items CurveCache.empty hag,
    adaptedFoldUnderlying_det R o o' ov ov' R' _ _ items CurveCache.empty hag⟩

end Determinism

/-! ## Authentic determinism: the upstream assembly outputs first, then the transport at that state -/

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

/-- **Authentic schedule and vector determinism.** With the upstream footprint agreements of the reviewed
`assemble_det`, the second oracle pair's pipeline assembles the SAME output — the same payload, hence a handed
state equal to the first; at that equal state, agreement on the first adapted preparation's underlying queries
and on the first compressed fold's underlying queries gives the same adapted schedule, the same compressed
execution with the vector transported along that equality, and the same chronological accounting, logical and
underlying. -/
theorem handoff_adaptedSchedule_det (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) = .assembled res P hok)
    (items : List (DecisionContext × Nat))
    (hprepA : ∀ q, Event.query q ∈ adaptedPrepUnderlying R o ov (handoff R D P hok o ov).state items → q.AgreesWith R o' ov')
    (wA : Fin (cdim (adaptedScheduleD R o ov (handoff R D P hok o ov).state items)) → Parity)
    (hfoldA : ∀ q, Event.query q ∈ adaptedFoldUnderlying R o ov (handoff R D P hok o ov).state
      (decode (adaptedScheduleD R o ov (handoff R D P hok o ov).state items)
        (expand (adaptedScheduleD R o ov (handoff R D P hok o ov).state items) wA)) items CurveCache.empty →
        q.AgreesWith R o' ov') :
    assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11)) =
        .assembled res P hok ∧
      (handoff R D P hok o' ov').state = (handoff R D P hok o ov).state ∧
      adaptedScheduleD R o' ov' (handoff R D P hok o' ov').state items = adaptedScheduleD R o ov (handoff R D P hok o ov).state items ∧
      adaptedCompressedFold R o' ov' (handoff R D P hok o' ov').state items
          (transportVec (adaptedScheduleD_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA) wA) =
        adaptedCompressedFold R o ov (handoff R D P hok o ov).state items wA ∧
      adaptedCompressedChronological R o' ov' (handoff R D P hok o' ov').state items
          (transportVec (adaptedScheduleD_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA) wA) =
        adaptedCompressedChronological R o ov (handoff R D P hok o ov).state items wA ∧
      adaptedCompressedChronologicalUnderlying R o' ov' (handoff R D P hok o' ov').state items
          (transportVec (adaptedScheduleD_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA) wA) =
        adaptedCompressedChronologicalUnderlying R o ov (handoff R D P hok o ov).state items wA := by
  have hdet := (assemble_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11).1
  obtain ⟨_, _, _, _, hchr, hchrU⟩ :=
    adaptedCompressedChronological_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA wA hfoldA
  exact ⟨hdet.trans hout, rfl, adaptedScheduleD_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA,
    (adaptedCompressedFold_det R o o' ov ov' (handoff R D P hok o ov).state items hprepA wA hfoldA).1, hchr, hchrU⟩

end HandoffDet

end TurmiteLean.Parity
