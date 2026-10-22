# Anchor D through conditional completion, the finite fold, provenance, the answer-independent request schedule and finite-vector factorisation — correspondence report

Status: **COMPLETE within its bounded scope; the completion is CONDITIONAL** (written 2026-10-22 21:56 BST). A D-aware conditional interface for a supplied finite list of contexts and budgets, built on the per-trace foundation `traceD` / `traceDQ` of [anchor_d_tracing_report.md](anchor_d_tracing_report.md) with its priority, exact path, zero-fuel D inspection and shared geometry read intact, and reusing `ParityRequest`, the `Event` type, the answer-correctness predicates, the generic indexing, encoding and decoding helpers and the `VecCorrect` premise of the C-aware completion layer, which is unchanged. Six new modules: the D-aware request and completed step (`CompletionD`), the completed fold (`CompletionFoldD`), provenance with core, E, D and external-answer roots and the conditional soundness (`CompletionProvenanceD`), the erasure and answer-independent control flow (`ErasureD`), the D-aware schedule, the request-uniqueness theorem and the finite factorisation (`RequestScheduleD`), and the empty-cache vector interface (`VectorInterfaceD`). An external parity request arises only from a raw `closedWithoutAnchor` outcome, its representative and path established from the new tracer's exact-path and closure theorems, and the closed path's coverage of the component's entry representatives is proved before it justifies caching a supplied label; a D outcome supplies the label 0 and emits no request; exhaustion stays unresolved with the cache unchanged. Per trace and per fold: receipt alignment and cache threading, each raw receipt `traceDQ` at its actual incoming cache, the ordered combined transcript, an empty-cache entry point, lawful oracle domains, finite bounds counting events (the normalisation question and the tile read at zero fuel included); provenance with a D root retaining the recorded state, its `AxisEnd` witness and the label 0, cache hits referring to initial entries or strictly earlier receipts, no unexplained root from the empty cache, insertions restricted to recorded keys; whole-fold finite-footprint determinism for arbitrary oracle and answer functions with successive caches derived through the fold; **every emitted request concerns a component that does not meet the mirror line** and a component meeting the line resolves without a request under adequate fuel (actual geometry only); distinct request positions concern distinct actual components without any answer correctness, hence a positionally injective D-aware schedule with its own indexing proof and the request count bounded by the number of supplied contexts; erasure depending on cache-key presence alone, an answer-independent schedule named through the dummy device, encoding and decoding with reconstruction, agreement-suffices, coordinate correspondence and default irrelevance; and, under the complete explicit assumptions, actual-history soundness of labels, cache entries and decisions with D's zero following from the proved axis theorem independently of external answers, conditional completeness under adequate budgets, and explicit exhaustion without them. Nothing projects the new fold to the old whole fold; no claim of one bit per mirror pair, a literal subsequence of the old schedule, or measured savings is made. No empirical execution occurred. Every proof is kernel-checked (§11).

Branch `lean/anchor-d-completion-2026-10-22` from the reviewed baseline `c8bf1a5cb48a12316f845b8e53bac811b1a55d95`. The commission is recorded verbatim in [anchor_d_completion_instruction_verbatim.md](anchor_d_completion_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the six new imports in `All.lean`); `traceC`, `traceCQ`, `foldX`, `ProvX`, `schedule`, `encode`/`decode` and the vector interface are unchanged and reused where their types fit.

## 1. Sources and the boundary completed

M7 v4 §4's anchor search with D, the per-trace D tracer of the previous milestone, and the completed C-aware completion layer ([parity_input_report.md](parity_input_report.md), [fold_provenance_report.md](fold_provenance_report.md), [request_schedule_report.md](request_schedule_report.md)), whose fold still traces with `traceC`, so a context resolvable only by D stayed an unresolved closed curve there. This milestone lifts the per-trace D results through the completion layer as SEPARATE entry points. The runtime inputs remain the stored record, the restricted geometry and visitedness oracles, the context, the cache, the fuel and an explicitly supplied answer function; actual history, symmetry, component membership and semantic correctness appear only in theorem premises.

## 2. The request of a D-aware trace and the completed step (`TurmiteLean/Parity/CompletionD.lean`)

```lean
noncomputable def requestOfD (r : TraceResultD) : Option ParityRequest     -- closed ⇒ ⟨last recorded state, path⟩, else none
theorem traceD_path_getLastOpt (fuel) : (traceD R o ov ctx c fuel).path.getLast? = some (normalise R o ctx.start)
theorem traceD_request (fuel) (h : outcome = .closedWithoutAnchor) : requestOfD (traceD …) = some ⟨normalise R o ctx.start, (traceD …).path⟩
theorem traceD_request_none (fuel) (h : outcome ≠ .closedWithoutAnchor) : requestOfD (traceD …) = none     -- D outcomes included
theorem traceD_request_some / traceD_request_iff
theorem traceD_closed_path_covers (hR) (hb) (o) (ho) (ov) (ctx) (c) (fuel) (h : outcome = closed) (q) (hq : isEntry q) (hconn : CurveConnected ctx.start q) : q ∈ (traceD …).path
theorem requestD_covers / requestD_path_on_curve / requestD_entry_on_curve
structure CompletedD where raw : TraceResultD; transcript : List Query; input : Option (ParityRequest × Parity); cache : CurveCache
def CompletedD.value / .events / .requests
noncomputable def traceDX (R) (o) (ov) (a : ParityRequest → Parity) (ctx) (c) (fuel) : CompletedD     -- traceDQ, then a request only from a closed raw result
theorem traceDX_raw : (traceDX …).raw = traceD R o ov ctx c fuel;  traceDX_transcript : … = (traceDQ …).2
theorem traceDX_input_closed / traceDX_input_none / traceDX_input_some
theorem traceDX_exhausted (e s) (h : outcome = .exhausted e s) : input = none ∧ value = none ∧ cache = c
theorem traceDX_axis (e' w) (h : outcome = .foundAxis e' w) : input = none ∧ value = some 0 ∧ cache = c.insert (traceD …).path 0
theorem traceDX_value_closed / traceDX_value_open / traceDX_value_some / traceDX_cache_closed / traceDX_cache_open
theorem traceDX_inserted (p) (hp : p ∈ (traceDX …).cache.entries) : p ∈ c.entries ∨ (p.1 ∈ (traceD …).path ∧ (traceDX …).value = some p.2)
theorem traceDX_events / traceDX_events_lawful / traceDX_events_length (≤ 2(fuel+1)+2) / traceDX_requests_length (≤ 1)
theorem traceD_preserves_key / traceDX_preserves_key / traceDQ_hit_first / traceDX_hit_first_events
theorem traceDX_closed_labels (hR hb o ho ov a ctx c fuel req v) (hin : input = some (req, v)) (q) (hq) (hconn) : (traceDX …).cache.lookup q = some v
theorem traceDX_no_request (hR hb o ho ov a ctx c fuel k) (hk : ∃ v, c.lookup k = some v) (hke) (hkc) : (traceDX …).input = none
theorem traceDX_reuse_value … (L) (fuel) (hf : L.length ≤ fuel) : input = none ∧ ∃ v', value = some v'
theorem traceDX_request_not_meetsLine (hR hb o ho ov a ctx c fuel req v) (hin : input = some (req, v)) : ¬ MeetsLine (tiling (lapIter i σ₀)) ctx.start ∧ ¬ MeetsLine … req.entry
theorem traceDX_meetsLine_no_request (hR hb o ho ov a ctx c L fuel) (hf : L.length ≤ fuel) (hmeet : MeetsLine … ctx.start) : input = none ∧ ∃ v, value = some v
theorem traceDX_det (h : ∀ ev ∈ (traceDX R o ov a ctx c fuel).events, ev.AgreesWith R o' ov' a') : traceDX R o' ov' a' ctx c fuel = traceDX R o ov a ctx c fuel
```

The request is a function of the D-aware trace result alone: when the outcome is `closedWithoutAnchor` its entry is the last recorded state — the normalised start by `traceD_path_exact` — and its path the recorded closed path; a D outcome, like every other non-closed outcome, emits nothing (`traceD_request_none`), returns 0 and inserts 0 at the recorded path (`traceDX_axis`); exhaustion requests nothing and leaves the cache unchanged. **Coverage before use**: `traceD_closed_path_covers` (the closed trace probed Q⁰ e₀, …, Qᵗ e₀ with Q^{t+1} e₀ = e₀, so t + 1 is a period at least the minimal one, and every entry representative is some Qⁿ e₀ with n below it) is proved first; `traceDX_closed_labels` then uses it to justify that the supplied label reaches every entry representative of the component. The transcript of a completed step is the D-aware transcript (the normalisation question, the probes and the shared tile reads, at zero fuel included) followed by the input event.

## 3. The completed D-aware fold (`TurmiteLean/Parity/CompletionFoldD.lean`)

```lean
structure ReceiptDX where ctx : DecisionContext; fuel : Nat; cacheBefore : CurveCache; result : CompletedD
def ReceiptDX.combined / ReceiptDX.requests;  def ThreadedDX : CurveCache → List ReceiptDX → CurveCache → Prop
noncomputable def foldDX (R) (o) (ov) (a) : List (DecisionContext × Nat) → CurveCache → List ReceiptDX × CurveCache × List Event
noncomputable def foldDXFromEmpty (R) (o) (ov) (a) (items) := foldDX R o ov a items CurveCache.empty
theorem receiptsDX_align : (foldDX …).1.map (fun rc => (rc.ctx, rc.fuel)) = items;  receiptsDX_length
theorem receiptDX_exec : ∀ rc ∈ (foldDX …).1, rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel
theorem receiptDX_raw : ∀ rc ∈ …, rc.result.raw = (traceDQ R o ov rc.ctx rc.cacheBefore rc.fuel).1 ∧ rc.result.transcript = (traceDQ …).2
theorem receiptsDX_threaded : ThreadedDX c (foldDX …).1 (foldDX …).2.1;  transcriptDX_combined : (foldDX …).2.2 = ReceiptDX.combined (foldDX …).1
theorem foldDX_lawful / foldDX_queries_lawful;  foldDX_requests_length : (requests).length ≤ items.length
theorem foldDX_events_length : (foldDX …).2.2.length ≤ eventBudgetX items;  foldDX_path_lengths;  traceD_cache_length;  traceDX_cache_length;  foldDX_cache_growth (keyBudget)
theorem foldDX_key_persists / foldDX_key_persists_after
theorem foldDX_exhaustion_explicit : … outcome = .exhausted e s → input = none ∧ value = none ∧ cache = cacheBefore
theorem foldDX_axis_explicit : … outcome = .foundAxis e' w → input = none ∧ value = some 0 ∧ cache = cacheBefore.insert raw.path 0 ∧ ∃ n ≤ fuel, power n (normalise start) = e' ∧ cacheBefore.lookup e' = none ∧ AxisWitness R o e' w
theorem foldDX_det (h : ∀ ev ∈ (foldDX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') : foldDX R o' ov' a' items c = foldDX R o ov a items c
theorem foldDX_complete (hR hb o ho ov a items c) (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod … (normalise R o x.1.start), L.length ≤ x.2) : ∀ rc ∈ …, ∃ v, rc.result.value = some v
theorem foldDX_requests_distinct (hR hb o ho ov a items c j j') (hjj : j < j') (rc rc') (hj hj') (req req' v v') (hin) (hin') : ¬ CurveConnected req.entry req'.entry
theorem foldDX_requests_distinct_entries … : req.entry ≠ req'.entry
theorem foldDX_requests_not_meetsLine (hR hb o ho ov a items c) : ∀ rc ∈ …, ∀ req v, rc.result.input = some (req, v) → ¬ MeetsLine … rc.ctx.start ∧ ¬ MeetsLine … req.entry
theorem foldDX_scheduled_not_meetsLine … : ∀ req ∈ ReceiptDX.requests (foldDX …).1, ¬ MeetsLine … req.entry
theorem foldDX_meetsLine_no_request … : ∀ rc ∈ …, (∃ L, L.length ≤ rc.fuel) → MeetsLine … rc.ctx.start → input = none ∧ ∃ v, value = some v
theorem foldDX_meetsLine_no_request_of_budget … (hbudget) : ∀ rc ∈ …, MeetsLine … rc.ctx.start → input = none ∧ ∃ v, value = some v
```

Duplicates in the supplied list are preserved (`receiptsDX_align`), each receipt records its actual incoming cache (`receiptsDX_threaded`), and the combined transcript is the ordered concatenation of geometry/visitedness events and external-answer events. The bounds reuse the generic budgets: at most two query events per recorded state plus one for the normalisation plus one input per context — events, not distinct cells. **The request population**: `foldDX_requests_distinct` is the uniqueness argument — the earlier request's supplied answer labelled every entry representative of its component (`traceDX_closed_labels`, from coverage), cached-key presence persisted to the later step (`foldDX_key_persists_after`), and a trace that closes misses the cache at its own start (`closed_periodD`); no premise on the answers' values enters, only their presence. `foldDX_requests_not_meetsLine` lifts `traceD_closed_not_meetsLine` to every receipt under the actual-geometry hypotheses of that theorem alone; `foldDX_meetsLine_no_request` is the no-request guarantee under adequate fuel (the context may resolve through a hit, E or a core anchor before D).

## 4. Provenance and conditional soundness (`TurmiteLean/Parity/CompletionProvenanceD.lean`)

```lean
inductive ProvDX (c₀ : CurveCache) (rs : List ReceiptDX) : Nat → LatticeHalfEdge → Parity → Prop
  | initial : (k, v) ∈ c₀.entries → ProvDX c₀ rs b k v
  | core    : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundCoreAnchor w s v → ProvDX c₀ rs b k v
  | anchorE : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundDecisionAnchor e' v → ProvDX c₀ rs b k v
  | axis    : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .foundAxis e' w → ProvDX c₀ rs b k 0
  | input   : j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvDX c₀ rs b k v
  | hit     : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v → ProvDX c₀ rs j e' v → ProvDX c₀ rs b k v
inductive ProvDXE (rs) : Nat → LatticeHalfEdge → Parity → Prop        -- the same without `initial`
theorem ProvDX.mono / ProvDX.shift / provDX_of_empty
theorem receiptDX_explains (ctx fuel c rs) : ∀ p ∈ (traceDX R o ov a ctx c fuel).cache.entries, ProvDX c (⟨ctx, fuel, c, traceDX …⟩ :: rs) 1 p.1 p.2
theorem foldDX_prov : (∀ p ∈ final.entries, ProvDX c receipts receipts.length p.1 p.2) ∧ (∀ j rc, receipts[j]? = some rc → ∀ e' v, raw.outcome = .cacheHit e' v → ProvDX c receipts j e' v)
theorem foldDXFromEmpty_prov : the same with ProvDXE
theorem foldDX_entries_observed : ∀ p ∈ final.entries, p ∈ c.entries ∨ ∃ rc ∈ receipts, p.1 ∈ rc.result.raw.path ∧ rc.result.value = some p.2
theorem receiptDX_axis_root (items c j rc) (hj) (e' w) (hout : raw.outcome = .foundAxis e' w) : input = none ∧ value = some 0 ∧ ∃ n ≤ rc.fuel, power n (normalise R o rc.ctx.start) = e' ∧ AxisWitness R o e' w
theorem traceDX_sound (hR hb hi hρ o ho ov hov a ctx hv c hc hk fuel) (ha : ∀ req v, input = some (req, v) → AnswerCorrect σ₀ hb i req v) : Sound cache ∧ KeysEntry ∧ ∀ v, value = some v → historyParity ctx.start = v ∧ decisionParity σ₀ i ctx = ctx.kind.bitOf v
theorem receiptsDX_sound (hR hb hi hρ o ho ov hov a) (items c) (hvalid) (ha : AnswersCorrectOn σ₀ hb i a (ReceiptDX.requests (foldDX …).1)) (hc hk) : per-receipt soundness ∧ final Sound ∧ KeysEntry
theorem foldDX_axis_history (hR hb hρ o ho ov a items c hvalid) : ∀ rc ∈ …, ∀ e' w, raw.outcome = .foundAxis e' w → historyParity σ₀ hb i rc.ctx.start = 0 ∧ rc.result.value = some 0
theorem provDX_history … (h : ProvDX c (foldDX …).1 b k v) : historyParity σ₀ hb i k = v
theorem foldDX_decisions_correct / foldDXFromEmpty_decisions_correct : ∀ rc ∈ …, ∀ v, value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem foldDX_axis_decision (hR hb hi hρ o ho ov a items c hvalid) : … .foundAxis e' w → value = some 0 ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf 0
theorem foldDX_complete_correct … (hbudget) : ∀ rc ∈ …, ∃ v, value = some v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem foldDX_decisions_ext : determinism combined with soundness across two actual returns
```

**Provenance rules.** Core, E, D and external-answer roots are distinct constructors; a D root derives the label ZERO and carries the receipt whose raw outcome is `foundAxis e' w` — `receiptDX_axis_root` recovers from it the recorded state as a directed state within the budget with its `AxisWitness`, value 0 and no input; a hit refers to an initial entry or to a strictly earlier receipt (`ProvDX.hit` at index j derives from receipts below j); from the empty cache every label has a justified root with no initial entry (`foldDXFromEmpty_prov`); every added entry is a recorded key of some receipt carrying its returned value (`foldDX_entries_observed`), so inspecting a tile mate creates no key for an unrecorded state. **Soundness.** D's zero is `traceD_axis_sound` — the recorded D state lies on the start's curve, the start is off the origin component by the context's validity, and the completed axis-zero theorem applies — so `foldDX_axis_history` needs the realising record, block alignment, reflection invariance, a correct rotor oracle and valid contexts only: no answer correctness, no sound initial cache, no visitedness correctness, no odd return. The value, cache and decision theorems add the odd return (the decision formulas and the parity transfer along a curve), correct visitedness, a sound initial cache and `AnswersCorrectOn` on the requests the fold ACTUALLY emits. The curve label τ stays distinct from the decision bit: `bitOf 0` is 0 at node 7 and 1 at node 11.

## 5. Erasure and answer-independent control flow (`TurmiteLean/Parity/ErasureD.lean`)

```lean
inductive ShapeD | cacheHit (e) | foundCoreAnchor (w) (k) | foundDecisionAnchor (e) | foundAxis (e) (which : AxisEnd) | closedWithoutAnchor | exhausted (e) (steps)
def TraceOutcomeD.shape;  structure ErasedResultD where shape : ShapeD; path; keys;  def TraceResultD.erase
theorem requestOfD_of_erase (r r') (h : r.erase = r'.erase) : requestOfD r = requestOfD r'
theorem traceFromDQ_erase (hk : c.keys = c'.keys) : ∀ fuel e steps path, (… c …).1.erase = (… c' …).1.erase ∧ (… c …).2 = (… c' …).2
theorem traceDQ_erase / traceD_erase
structure ErasedCompletedD;  def CompletedD.erase;  def ErasedCompletedD.events;  structure ErasedReceiptD;  def ReceiptDX.erase;  def eraseFoldD
theorem traceDX_erase (hk : c.keys = c'.keys) (a a') : (traceDX R o ov a ctx c fuel).erase = (traceDX R o ov a' ctx c' fuel).erase
theorem foldDX_erase : c.keys = c'.keys → receipts.map erase equal ∧ final keys equal ∧ events.map erase equal
theorem foldDX_erase_eq / foldDX_answer_indep / foldDX_requests_indep / foldDX_paths_indep / foldDX_transcripts_indep / foldDX_shapes_indep / foldDX_structure_indep / foldDX_keys_indep / foldDX_events_indep
```

The erased behaviour depends on cache-key presence, not on cached label values: with equal key lists the D-aware execution has the same shapes (the D state and its endpoint witness, the exhausted state with its step count), paths, query transcripts (the normalisation question and the tile reads, at zero fuel included), request identities and resulting keys — the hit branch returns possibly different values but the same shape and keys, and every other branch is value-blind. The induction derives each next key list from the preceding step; nothing assumes the evolving caches agree.

## 6. The schedule, request uniqueness and the factorisation (`TurmiteLean/Parity/RequestScheduleD.lean`)

```lean
noncomputable def scheduleD (R) (o) (ov) (items) : List ParityRequest := ReceiptDX.requests (foldDXFromEmpty R o ov dummyAnswer items).1
theorem scheduleD_eq (a) : ReceiptDX.requests (foldDXFromEmpty R o ov a items).1 = scheduleD R o ov items
theorem scheduleD_length : (scheduleD R o ov items).length ≤ items.length
def requestsBeforeD;  theorem requestsD_position : (ReceiptDX.requests rs)[requestsBeforeD rs j]? = some req
theorem requestsD_posInjective : (distinct requests at distinct receipt positions) → PosInjective (ReceiptDX.requests rs)
theorem scheduleD_posInjective (hR hb o ho ov items) : PosInjective (scheduleD R o ov items)
theorem scheduleD_not_meetsLine (hR hb o ho ov items) : ∀ req ∈ scheduleD R o ov items, ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry
theorem traceDX_ext / foldDX_ext / foldDX_ext_schedule (h : ∀ req ∈ scheduleD …, a req = a' req) : foldDXFromEmpty R o ov a' items = foldDXFromEmpty R o ov a items
theorem foldDX_decode_encode (a) : foldDXFromEmpty R o ov (decode (scheduleD …) (encode (scheduleD …) a)) items = foldDXFromEmpty R o ov a items
theorem decodeD_outside_irrelevant;  foldDX_vector_requests : requests of the vector fold = scheduleD R o ov items
theorem foldDX_vector_inputs : every recorded input is a scheduled request with the coordinate at its first schedule position as its answer
theorem foldDX_vector_coordinate (hinj : PosInjective (scheduleD …)) (i) : ∃ rc ∈ …, rc.result.input = some ((scheduleD …)[i], vec i)
theorem foldDX_vector_order : the request of the receipt at position j is the scheduled request at position requestsBeforeD receipts j
```

**Vector indexing.** The D-aware schedule is named from the empty-cache fold with the dummy answer function (a mathematical device, never asserted correct) after answer-independence (`foldDX_requests_indep`) makes the name well defined; its positional injectivity is derived from the NEW request-uniqueness theorem `foldDX_requests_distinct_entries` through the generic `requestsD_posInjective` — its own indexing proof; nothing identifies its coordinates with those of the C-aware `schedule`. The generic `indexOfOpt`, `encode`, `decode`, `decode_encode`, `decode_getElem` and `decode_default` are reused on the new schedule. Reconstruction, agreement-suffices, coordinate use (each emitted input uses its coordinate; every coordinate is used under positional injectivity) and default irrelevance are the five requested properties.

## 7. The vector interface and conditional actual-history correctness (`TurmiteLean/Parity/VectorInterfaceD.lean`)

```lean
theorem answersCorrectOn_foldD_of_vec (σ₀ hb i R o ov items vec) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) : AnswersCorrectOn σ₀ hb i (decode (scheduleD …) vec) (ReceiptDX.requests (foldDX R o ov (decode …) items CurveCache.empty).1)
def InputsAreCoordinatesD;  theorem vectorD_exhaustion_explicit / vectorD_axis_explicit / vectorD_provenance / vectorD_input_root_coordinate / vectorD_axis_root
theorem vectorD_decisions_correct (hR hb hi hρ o ho ov hov items hvalid vec hvec) : ∀ rc ∈ …, ∀ v, value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem vectorD_complete (hR hb o ho ov items vec hbudget) / vectorD_complete_correct / vectorD_prov_history
theorem vectorD_axis_history (hR hb hρ o ho ov items hvalid vec) / vectorD_axis_decision (+ hi)     -- no vector correctness
theorem vectorD_requests_not_meetsLine (hR hb o ho ov items vec) / vectorD_meetsLine_no_request (+ hbudget)
theorem vectorD_decisions_ext : determinism combined with soundness for two correct vectors across two actual returns
```

Vector correctness is required only on the D-aware schedule, i.e. on the requests the D-aware fold actually emits (`answersCorrectOn_foldD_of_vec`, through the first schedule position, no injectivity needed in this direction).

## 8. Premises, by theorem

* **Operational, no semantic premise**: everything in §§2–3 and §5–6 not listed below — the request construction, the completed step's case analysis, the fold structure, bounds, key persistence, explicit exhaustion and D outcomes, determinism, erasure, answer-independence, the schedule's definition and `scheduleD_eq`, the factorisation theorems (`foldDX_vector_coordinate` takes positional injectivity as a hypothesis).
* **Actual geometry only** (`hR : RealisesArcs R σ₀ i`, `hb : BlockAligned σ₀`, `ho : RotorOracleCorrect`; no reflection invariance, no odd return, no visitedness correctness, no answer correctness, no cache soundness): `traceD_closed_path_covers`, `requestD_covers`, `traceDX_closed_labels`, `traceDX_no_request`, `traceDX_reuse_value`, `traceDX_request_not_meetsLine`, `traceDX_meetsLine_no_request`, `foldDX_complete`, `foldDX_requests_distinct(_entries)`, `foldDX_requests_not_meetsLine`, `foldDX_scheduled_not_meetsLine`, `foldDX_meetsLine_no_request(_of_budget)`, `scheduleD_posInjective`, `scheduleD_not_meetsLine`, `vectorD_complete`, `vectorD_requests_not_meetsLine`, `vectorD_meetsLine_no_request`.
* **D's label** (`hρ : ReflInvariant σ₀` and valid contexts added; still no odd return, no answer correctness, no sound cache, no visitedness correctness): `foldDX_axis_history`, `vectorD_axis_history`; the decision form (`foldDX_axis_decision`, `vectorD_axis_decision`) adds `hi : i % 2 = 1` for the decision formulas.
* **Full soundness** (`hR`, `hb`, `hi`, `hρ`, `ho`, `hov`, valid contexts, a sound initial cache with entry keys — or the empty cache — and `AnswersCorrectOn` on the fold's emitted requests, or `VecCorrect` on the D-aware schedule): `traceDX_sound`, `receiptsDX_sound`, `provDX_history`, `foldDX_decisions_correct`, `foldDXFromEmpty_decisions_correct`, `foldDX_complete_correct`, `foldDX_decisions_ext`, `vectorD_decisions_correct`, `vectorD_complete_correct`, `vectorD_prov_history`, `vectorD_decisions_ext`.

Caches, derivations and soundness are at ONE fixed return T_i throughout; nothing is extended to nonsymmetric starts or arbitrary class-𝒜 certificates.

## 9. Proved versus deferred

* **Proved**: the D-aware completion layer of §§2–7, separately from the unchanged C-aware layer.
* **Deferred**: mirror caching, mirror-pair vector compression, automatic context and budget generation, executable extraction, the complete M6/M7 transducer. Not claimed: that the new completed fold projects to the old whole fold (D changes values, cache contents and later requests), one bit per mirror pair, a literal subsequence relation between the two schedules, measured savings, parity elimination, necessity on R, state closure or any asymptotic behaviour.

## 10. Classical decisions; model versus implementation

`requestOfD` tests the outcome constructor and the last recorded state; the completed step matches on the optional request; `scheduleD` is named through `dummyAnswer`; `encode`/`decode` are the generic noncomputable helpers. Everything is a proved property of the existing noncomputable operational model, not executable code; operational determinism (`foldDX_det`) is separate from semantic correctness.

## 11. Verification evidence (`docs/anchor_d_completion_evidence/`)

`docs/anchor_d_tracing_evidence` was added to the verifier's protected archives (header, Python list; the six new modules in the compile loop), and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/anchor_d_completion_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](anchor_d_completion_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the fifty-six modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](anchor_d_completion_evidence/theorem_statements.txt), 1468 named declarations, 178 added by this milestone — 151 theorems and 28 definitions across the six modules), the kernel dependency audit over 3028 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](anchor_d_completion_evidence/kernel_axiom_audit.txt)), no placeholder token in the 58 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](anchor_d_completion_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The eighteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` and `git status --porcelain` over them are empty); the only changes to existing files are the six new imports in `All.lean`, the regenerated `TheoremStatements.lean` (178 added lines, none removed) and the verifier (its header, the protected list gaining `docs/anchor_d_tracing_evidence`, the six new modules in the compile loop). No existing definition or theorem signature changed. Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](anchor_d_completion_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](anchor_d_completion_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, all seventeen earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty-nine refusals with status 2, no build invoked, the replica's checksum unchanged.

## 12. Remaining gaps

* The deferred items of §9, first among them mirror caching and the mirror-pair compression of the vector, and automatic context and budget production.
* The soundness theorems concern block-aligned reflection-invariant starts at actual returns (odd where the decision formulas require it) and valid supplied contexts; the request population's exclusion from the mirror line is geometric and unconditional on answers, but what it says about the SIZE of the D-aware schedule relative to the C-aware one is not stated — no counting claim is made.
* Completion under adequate budgets needs the component periods established externally; without them exhaustion is explicit and nothing is concluded from an exhausted prefix.
