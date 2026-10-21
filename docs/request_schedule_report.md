# An answer-independent request schedule and the finite parity-input factorisation of the completed supplied-context fold — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 22:46 BST). An execution erasure that forgets parity labels while retaining cache keys (order and duplicates), outcome constructors and locations (exhaustion with its state and step count), recorded paths, geometry/visitedness transcripts, and requests with their positions; the cache relation that equal key lists give equivalent lookup presence or absence; answer-independent control flow — for a fixed record, restricted oracles, contexts and budgets, changing the parity-answer function preserves the erased execution (the ordered request list, the observed paths, the query transcripts, the erased outcome shapes, the receipt structure, the final cache keys), with the key list of each next step derived from the preceding one; the empty-cache request schedule, determined by the permitted operational inputs and equal to the requests of `foldXFromEmpty` for every answer function, with request order accounted for and positional injectivity derived at an actual return from the completed distinct-component theorem; the finite factorisation of the completed fold through an answer vector indexed by the schedule (encoding, reconstruction, reproduction of the complete fold result, agreement on the schedule suffices, coordinate–request correspondence under the injectivity premise); and, under a separately stated vector-correctness premise, decision correctness, completion, unchanged explicit exhaustion, provenance identifying supplied labels with their coordinates, and determinism combined with soundness. No empirical execution occurred. Every proof is kernel-checked (§9).

Branch `lean/request-schedule-2026-10-21` from the reviewed baseline `f1cafb24c71c3e32a90ea4dbc07b32dc8755352d`. The instruction is recorded verbatim in [request_schedule_instruction_verbatim.md](request_schedule_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`).

## 1. Sources and the question

M7_PARITY_REDUCTION.md v4 §4 and the completed reports through [parity_input_report.md](parity_input_report.md). The completed fold `foldX` accepts an answer function on requests; its requests are finite and, at an actual return, distinct by component. The question settled here is whether the request schedule and the geometric search depend on the supplied parity values. The answer is operational and unconditional: they do not (§3). The schedule may still depend on the record, its stored parity fields (π included), the geometry and visitedness answers, the supplied contexts and the budgets; nothing here eliminates any of those.

## 2. The erasure (`TurmiteLean/Parity/Erasure.lean`)

```
inductive ShapeC | cacheHit (e) | foundCoreAnchor (w) (k) | foundDecisionAnchor (e) | closedWithoutAnchor | exhausted (e) (steps)
def TraceOutcomeC.shape : TraceOutcomeC → ShapeC                 -- constructor and location, label dropped
def CurveCache.keys (c) : List LatticeHalfEdge := c.entries.map Prod.fst   -- order and duplicates kept
theorem CurveCache.keys_insert (c) (keys) (v) : (c.insert keys v).keys = keys ++ c.keys
structure ErasedResult where shape : ShapeC; path : List LatticeHalfEdge; keys : List LatticeHalfEdge
def TraceResult.erase (r) : ErasedResult := ⟨r.outcome.shape, r.path, r.cache.keys⟩
inductive ErasedEvent | query (q : Query) | input (req : ParityRequest)          -- a question keeps its answer; an input keeps its request
def Event.erase : Event → ErasedEvent
structure ErasedCompleted where raw : ErasedResult; transcript : List Query; request : Option ParityRequest; keys : List LatticeHalfEdge
def Completed.erase (r) : ErasedCompleted := ⟨r.raw.erase, r.transcript, r.input.map Prod.fst, r.cache.keys⟩
structure ErasedReceipt where ctx : DecisionContext; fuel : Nat; keysBefore : List LatticeHalfEdge; result : ErasedCompleted
def ReceiptX.erase (rc) : ErasedReceipt := ⟨rc.ctx, rc.fuel, rc.cacheBefore.keys, rc.result.erase⟩
def eraseFold (x : List ReceiptX × CurveCache × List Event) := (x.1.map ReceiptX.erase, x.2.1.keys, x.2.2.map Event.erase)
```

Every projection is a function of operational data; no actual history and no semantic component membership enter. A request's position is its receipt's position; `requestOf_of_erase` shows the request is a function of the erased raw result (closure is a shape, the path is kept). Exhaustion keeps its state and step count.

**The cache relation.** `lookupList_none_iff`, `CurveCache.lookup_none_iff_keys` (`c.lookup e = none ↔ e ∉ c.keys`), `CurveCache.lookup_present_iff_keys` (`(∃ v, c.lookup e = some v) ↔ e ∈ c.keys`), and hence `lookup_none_of_keys_eq` / `lookup_present_of_keys_eq`: caches with equal key lists give equivalent lookup absence and presence even when the looked-up values differ — the relation the induction needs.

## 3. Answer-independent control flow (operational, unconditional)

```
theorem traceFromCQ_erase (hk : c.keys = c'.keys) : ∀ fuel e steps path,
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).1.erase = (traceFromCQ R o ov ctx e₀ c' fuel e steps path).1.erase ∧
    (traceFromCQ R o ov ctx e₀ c fuel e steps path).2 = (traceFromCQ R o ov ctx e₀ c' fuel e steps path).2
theorem traceCQ_erase (hk) (fuel) : (traceCQ R o ov ctx c fuel).1.erase = (traceCQ R o ov ctx c' fuel).1.erase ∧ (traceCQ …).2 = (traceCQ …).2
theorem traceC_erase (hk) (fuel) : (traceC R o ov ctx c fuel).erase = (traceC R o ov ctx c' fuel).erase
theorem traceCX_erase (hk : c.keys = c'.keys) (a a') : (traceCX R o ov a ctx c fuel).erase = (traceCX R o ov a' ctx c' fuel).erase
theorem foldX_erase (a a') : ∀ items c c', c.keys = c'.keys →
    (foldX R o ov a items c).1.map ReceiptX.erase = (foldX R o ov a' items c').1.map ReceiptX.erase ∧
    (foldX R o ov a items c).2.1.keys = (foldX R o ov a' items c').2.1.keys ∧
    (foldX R o ov a items c).2.2.map Event.erase = (foldX R o ov a' items c').2.2.map Event.erase
theorem foldX_erase_eq … (hk) : eraseFold (foldX R o ov a items c) = eraseFold (foldX R o ov a' items c')
theorem foldX_answer_indep (items) (c) : eraseFold (foldX R o ov a items c) = eraseFold (foldX R o ov a' items c)
theorem foldX_requests_indep / foldX_paths_indep / foldX_transcripts_indep / foldX_shapes_indep / foldX_structure_indep / foldX_keys_indep / foldX_events_indep
```

The cache premise is generalised to equal key lists; at each state the trace's lookup is present or absent in both caches alike (§2), the E test, the probe and the step do not read the cache, and every insertion prepends the same keys (`keys_insert`), so the resulting key lists are equal — derived, never assumed. The completed step's request is a function of the erased raw result, so both executions emit the same request; the supplied answers may differ, and only the labels do. The fold threads the derived key-list equality into the next step. The statements hold for ARBITRARY answer functions: nothing assumes answer correctness or agreement between the two functions' values. The transcript is retained with every question and answer — the possible normalisation rotor question before an immediate hit included — and exhaustion stays explicit in the shape.

## 4. The request schedule (`TurmiteLean/Parity/RequestSchedule.lean`)

```
def dummyAnswer : ParityRequest → Parity := fun _ => 0
noncomputable def schedule (R) (o) (ov) (items) : List ParityRequest := ReceiptX.requests (foldXFromEmpty R o ov dummyAnswer items).1
theorem schedule_eq (R o ov) (a) (items) : ReceiptX.requests (foldXFromEmpty R o ov a items).1 = schedule R o ov items
def requestsBefore (rs : List ReceiptX) (j : Nat) : Nat := (ReceiptX.requests (rs.take j)).length
theorem requests_position (rs) (j) (rc) (hj : rs[j]? = some rc) (req) (v) (hin : rc.result.input = some (req, v)) :
    (ReceiptX.requests rs)[requestsBefore rs j]? = some req
def PosInjective (l : List ParityRequest) : Prop := ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
theorem requests_posInjective (rs) (hd : requests at distinct receipt positions are distinct) : PosInjective (ReceiptX.requests rs)
theorem schedule_posInjective (hR : RealisesArcs R σ₀ i) (hb) (o) (ho : RotorOracleCorrect σ₀ hb i R o) (ov) (items) : PosInjective (schedule R o ov items)
```

The schedule is the empty-cache fold's ordered request list, determined by the record, the restricted oracles, the supplied contexts and the budgets. The constant `dummyAnswer` is a mathematical construction used only to NAME it, after answer-independence has been proved; `schedule_eq` is the independence theorem specialised to the empty cache. It is never evaluated on trajectory data and never asserted to be correct. `requests_position` accounts for request order: the request of the receipt at position j is at position `requestsBefore rs j` of the request list. Positional injectivity — the uniqueness needed to index requests — is DERIVED at an actual return with a correct rotor oracle from the completed distinct-component theorem (`foldX_requests_distinct_entries`), through `requests_posInjective`; nothing assumes it silently, and the theorems that need it take it as the explicit premise `PosInjective (schedule R o ov items)`. The population stays the curves unresolved by the implemented core/E/cache search; the axis anchor D and the mirror reduction remain deferred.

## 5. The finite factorisation

```
noncomputable def indexOfOpt : List ParityRequest → ParityRequest → Option Nat      -- the first position
theorem indexOfOpt_some : indexOfOpt l x = some i → ∃ h : i < l.length, l[i] = x
theorem indexOfOpt_of_mem : x ∈ l → ∃ i, indexOfOpt l x = some i
theorem indexOfOpt_getElem (hinj : PosInjective l) (i) (hi) : indexOfOpt l l[i] = some i
noncomputable def encode (sched) (a) : Fin sched.length → Parity := fun i => a (sched[i.1]'i.2)
noncomputable def decode (sched) (vec : Fin sched.length → Parity) : ParityRequest → Parity :=
  fun req => match indexOfOpt sched req with | some i => if h : i < sched.length then vec ⟨i, h⟩ else 0 | none => 0
theorem decode_encode (sched) (a) (req) (hreq : req ∈ sched) : decode sched (encode sched a) req = a req
theorem decode_getElem (sched) (hinj) (vec) (i) (hi) : decode sched vec (sched[i]) = vec ⟨i, hi⟩
theorem decode_default (sched) (vec) (req) (h : req ∉ sched) : decode sched vec req = 0
theorem traceCX_ext (a a') … (h : ∀ req, requestOf (traceCQ R o ov ctx c fuel).1 = some req → a req = a' req) : traceCX R o ov a' ctx c fuel = traceCX R o ov a ctx c fuel
theorem foldX_ext (a a') : ∀ items c, (∀ req ∈ ReceiptX.requests (foldX R o ov a items c).1, a req = a' req) → foldX R o ov a' items c = foldX R o ov a items c
theorem foldX_ext_schedule (items) (a a') (h : ∀ req ∈ schedule R o ov items, a req = a' req) : foldXFromEmpty R o ov a' items = foldXFromEmpty R o ov a items
theorem foldX_decode_encode (items) (a) : foldXFromEmpty R o ov (decode (schedule R o ov items) (encode (schedule R o ov items) a)) items = foldXFromEmpty R o ov a items
theorem decode_outside_irrelevant (items) (vec) (a') (h : ∀ req ∈ schedule …, decode … vec req = a' req) : foldXFromEmpty R o ov a' items = foldXFromEmpty R o ov (decode … vec) items
theorem foldX_vector_requests (items) (vec) : ReceiptX.requests (foldXFromEmpty R o ov (decode … vec) items).1 = schedule R o ov items
theorem foldX_vector_inputs (items) (vec) : ∀ rc ∈ receipts, ∀ req v, rc.result.input = some (req, v) → ∃ i : Fin n, sched[i] = req ∧ v = vec i
theorem foldX_vector_coordinate (items) (hinj : PosInjective (schedule R o ov items)) (vec) (i : Fin n) : ∃ rc ∈ receipts, rc.result.input = some (sched[i], vec i)
theorem foldX_vector_order (items) (vec) (j) (rc) (hj : receipts[j]? = some rc) (req) (v) (hin) : sched[requestsBefore receipts j]? = some req
```

(`sched` abbreviates `schedule R o ov items`, `n` its length, `receipts` the receipts of `foldXFromEmpty R o ov (decode sched vec) items`.) With n the schedule length, an answer vector is `Fin n → Parity`, indexed by the ordered schedule. `encode` reads an answer function on the scheduled requests; `decode` reconstructs an answer function from a vector at each request's first schedule position, with the default 0 outside the schedule. The default is irrelevant: `foldX_ext_schedule` (from `foldX_ext`, a direct induction — each step depends on the answer function only at its own request) shows that answer functions agreeing on the schedule produce IDENTICAL completed executions, and `foldX_decode_encode` that encoding then reconstructing reproduces the complete original fold result — receipts, supplied answers, decisions, cache and transcript — as one equation. For arbitrary vectors: every recorded input is a scheduled request with the coordinate at its first position as its answer (`foldX_vector_inputs`, no injectivity needed); under positional injectivity every coordinate is used — the i-th scheduled request is emitted with the i-th coordinate (`foldX_vector_coordinate`, through `decode_getElem`); and the request recorded by the receipt at position j is the scheduled request at position `requestsBefore receipts j` (`foldX_vector_order`).

**A mathematical factorisation only.** No executable implementation, no cheaper execution and no free preliminary geometry pass is claimed. The transcript of the existing fold is the work that fold records (its questions and requests); whatever work a future implementation would perform to construct the schedule before answers are available — a first pass that records requests without answering them, say — is not described, measured or claimed here.

## 6. Conditional actual-history correctness (`TurmiteLean/Parity/VectorInterface.lean`)

```
def VecCorrect (σ₀) (hb) (i) (sched) (vec : Fin sched.length → Parity) : Prop := ∀ j : Fin sched.length, historyParity σ₀ hb i (sched[j.1]'j.2).entry = vec j
theorem answersCorrectOn_of_vec (σ₀ hb i) (sched) (vec) (hvec : VecCorrect σ₀ hb i sched vec) : AnswersCorrectOn σ₀ hb i (decode sched vec) sched
theorem answersCorrectOn_fold_of_vec … : AnswersCorrectOn σ₀ hb i (decode sched vec) (ReceiptX.requests (foldX R o ov (decode sched vec) items CurveCache.empty).1)
theorem vector_decisions_correct (hR) (hb) (hi : i % 2 = 1) (o) (ho) (ov) (hov) (items) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (vec) (hvec : VecCorrect σ₀ hb i sched vec) :
    ∀ rc ∈ receipts, ∀ v, rc.result.value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem vector_complete (hR) (hb) (o) (ho) (ov) (items) (vec) (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod …, L.length ≤ x.2) : ∀ rc ∈ receipts, ∃ v, rc.result.value = some v
theorem vector_complete_correct … (hvec) (hbudget) : ∀ rc ∈ receipts, ∃ v, rc.result.value = some v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem vector_exhaustion_explicit (R o ov items) (vec) : ∀ rc ∈ receipts, ∀ e s, rc.result.raw.outcome = .exhausted e s → rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore
def InputsAreCoordinates (sched) (vec) (rs) : Prop := ∀ rc ∈ rs, ∀ req v, rc.result.input = some (req, v) → ∃ j : Fin sched.length, sched[j] = req ∧ v = vec j
theorem vector_provenance (R o ov items) (vec) : (every final entry has a ProvXE derivation at bound receipts.length) ∧ (every cache-hit value has one at its receipt's index) ∧ InputsAreCoordinates sched vec receipts
theorem vector_input_root_coordinate … (hj : receipts[j]? = some rc) (hin : rc.result.input = some (req, v)) : ∃ i : Fin n, sched[i] = req ∧ v = vec i
theorem vector_prov_history … (hvec) (h : ProvX CurveCache.empty receipts b k v) : historyParity σ₀ hb i k = v
theorem vector_decisions_ext (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') … (vec) (vec') (hvec) (hvec') (hagree : agreement on the first execution's complete footprint, parity answers included) :
    the two vector folds are equal ∧ ∀ rc ∈ receipts, ∀ v, rc.result.value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v
```

Vector correctness is stated separately from every operational definition: each coordinate equals the actual crossing parity of its scheduled request's entry at the fixed return. The existing answer-correctness premise follows from it on the schedule (`answersCorrectOn_of_vec`, through each request's first position, so no injectivity is needed for this direction), and the four requested conclusions are then instances of the completed soundness proofs: decision correctness for the empty-cache vector interface, completion under adequate supplied budgets (established externally), unchanged explicit exhaustion behaviour without that premise, and provenance identifying every supplied label with its recorded vector coordinate (every input root of a derivation is a scheduled request carrying a coordinate). Nothing encodes correct decisions in the vector or the schedule: the vector is a free finite input, the schedule a function of the permitted operational inputs, and correctness a premise. The odd block-aligned return, the realising record, the correct restricted oracles and the valid supplied contexts remain explicit semantic premises.

## 7. Operational theorems, semantic premises, remaining dynamical questions

* **Operational theorems** (no σ₀, no history, no correctness premise; they hold for arbitrary answer functions and vectors): the cache relation; `traceFromCQ_erase`, `traceCQ_erase`, `traceC_erase`, `traceCX_erase`, `foldX_erase` and its corollaries; `schedule_eq`; `requests_position`; `requests_posInjective` (from a distinctness hypothesis on receipts); the indexing lemmas; `decode_encode`, `decode_getElem`, `decode_default`; `traceCX_ext`, `foldX_ext`, `foldX_ext_schedule`, `foldX_decode_encode`, `decode_outside_irrelevant`; `foldX_vector_requests`, `foldX_vector_inputs`, `foldX_vector_order`; `vector_exhaustion_explicit`; `vector_provenance`, `vector_input_root_coordinate`. `foldX_vector_coordinate` and `decode_getElem` take positional injectivity as an explicit premise.
* **Semantic premises** (hypotheses, never conclusions): the odd block-aligned return, the realising record, the correct rotor and visitedness oracles, the valid supplied contexts, sufficient budgets from component periods, and `VecCorrect` (equivalently `AnswersCorrectOn` on the schedule). `schedule_posInjective` needs the actual return and the correct rotor oracle; `vector_decisions_correct`, `vector_complete_correct`, `vector_prov_history` and `vector_decisions_ext` need all of them. Correctness of the supplied bits is proved nowhere: no source of answers exists in the formalisation.
* **Remaining dynamical questions** (not addressed): whether the supplied bits are necessary on R; whether the request population is minimal (D and the mirror reduction remain deferred); whether geometry and visitedness determine the bits' values; any parity elimination, state closure, scaling law or asymptotic conclusion; the twin theorem; automatic context production and budget selection; the complete M6/M7 transducer. Caches stay at one fixed return.

## 8. Classical decisions; model versus extraction

`requestOf`'s closure test and `indexOfOpt`'s equality test on requests are classical decisions; `decode` is a total noncomputable function, as are `schedule`, `traceCX` and `foldX`. These are the proved operational model, not extracted executable code; the factorisation is mathematical (§5). No running time, asymptotic growth, distinct-cell bound or one-traversal-per-curve property is claimed.

## 9. Verification evidence (`docs/request_schedule_evidence/`)

`docs/parity_input_evidence` was added to the verifier's protected archives, and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/request_schedule_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](request_schedule_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the forty modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](request_schedule_evidence/theorem_statements.txt), 1042 named declarations, 86 added by this milestone), the kernel dependency audit over 2142 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](request_schedule_evidence/kernel_axiom_audit.txt)), no placeholder token in the 42 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](request_schedule_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The thirteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the three new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier (its header, the protected list gaining `docs/parity_input_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](request_schedule_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](request_schedule_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, nine earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty-one refusals with status 2, no build invoked, the replica's checksum unchanged.

## 10. Remaining gaps

* The supplied bits' correctness is a premise (`VecCorrect`); no source of answers exists, and nothing claims the bits are necessary on R, that the population is minimal, or that geometry and visitedness determine their values.
* Deferred: the axis/reflection anchor D, mirror-pair caching, geometry-answer caching, the twin theorem, automatic context production, automatic budget selection and the complete M6/M7 transducer; no parity elimination, state closure, scaling law or asymptotic conclusion; no trajectory dilation and no Addendum 4.
* The factorisation is mathematical: no implementation, no cheaper execution, no free preliminary geometry pass; the schedule is a function of the record (its stored parity fields included), the geometry and visitedness answers, the supplied contexts and the budgets.
* Positional injectivity of the schedule is a theorem at an actual return with a correct rotor oracle and an explicit premise elsewhere; outside those premises coordinates may repeat a request and `decode` reads the first position.
* Caches, derivations and the schedule live at one fixed return; the bounds of the earlier milestones (events, recorded states, list entries) are unchanged.
