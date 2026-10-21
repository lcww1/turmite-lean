# Explicit parity input for unresolved closed curves, with conditional completion of the finite supplied-context fold — correspondence report

Status: **COMPLETE within its bounded scope; the completion is CONDITIONAL** (written 2026-10-21 22:16 BST). A finite inspectable parity request constructed from a closed trace's public data (the normalised entry representative and the recorded closed path), with eligibility and coverage derived from the execution and the exact-path results; an explicitly supplied answer function modelling a curve parity τ per request, with answer correctness stated as a separate semantic premise; a completion layer wrapping the instrumented trace — raw outcome, path and transcript retained, a bit requested only after operational closure, the supplied label inserted only at the keys of the recorded closed path, the input recorded as a separate event and field, never as an anchor result — and the completed fold threading the augmented cache; reuse (insertion after a closure labels every entry representative of the component, cached-key presence persists, a later context on a labelled component emits no request), the request bound by the number of supplied contexts and distinct request positions on distinct components; a combined event transcript with the oracle-domain restrictions intact and whole-fold determinism for arbitrary oracle AND answer functions; provenance with an explicit external-input root; and, under the separately stated answer-correctness premise, cache soundness, decision-bit correctness, completion under adequate budgets, and determinism combined with soundness across two actual returns. No external service or empirical source is implemented or invoked; no empirical execution occurred. Every proof is kernel-checked (§9).

Branch `lean/parity-input-2026-10-21` from the reviewed baseline `46d81fb25c76559281033654c1d668c54ac3e1bb`. The instruction is recorded verbatim in [parity_input_instruction_verbatim.md](parity_input_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`); `traceC`, `traceCQ`, `processContexts` and `processContextsQ` are unchanged.

## 1. Sources and the boundary completed

M7_PARITY_REDUCTION.md v4 §4 (the curve cache and the anchor search, whose unresolved case is a trace that returns to its start without meeting an anchor) and the completed reports through [fold_provenance_report.md](fold_provenance_report.md). The baseline fold resolves core anchors, E and cache hits; a trace that closes without an anchor stays unresolved and carries no label. This milestone adds a SEPARATE completion layer whose additional information is explicitly supplied and recorded: the only new input is an answer function on requests, and every conclusion about a supplied label is conditional on the premise that the answer is correct (§6).

**Scope of the population.** The requests are emitted for curves unresolved by the implemented core/E/cache search. The axis/reflection anchor D and the mirror reduction remain deferred, so this population is NOT identified with the final minimal M7 residual; nothing here says how many of these curves D or the mirror pairing would resolve.

## 2. The input interface (`TurmiteLean/Parity/ParityInput.lean`)

```
structure ParityRequest where entry : LatticeHalfEdge; path : List LatticeHalfEdge
noncomputable def requestOf (r : TraceResult) : Option ParityRequest :=
  if r.outcome = .closedWithoutAnchor then (match r.path.getLast? with | some e => some ⟨e, r.path⟩ | none => none) else none
theorem requestOf_some (r) (req) (h : requestOf r = some req) : r.outcome = .closedWithoutAnchor ∧ r.path.getLast? = some req.entry ∧ req.path = r.path
theorem traceC_path_getLastOpt (fuel) : (traceC R o ov ctx c fuel).path.getLast? = some (normalise R o ctx.start)
theorem traceC_request (fuel) (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    requestOf (traceC R o ov ctx c fuel) = some ⟨normalise R o ctx.start, (traceC R o ov ctx c fuel).path⟩
theorem traceC_request_none (fuel) (h : outcome ≠ .closedWithoutAnchor) : requestOf (traceC R o ov ctx c fuel) = none
theorem traceC_request_iff (fuel) : (∃ req, requestOf (traceC R o ov ctx c fuel) = some req) ↔ (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
theorem request_covers (hR : RealisesArcs R σ₀ i) (hb) (o) (ho : RotorOracleCorrect σ₀ hb i R o) (ov) (ctx) (c) (fuel) (req)
    (h : requestOf (traceC R o ov ctx c fuel) = some req) (q) (hq : isEntry q = true) (hconn : CurveConnected ctx.start q) : q ∈ req.path
theorem request_path_on_curve … (hk : k ∈ req.path) : CurveConnected ctx.start k ∧ isEntry k = true
theorem request_entry_on_curve … : CurveConnected ctx.start req.entry ∧ isEntry req.entry = true
```

**The request** is a function of the trace result alone: when the outcome is `closedWithoutAnchor` its entry is the last recorded state — which the exact-path result identifies as the normalised start (`traceC_path_getLastOpt`, from `traceC_path_exact`: the path is the reverse of the visited prefix, so its last element is the start) — and its path is the recorded closed path; no other outcome emits one. Eligibility is thus derived from the execution (`traceC_request_iff`), and coverage from `traceC_closed_path_covers`: at an actual return with a correct rotor oracle the request's path contains every entry representative of the starting component, and every key of it lies on that curve. The request holds no actual history, future state, hidden component identifier or semantic membership oracle.

**The answer.** An answer function `a : ParityRequest → Parity` models an explicitly supplied curve parity per request. This is a mathematical input interface only: no definition of this milestone constructs an answer, and nothing implements or invokes an external service or an empirical source. Correctness is a separate premise:

```
def AnswerCorrect (σ₀) (hb) (i) (req : ParityRequest) (v : Parity) : Prop := historyParity σ₀ hb i req.entry = v
def AnswersCorrectOn (σ₀ hb i) (a) (reqs : List ParityRequest) : Prop := ∀ req ∈ reqs, AnswerCorrect σ₀ hb i req (a req)
def AnswersCorrect (σ₀ hb i) (a) : Prop := ∀ req, AnswerCorrect σ₀ hb i req (a req)          -- answersCorrect_on: implies every AnswersCorrectOn
```

— the answer is the actual crossing parity of the requested curve, identified by its entry representative, at the fixed return. Nothing assumes that geometry, visitedness or closure determines that bit; the theorems of §6 take `AnswersCorrectOn` for the requests a fold actually recorded.

**Events.** `Event` has two constructors, `query (q : Query)` and `input (req : ParityRequest) (v : Parity)`; `Event.Lawful R` is the existing oracle-domain restriction on a question and trivially true on an input (a separate, explicit event type); `Event.AgreesWith R o' ov' a'` is the existing agreement on a question and `a' req = v` on an input.

**The completed trace.**

```
structure Completed where raw : TraceResult; transcript : List Query; input : Option (ParityRequest × Parity); cache : CurveCache
def Completed.value (r) : Option Parity := match r.input with | some (_, v) => some v | none => r.raw.outcome.value
def Completed.events (r) : List Event := r.transcript.map Event.query ++ inputEvents r.input       -- questions first, then the input
def Completed.requests (r) : List ParityRequest := requestsOfInput r.input
noncomputable def traceCX (R) (o) (ov) (a : ParityRequest → Parity) (ctx) (c) (fuel) : Completed :=
  let r := traceCQ R o ov ctx c fuel
  match requestOf r.1 with
  | some req => ⟨r.1, r.2, some (req, a req), r.1.cache.insert req.path (a req)⟩
  | none => ⟨r.1, r.2, none, r.1.cache⟩
```

Proved: `traceCX_raw` and `traceCX_transcript` (the raw outcome, path and transcript are retained: the raw result IS `traceC`, the transcript IS `traceCQ`'s); `traceCX_input_closed` / `traceCX_input_none` / `traceCX_input_some` (a bit is requested exactly after operational closure, for the request of the raw result, and the recorded answer is `a` of that request); `traceCX_exhausted` (exhaustion is explicit: no input, no value, the cache unchanged); `traceCX_value_closed` / `traceCX_value_open` / `traceCX_value_some` (the value is the supplied answer after a closure and the raw value otherwise — the two sources are distinguished by the input field, an input is never an anchor result); `traceCX_cache_closed` (after a closure the augmented cache is the initial cache with the supplied τ label at the keys of the recorded closed path and nothing else — a closed raw trace leaves the cache unchanged) and `traceCX_cache_open`; `traceCX_inserted` (every added entry is an observed key of the raw path carrying the returned value); `traceCX_events`, `traceCX_events_lawful`, `traceCX_events_length` (≤ 2(fuel + 1) + 2 events), `traceCX_requests_length` (≤ 1).

## 3. Reuse and the request bound

* `lookup_insert_mem`: an inserted key is found with the inserted label; `lookup_insert_present`: a present key stays present.
* `traceCX_closed_labels` (actual return, correct rotor oracle): after a closure, every entry half-edge on the starting curve is found in the augmented cache with the supplied answer — insertion after a closed trace labels every entry representative of the component (`traceC_closed_path_covers`).
* `traceC_preserves_key`, `traceCX_preserves_key`, `foldX_key_persists`, `foldX_key_persists_after`: cached-key presence is preserved through every later step of the fold (a key present in the cache a receipt leaves is present in the cache every later receipt receives).
* `traceCX_no_request`: a context whose starting curve carries a cached entry (an entry representative with any stored value) emits no request, whatever the budget — a closing trace would have missed the cache at that key within one period (`closed_periodC` + `CurvePeriod.entry_iff`); `traceCX_reuse_value`: with the period as budget it also receives a value. So a later context on a labelled component needs no further external parity answer. The possible normalisation rotor question before an immediate hit is accounted for: `traceCQ_hit_first` (when the normalised start is cached, the raw outcome is the hit at that state and the transcript is the normalisation's alone, at most one rotor question at the starting cell) and `traceCX_hit_first_events`.
* `foldX_requests_distinct` (actual return, correct rotor oracle): two requests emitted by receipts at positions j < j′ have entries on DISTINCT T_i components — the earlier request's answer labelled every entry representative of its component, the label persisted to the later step's cache, and a trace that closes misses the cache at its own start; `foldX_requests_distinct_entries`: their entries differ. `foldX_requests_length`: the number of requests is at most the number of supplied contexts (`requests_length_le`, one request per receipt at most).
* Component membership appears only in the theorems and their proofs; the runtime looks up stored keys. Not claimed: one traversal per curve, one question per cell, one bit per mirror pair.

## 4. The completed fold (`TurmiteLean/Parity/CompletionFold.lean`)

```
structure ReceiptX where ctx : DecisionContext; fuel : Nat; cacheBefore : CurveCache; result : Completed
def ReceiptX.combined : List ReceiptX → List Event      -- ordered concatenation of the receipts' events
def ReceiptX.requests : List ReceiptX → List ParityRequest
def ThreadedX : CurveCache → List ReceiptX → CurveCache → Prop
noncomputable def foldX (R) (o) (ov) (a) : List (DecisionContext × Nat) → CurveCache → List ReceiptX × CurveCache × List Event
  | [], c => ([], c, [])
  | (ctx, fuel) :: rest, c => let r := traceCX R o ov a ctx c fuel; let acc := foldX R o ov a rest r.cache
                             (⟨ctx, fuel, c, r⟩ :: acc.1, acc.2.1, r.events ++ acc.2.2)
noncomputable def foldXFromEmpty (R o ov a) (items) := foldX R o ov a items CurveCache.empty
```

Proved: `receiptsX_align` (duplicates included), `receiptsX_length`; `receiptX_exec` (every receipt's result is `traceCX` at its own context, cache and budget — receipts are the execution itself); **`receiptX_raw`: each raw trace receipt equals `traceCQ` at the cache actually supplied to that step** (its raw result is `(traceCQ R o ov rc.ctx rc.cacheBefore rc.fuel).1` and its transcript `(traceCQ …).2`); `receiptsX_threaded` (the augmented cache is threaded); `transcriptX_combined` (the combined transcript is the ordered concatenation of the receipts' events — questions and parity inputs in their actual order); `foldX_lawful` / `foldX_queries_lawful` (every question keeps the oracle-domain restrictions; every parity input is a separate explicit event); bounds `foldX_events_length` (≤ `eventBudgetX items` = Σ (2(f + 1) + 2) events), `foldX_path_lengths` (raw path ≤ budget + 1), `traceCX_cache_length` and `foldX_cache_growth` (≤ initial entries + `keyBudget items`, list entries with duplicates); `foldX_exhaustion_explicit` (an exhausted receipt has no input, no value and an unchanged cache, with no budget premise).

**Whole-fold determinism** (`foldX_det`, arbitrary oracle AND answer functions): with the same record, list and initial cache, if `o′`, `ov′`, `a′` return the recorded answers on every event of the first execution's combined transcript — questions and parity inputs — then `foldX R o′ ov′ a′ items c = foldX R o ov a items c`: the same receipts (raw results, paths, transcripts, requests, inputs, augmented caches), the same final cache and the same combined transcript; hence the same decisions (`Completed.value` is a function of the receipt). The induction splits the agreement over the head's events and the rest's, applies `traceCX_det` (itself from `traceCQ_det` plus the recorded input event) and rewrites the cache passed to the rest with the resulting equality of the head's completed result before the induction hypothesis; no independent agreement of evolving caches is assumed.

**Completion** (`foldX_complete`, actual return, correct rotor oracle): if every supplied budget is at least the length of some `CurvePeriod` of its normalised start (established externally, never by the runtime), every receipt receives a value — a raw value, or the supplied answer after a closure. Without that premise, exhaustion stays explicit.

## 5. Provenance (`TurmiteLean/Parity/CompletionProvenance.lean`)

```
def ReceiptX.rootValue (rc) (v) : Prop := (∃ w k', rc.result.raw.outcome = .foundCoreAnchor w k' v) ∨ (∃ e, rc.result.raw.outcome = .foundDecisionAnchor e v)
inductive ProvX (c₀ : CurveCache) (rs : List ReceiptX) : Nat → LatticeHalfEdge → Parity → Prop
  | initial : (k, v) ∈ c₀.entries → ProvX c₀ rs b k v
  | root    : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.rootValue v → ProvX c₀ rs b k v
  | input   : j < b → rs[j]? = some rc → rc.result.input = some (req, v) → k ∈ req.path → ProvX c₀ rs b k v
  | hit     : j < b → rs[j]? = some rc → k ∈ rc.result.raw.path → rc.result.raw.outcome = .cacheHit e' v → ProvX c₀ rs j e' v → ProvX c₀ rs b k v
inductive ProvXE (rs) : Nat → LatticeHalfEdge → Parity → Prop     -- root, input and hit only
theorem foldX_prov : ∀ items c, (∀ p ∈ finalCache.entries, ProvX c receipts receipts.length p.1 p.2) ∧
    (∀ j rc, receipts[j]? = some rc → ∀ e' v, rc.result.raw.outcome = .cacheHit e' v → ProvX c receipts j e' v)
theorem foldXFromEmpty_prov (items) : the same with ProvXE for foldXFromEmpty R o ov a items
theorem foldX_entries_observed : ∀ p ∈ finalCache.entries, p ∈ c.entries ∨ ∃ rc ∈ receipts, p.1 ∈ rc.result.raw.path ∧ rc.result.value = some p.2
```

The `input` constructor is the explicit external-input root: it carries the receipt's recorded request and supplied answer, and the key must lie on the request's recorded path. A supplied bit is never disguised as a proved anchor value — `rootValue` admits only core-anchor and E outcomes, and an input is recorded in a separate field. `receiptX_explains` is the one-step case (an entry of the augmented cache is an initial entry, the step's recorded input, a root, or a hit on a received entry), `ProvX.shift` threads it through the fold, and from the empty cache the `initial` constructor is impossible (`provX_of_empty`): every cached label derives from a core anchor, E or a recorded additional input, through strictly earlier cache dependencies. The general nonempty case terminates at an explicitly identified initial entry, justified only under the initial cache's soundness.

## 6. Conditional actual-history correctness and completion

```
theorem traceCX_sound (hR) (hb) (hi : i % 2 = 1) (o) (ho) (ov) (hov) (a) (ctx) (hv : ValidContext σ₀ i ctx) (c) (hc : Sound c) (hk : c.KeysEntry) (fuel)
    (ha : ∀ req v, (traceCX R o ov a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb i req v) :
    Sound (traceCX …).cache ∧ (traceCX …).cache.KeysEntry ∧ ∀ v, (traceCX …).value = some v → historyParity σ₀ hb i ctx.start = v ∧ decisionParity σ₀ i ctx = ctx.kind.bitOf v
theorem receiptsX_sound … : ∀ items c, (∀ x ∈ items, ValidContext σ₀ i x.1) → AnswersCorrectOn σ₀ hb i a (ReceiptX.requests receipts) → Sound c → c.KeysEntry →
    (∀ rc ∈ receipts, Sound rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ i rc.ctx ∧ Sound rc.result.cache ∧
      ∀ v, rc.result.value = some v → historyParity σ₀ hb i rc.ctx.start = v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v) ∧ Sound finalCache ∧ finalCache.KeysEntry
theorem provX_history … (h : ProvX c receipts b k v) : historyParity σ₀ hb i k = v
theorem foldX_decisions_correct … : ∀ rc ∈ receipts, ∀ v, rc.result.value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem foldXFromEmpty_decisions_correct … : the same for foldXFromEmpty, with no initial-cache soundness assumed
theorem foldX_complete_correct … (hbudget) : ∀ rc ∈ receipts, ∃ v, rc.result.value = some v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem foldX_decisions_ext (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') … (a a') (ha : AnswersCorrectOn σ₀ hb i a (requests of foldX R o ov a items c))
    (ha' : AnswersCorrectOn σ₀' hb' i' a' (requests of foldX R o' ov' a' items c)) (hc) (hc') (hk)
    (hagree : ∀ ev ∈ (foldX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') :
    foldX R o' ov' a' items c = foldX R o ov a items c ∧
    ∀ rc ∈ receipts, ∀ v, rc.result.value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v
```

**What is conditional, precisely.** Every statement about a SUPPLIED label rests on the answer-correctness premise for the requests the fold actually recorded (`AnswersCorrectOn … (ReceiptX.requests receipts)`); the closed case of `traceCX_sound` transports the premise from the request's entry (the normalised start, `normalise_label`) to the starting other arc and along the component to every key of the recorded path (`traceC_path_on_curve`, `historyParity_connected`). The raw cases are the baseline's unconditional proofs. Labels remain τ; each returned label is converted through the receiving context's `NodeKind.bitOf` (`decisionParity_eq`). Completion needs, in addition, budgets at least the component periods, established externally. `foldX_decisions_ext` requires agreement on the first execution's COMPLETE recorded footprint, parity answers included, and each answer function's correctness for its own return on the requests its own execution recorded; then the two executions are identical and every resolved decision is the same correct bit in both. All caches and derivations live at one fixed return T_i. Closed-and-unanswered states do not exist in the completed fold (every closure is answered by the supplied function); exhausted outcomes carry no label and nothing is inferred about their parity values.

## 7. Information dependencies

The runtime inputs of `foldX` are the refined record, the rotor oracle off M, the visitedness oracle off dom(N), the answer function on requests, the supplied (context, budget) list and the initial finite cache. The answer function is an INPUT: nothing computes it, and nothing computes a request from anything but the trace's public result. The stored fields read by the core anchors, π included, remain permitted inputs; nothing claims they are eliminated. The fold is a processor for supplied contexts and budgets: it computes neither the M6 decision domains, nor the context validity premises (hypotheses throughout §6), nor sufficient budgets (which come from component periods outside the runtime), nor the transport schedule.

## 8. Classical decisions; model versus extraction

`requestOf` tests the outcome against `closedWithoutAnchor` through a classical decision (no decidable-equality instance for `TraceOutcomeC` is derived; the test is a structural comparison that an extraction would implement by pattern matching); the `getLast?` read of the path is structural; the cache lookup is a decidable list search. `traceCX`, `foldX` and `foldXFromEmpty` are total noncomputable functions — the proved operational model, not extracted executable code; `ProvX` and `ProvXE` are Prop-valued families whose theorems establish the existence of derivations, computing no certificate. No running time, asymptotic growth, distinct-cell bound or one-traversal-per-curve property is claimed.

## 9. Verification evidence (`docs/parity_input_evidence/`)

`docs/fold_provenance_evidence` was added to the verifier's protected archives, and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/parity_input_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](parity_input_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the thirty-seven modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](parity_input_evidence/theorem_statements.txt), 956 named declarations, 120 added by this milestone), the kernel dependency audit over 1897 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](parity_input_evidence/kernel_axiom_audit.txt)), no placeholder token in the 39 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](parity_input_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The twelve existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the three new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier (its header, the protected list gaining `docs/fold_provenance_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](parity_input_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](parity_input_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, seven earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty refusals with status 2, no build invoked, the replica's checksum unchanged.

## 10. Remaining gaps and what stays conditional

* **Conditional:** every supplied label's correctness, hence every decision resolved through a request, rests on `AnswersCorrectOn` — a premise about the answer function, not a theorem. No source of answers exists in the formalisation: this milestone authorises a mathematical input interface only, and no external service or empirical source was implemented or invoked. Which curves actually need an answer is not characterised: the request population is the set of curves unresolved by the implemented core/E/cache search, not the final minimal M7 residual.
* Deferred: the axis/reflection anchor D, mirror-pair caching, geometry-answer caching, the twin theorem and the complete M6/M7 transducer. Nothing is inferred about parity elimination, necessity, state closure, a scaling law or any asymptotic conclusion on R; no trajectory dilation and no Addendum 4.
* The fold processes supplied contexts and budgets (§7); sufficient budgets come from component periods established outside the runtime; context validity premises are hypotheses.
* The bounds count query events, recorded states and list entries (duplicates allowed) — not distinct cells, running time, asymptotic growth or one traversal per curve; one question per cell and one bit per mirror pair are not claimed; the normalisation may repeat a rotor question before a hit.
* Cache soundness and every provenance derivation live at one fixed return; no transport across laps. A nonempty-start derivation may end at an initial entry justified only by the initial cache's soundness.
