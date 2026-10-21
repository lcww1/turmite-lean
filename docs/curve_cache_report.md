# The finite curve-label cache, cache-aware contextual tracing, and sound reuse across supplied decision contexts — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 19:10 BST). A finite inspectable cache of curve labels keyed by entry-half-edge representatives of local arcs, with soundness stated against actual crossing history at one fixed return; a cache-aware contextual tracer with a record of the directed states actually observed, inserting a label only for that observed prefix and only when a value was obtained; the cache-free tracer recovered on the empty cache; every operational guarantee (completeness with the period as budget, stability, lawful access, no question for lookups or insertions, finite-footprint determinism, event and key bounds); sound reuse — every returned value is the actual crossing parity of the starting other arc, every inserted entry is sound and observed, the decision bit is `NodeKind.bitOf` the value, labels reused across node kinds carry the complement, and a sound entry on the new starting curve forces a value under the period budget; and a finite fold over supplied contexts preserving soundness with every returned bit correct. No empirical execution occurred and no external parity bit enters. Every proof is kernel-checked (§8).

Branch `lean/curve-cache-2026-10-21` from the reviewed baseline `f9d6afa`. The instruction is recorded verbatim in [curve_cache_instruction_verbatim.md](curve_cache_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the four new imports in `All.lean`).

## 1. Sources and the qualification of the manuscript's cache

M7_PARITY_REDUCTION.md v4 §4 ("Caches": "a curve cache: every traced 𝒯_i curve is stored as (its arc set, its τ_i …), keyed by each of its arcs …, so a decision cell whose other arc lies on an already traced curve is decided without a new trace"; "The anchor search": "the arc entered is already in the curve cache → return its stored value (so no arc is traversed by two traces: a later trace stops at the first cached arc it enters)"; "Every traced curve is stored in the curve cache with its τ_i"), and the completed Lean reports through [decision_anchor_report.md](decision_anchor_report.md).

**Qualification (recorded here; the manuscript is preserved).** The manuscript's cache stores a traced curve as its whole arc set. This implementation stores the label only for the directed states ACTUALLY OBSERVED by the trace that obtained the value — the recorded path, which is a prefix of the curve's directed orbit ending at the state where the value was found. A trace that stops early at an anchor or a cache hit has observed only that prefix, and only those keys are labelled; the untraced remainder is never populated through semantic membership, a hidden complete curve or an unrecorded traversal. Consequently "no arc is traversed by two traces" is not claimed: an unresolved or exhausted prefix may be visited again by a later trace, and the normalisation may repeat a rotor question.

## 2. The cache (`TurmiteLean/Parity/CurveCache.lean`)

```
structure CurveCache where entries : List (LatticeHalfEdge × Parity)
def CurveCache.empty : CurveCache := ⟨[]⟩
def CurveCache.lookupList : List (LatticeHalfEdge × Parity) → LatticeHalfEdge → Option Parity   -- the first entry with the key
def CurveCache.lookup (c) (e) : Option Parity := lookupList c.entries e
def CurveCache.insert (c) (keys : List LatticeHalfEdge) (v : Parity) : CurveCache := ⟨keys.map (fun k => (k, v)) ++ c.entries⟩
def CurveCache.Sound (σ₀) (hb : BlockAligned σ₀) (i) (c) : Prop := ∀ p ∈ c.entries, historyParity σ₀ hb i p.1 = p.2
def CurveCache.KeysEntry (c) : Prop := ∀ p ∈ c.entries, isEntry p.1 = true
```

The type holds no σ₀, tiling, history, component identifier or membership function; the lookup is an ordinary search on the stored finite keys (decidable half-edge equality). **Key–arc correspondence**: `keyArc T e := ⟨e.cell, (T e.cell).corner e.side⟩` is the local (cell, corner) arc of a half-edge; `keyArc_mate` (both half-edges of an arc give the same arc) and `entry_eq_of_keyArc_eq` (two entry half-edges with the same local arc are equal: an arc has exactly one entry representative). The cached value is a curve label τ_i; `NodeKind.bitOf` converts it (p′ = τ at node (7′), π′ = 1 + τ at node (11′); `bitOf_complement`). **Soundness at a fixed return** is a separate predicate: `empty_sound`; `lookup_sound` (a hit is the key's actual parity); `insert_sound` (insertion of keys whose actual parity is the inserted label); `insert_keysEntry`; `sound_consistent` (two entries for one key agree — derived from soundness, not assumed); `lookup_insert_sound` (existing keys keep their value: a shadowed entry carried the same parity). Soundness is indexed by i; nothing transports a cache across a lap.

## 3. The cache-aware tracer (`TurmiteLean/Parity/TracingC.lean`)

```
inductive TraceOutcomeC | cacheHit (e : LatticeHalfEdge) (v : Parity) | foundCoreAnchor (w) (k) (v) | foundDecisionAnchor (e) (v) | closedWithoutAnchor | exhausted (e) (steps)
def TraceOutcomeC.value : TraceOutcomeC → Option Parity          -- some for the three provenances, none otherwise
def TraceOutcomeE.toC : TraceOutcomeE → TraceOutcomeC            -- the lift of a cache-free outcome
structure TraceResult where outcome : TraceOutcomeC; path : List LatticeHalfEdge; cache : CurveCache
noncomputable def traceFromC (R) (o) (ov) (ctx) (e₀) (c : CurveCache) : Nat → LatticeHalfEdge → Nat → List LatticeHalfEdge → TraceResult
  -- at the state e with the recorded path: match c.lookup e with
  --   | some v => ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩
  --   | none => if e.cell = ctx.cell ∧ e ≠ e₀ then ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩
  --     else match probe R ov e.cell e.side with
  --       | some v => ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩
  --       | none => (fuel 0) ⟨.exhausted e steps, e :: path, c⟩ ; (fuel + 1) if traceStep R o e = e₀ then ⟨.closedWithoutAnchor, e :: path, c⟩ else traceFromC … fuel (traceStep R o e) (steps + 1) (e :: path)
noncomputable def traceC (R) (o) (ov) (ctx) (c) (fuel) : TraceResult := traceFromC R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []
```

**Order.** Normalisation of the start (possibly one rotor question at the starting cell — asked before any lookup, so also before an immediate hit); then at each directed state e, after recording e at the head of the path: (1) the cache lookup — a hit returns the cached label; (2) the E test; (3) the core probe; (4) no fuel → `exhausted`; (5) advance; the advanced state equal to the initial state → `closedWithoutAnchor`, else continue. On any value the label is inserted for every recorded state of this trace (the observed prefix, terminal state included); closure and exhaustion insert nothing and return the initial cache with the unlabelled path (its meaning: the directed states visited, no label). The existing `TraceOutcomeE`, `traceE`, `traceEQ` are untouched.

Proved (operational, any record, oracles and cache): the case lemmas; `path_mem` (every recorded key is an incoming key or a directed state within the fuel); `cache_of_value` (after a value, the cache is the insertion over the observed path) and `cache_of_none` (otherwise unchanged); `hit_state`, `foundE_stateC`, `foundCore_stateC`, `closed_periodC` (a closed trace saw a cache miss, no E and a negative probe at every state of a period); `traceFromC_stable`/`traceC_stable` (a completed result — outcome, path and cache — is unchanged by more fuel); `traceFromC_empty`/`traceC_empty` (**correspondence**: on the empty cache the outcome is the lifted `traceE` outcome; the path and cache are the added outputs).

## 4. Sound reuse (proved; odd block-aligned return, realising record, correct oracles, sound initial cache, valid context)

* `traceC_complete (… L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (hf : L.length ≤ fuel) : (∃ v, value = some v) ∨ closed`; `exists_sufficient_fuelC`.
* `traceC_path_on_curve`: every recorded key lies on the starting curve and is an entry half-edge.
* `traceC_value_sound : (traceC R o ov ctx c fuel).outcome.value = some v → historyParity σ₀ hb i ctx.start = v` — a cache hit by `lookup_sound` on the hit state (on the curve by `hit_state`), a core anchor by `anchorValue_sound`, E by `E_recognised` and `ValidContext.E_history`.
* `traceC_cache_sound`: the resulting cache is sound and has entry keys; `traceC_inserted_observed`: every entry of the resulting cache is an initial entry or an observed key carrying the returned value (every successful update adds only observed keys, with the value of the proof chain above).
* `traceC_decision : value = some v → decisionParity σ₀ i ctx = ctx.kind.bitOf v`.
* `cross_kind_reuse`: a value returned for one context decides every valid context whose start lies on the same T_i curve through its own kind's bit; with `bitOf_complement`, labels reused between node kinds carry the complement.
* `traceC_reuse (hk : (k, v) ∈ c.entries) (hke : isEntry k = true) (hkc : CurveConnected ctx.start k) (L) (hf : L.length ≤ fuel) : ∃ v', value = some v'` — **same-component reuse**: a sound entry on the new starting curve is reached within one period (coverage `entry_iff`), so the trace cannot close; the runtime only looks keys up and tests no component equality.

## 5. Query transcript (`TurmiteLean/Parity/TracingCQueries.lean`) and the fold (`ContextFold.lean`)

`traceFromCQ`/`traceCQ` return the result and the transcript. Proved: `traceFromCQ_hit` and `traceFromCQ_E` record the empty transcript (cache lookup, insertion and E ask nothing); `traceCQ_fst : (traceCQ …).1 = traceC …`; `traceCQ_lawful` (every rotor question outside M, every visitedness question outside dom(N)); `traceCQ_det`/`traceC_det` (finite-footprint determinism with the same initial cache, start and fuel, from agreement on the recorded questions only); `transcriptC_length_le : (traceCQ …).2.length ≤ 2 * (fuel + 1) + 1` — two query EVENTS per directed state (the final probed state and the closure step included) plus one for the normalisation; `traceC_path_length : (traceC …).path.length ≤ fuel + 1` — one visited arc key per directed state; `traceCQ_empty_snd` (the empty-cache transcript is the cache-free one). Distinct queried cells are not bounded and no arc is claimed to be traversed only once across traces.

`processContexts (R) (o) (ov) : List (DecisionContext × Nat) → CurveCache → List (DecisionContext × TraceOutcomeC) × CurveCache` traces each supplied context with the current cache and threads the resulting cache; `processContexts_length` (one explicit outcome per context — values, closures and exhaustions all reported); `processContexts_sound`: with valid contexts and a sound initial cache with entry keys, the final cache is sound with entry keys and every returned value gives `decisionParity σ₀ i ctx = ctx.kind.bitOf v`. This is the processing of supplied contexts and budgets; nothing computes the contexts, their validity premises or the M6 schedule.

## 6. Information dependencies and provenance

The lookup reads the stored finite keys; the E test reads the current state, the context's cell and e₀; the probe reads the erased record at the current cell and the visitedness oracle off dom(N); the step reads the lookup at the current cell (K1 on M, the rotor oracle off M); normalisation reads the lookup at the starting cell. Every inserted label has one of three provenances, each a proved value: a sound cache hit, a core anchor (B1–B3, C), or E. The principal construction starts from `CurveCache.empty` (sound by `empty_sound`); an arbitrary initially sound cache is admitted in the general lemmas only under the soundness hypothesis, never as an unexplained source of parity.

## 7. Classical decisions; model versus implementation

The lookup is a decidable list search; the E test is decidable; the probe's branch tests and the lookups' domain tests are the record's propositions decided classically; `tileFrom` chooses a registered corner classically. The tracer and the fold are total noncomputable functions — the proved operational model — not extracted executable code; no running time beyond the event and key bounds is claimed.

## 8. Verification evidence (`docs/curve_cache_evidence/`)

`EVIDENCE=docs/curve_cache_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](curve_cache_evidence/verify_parity_output.txt)): PASS — the root build, the Parity root (thirty-one modules), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](curve_cache_evidence/theorem_statements.txt), 786 named declarations), the kernel dependency audit over 1485 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](curve_cache_evidence/kernel_axiom_audit.txt)), no placeholder token in the 33 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](curve_cache_evidence/existing_verify_sh_output.txt)), the regenerated root statement files byte-identical to the repository's. The ten earlier evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the four new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier.

The verifier now also protects `docs/decision_anchor_evidence`; the refusals were retested on a scratch replica with a build shim ([refusal_rehearsal_log.txt](curve_cache_evidence/refusal_rehearsal_log.txt)): the new archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, six earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — eighteen refusals with status 2, no build invoked, the replica unchanged.

## 9. Remaining gaps

* Deferred: the axis anchor (D), mirror-pair caching, the external residual-bit input, the twin theorem, a geometry-answer cache and the complete M6/M7 transducer. A closed trace is unresolved with respect to D and any later residual analysis; nothing is inferred about parity elimination, closure or necessity on R.
* The cache labels only the observed prefix (§1); no bound on distinct queried cells; the sufficient fuel is given by the period of the actual component, external to the tracer; the context validity premises are hypotheses.
* The cache's lifetime is one fixed return; transport across a lap would need a separate theorem.
