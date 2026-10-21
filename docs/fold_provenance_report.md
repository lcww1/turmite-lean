# The complete query transcript and empty-cache provenance of the finite fold over supplied decision contexts — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 19:58 BST). An exact description of the cache-aware tracer's recorded path as the reverse of the directed prefix actually visited, with the terminal index tied to the outcome and the budget and, for a closed trace at an actual return, coverage of every entry representative of the component; an instrumented finite fold built from the transcript-carrying tracer, returning per-context receipts constructed from the execution itself, the final cache and the ordered combined transcript, projecting exactly to the unchanged `processContexts`; whole-fold lawful access and finite-footprint determinism for arbitrary oracle functions; finite provenance derivations for every final cache entry and every cache-hit value, with no initial root from the empty cache; actual-history and decision-bit correctness derived from those operational results and the completed soundness proofs; event, path-length and cache-growth bounds, no exhaustion under adequate externally established budgets, and determinism combined with soundness across two actual returns. No empirical execution occurred and no external parity bit enters. Every proof is kernel-checked (§8).

Branch `lean/fold-provenance-2026-10-21` from the reviewed baseline `b51b8b5`. The instruction is recorded verbatim in [fold_provenance_instruction_verbatim.md](fold_provenance_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`); `processContexts` is unchanged and recovered exactly (§3).

## 1. Sources and the boundary lifted

M7_PARITY_REDUCTION.md v4 §4 (the curve cache and the anchor search) and the completed reports through [curve_cache_report.md](curve_cache_report.md). The boundary at the baseline: `traceCQ` had a transcript and finite-footprint determinism per trace, while `processContexts` had only output-length and soundness theorems — nothing recorded what the fold asked, in which order, with which cache, or where a cached label had come from. This milestone lifts the per-trace guarantees to the whole fold without assuming them: every statement about a receipt is derived from the definition of `processContextsQ` (`receipt_exec`), never from a validity predicate.

The qualification recorded in the curve-cache report stands: labels cover the observed prefix only, and "no arc is traversed by two traces" is not claimed.

## 2. The exact observed path (`TurmiteLean/Parity/PathPrefix.lean`)

Below, `Q^t e` abbreviates `(lookupTiling R o).curveGraph.power t e`.

```
def visitedPrefix (T : Configuration) : LatticeHalfEdge → Nat → List LatticeHalfEdge
  | e, 0 => [e]
  | e, t + 1 => e :: visitedPrefix T (T.curveGraph.Q e) t                 -- [e, Q e, …, Q^t e]
theorem visitedPrefix_length : (visitedPrefix T e t).length = t + 1
theorem visitedPrefix_mem : k ∈ visitedPrefix T e t ↔ ∃ n, n ≤ t ∧ T.curveGraph.power n e = k
theorem visitedPrefix_eq_map : visitedPrefix T e t = (List.range (t + 1)).map (fun n => T.curveGraph.power n e)
def TerminalAt (R) (o) (e₀) (fuel) (e) (steps) : TraceOutcomeC → Nat → Prop
  | .cacheHit e' _, t            => e' = Q^t e
  | .foundDecisionAnchor e' _, t => e' = Q^t e
  | .foundCoreAnchor w k _, t    => ⟨w, k⟩ = Q^t e
  | .exhausted e' s, t           => e' = Q^t e ∧ t = fuel ∧ s = steps + fuel
  | .closedWithoutAnchor, t      => Q^(t+1) e = e₀ ∧ t + 1 ≤ fuel
theorem traceFromC_path_exact : ∀ fuel e steps path, ∃ t, t ≤ fuel ∧
    (traceFromC R o ov ctx e₀ c fuel e steps path).path = (visitedPrefix (lookupTiling R o) e t).reverse ++ path ∧
    TerminalAt R o e₀ fuel e steps (traceFromC R o ov ctx e₀ c fuel e steps path).outcome t
theorem traceC_path_exact (fuel) : ∃ t, t ≤ fuel ∧
    (traceC R o ov ctx c fuel).path = (visitedPrefix (lookupTiling R o) (normalise R o ctx.start) t).reverse ∧
    TerminalAt R o (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 (traceC R o ov ctx c fuel).outcome t
theorem traceC_path_length_exact (fuel) : ∃ t, t ≤ fuel ∧ (traceC R o ov ctx c fuel).path.length = t + 1 ∧ TerminalAt … t
theorem traceC_closed_path_covers (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (o) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov) (ctx) (c) (fuel) (h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q) (hq : isEntry q = true)
    (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : q ∈ (traceC R o ov ctx c fuel).path
```

The recorded path is exactly the reverse of the directed prefix `[e₀, Q e₀, …, Q^t e₀]` from the normalised start, the terminal state at its head, and the terminal index t ≤ fuel is tied to the outcome: a cache hit or an E outcome at the state `Q^t e₀` where it was found; a core anchor at the half-edge `Q^t e₀`; exhaustion with t = fuel — the state at which the fuel ran out IS probed and recorded (the final probe), and the step count is the incoming count plus the budget; closure with `Q^(t+1) e₀ = e₀` and t + 1 ≤ fuel — the closing advance from the last probed state back to the start is not a recorded state. The path has exactly t + 1 states. The baseline's `path_mem` inclusion remains available; the new results identify the prefix and its order. For a closed trace at an actual return with a correct rotor oracle, t + 1 is an operational period of the start and hence at least the minimal one (`CurvePeriod.length_le`), and every entry half-edge of the component is `Q^n e₀` for some n below the minimal period (`entry_iff`), so it lies on the recorded path: the coverage comes from the operational path and the period results, not from semantic membership. Closure still supplies no label.

## 3. The instrumented fold (`TurmiteLean/Parity/FoldQueries.lean`)

```
structure Receipt where
  ctx : DecisionContext; fuel : Nat; cacheBefore : CurveCache; result : TraceResult; transcript : List Query
def Receipt.combined : List Receipt → List Query                -- the ordered concatenation of the transcripts
def Threaded : CurveCache → List Receipt → CurveCache → Prop    -- each receipt traced with the cache the previous left; the last leaves the final cache
noncomputable def processContextsQ (R) (o) (ov) : List (DecisionContext × Nat) → CurveCache → List Receipt × CurveCache × List Query
  | [], c => ([], c, [])
  | (ctx, fuel) :: rest, c =>
    let r := traceCQ R o ov ctx c fuel
    let acc := processContextsQ R o ov rest r.1.cache
    (⟨ctx, fuel, c, r.1, r.2⟩ :: acc.1, acc.2.1, r.2 ++ acc.2.2)
noncomputable def foldFromEmpty (R) (o) (ov) (items) : List Receipt × CurveCache × List Query := processContextsQ R o ov items CurveCache.empty
def eventBudget : List (DecisionContext × Nat) → Nat     -- Σ (2 (f + 1) + 1)
def keyBudget : List (DecisionContext × Nat) → Nat       -- Σ (f + 1)
```

Each step's trace result is bound once (`let r`) and used for the receipt, the threaded cache and the transcript; the recursive result is bound once (`let acc`). `processContextsQ_nil` and `processContextsQ_cons` are definitional. Proved, for any record, oracles, list and initial cache:

* `receipts_align`: the receipts' (context, budget) pairs are the supplied list, in order, duplicates included.
* `receipts_project` (**projection**): the receipts' (context, outcome) pairs are `(processContexts R o ov items c).1` and the final cache is `(processContexts R o ov items c).2` — `processContexts` is recovered exactly.
* `receipt_exec`: every receipt's result is `traceC R o ov rc.ctx rc.cacheBefore rc.fuel` and its transcript is `(traceCQ R o ov rc.ctx rc.cacheBefore rc.fuel).2` — the receipts are the execution itself.
* `receipts_threaded`: `Threaded c receipts finalCache`; `transcript_combined`: the combined transcript is `Receipt.combined receipts`.
* `fold_lawful`: every question of the combined transcript is lawful — rotor questions outside M, visitedness questions outside dom(N); cache lookups and insertions introduce no question (the baseline's `traceFromCQ_hit` and `traceFromCQ_E`).
* Bounds: `fold_transcript_length`: the combined transcript has at most `eventBudget items` events; `fold_path_lengths`: every receipt's recorded path has at most its budget + 1 states; `traceC_cache_length` and `fold_cache_growth`: the final cache has at most the initial entries + `keyBudget items` entries, counting list entries with duplicates allowed.
* `processContextsQ_det` (**whole-fold finite-footprint determinism**, stated for arbitrary oracle functions `o'`, `ov'`): with the same record, list and initial cache, if `o'`, `ov'` return the recorded answers on every question of the first execution's combined transcript, then `processContextsQ R o' ov' items c = processContextsQ R o ov items c` — the same receipts (outcomes, observed paths, caches, local transcripts), the same final cache and the same combined transcript. The induction splits the agreement hypothesis over the head's transcript and the rest's, applies `traceCQ_det` to the head, and rewrites the cache passed to the rest with the resulting equality of the head's result before applying the induction hypothesis; no independent agreement of the evolving caches is assumed.
* `fold_no_exhaustion`: at an actual return with a correct rotor oracle, if every supplied budget is at least the length of some `CurvePeriod` of its normalised start (established externally), every receipt reports a value or a closure. The runtime never selects a budget.

## 4. Provenance (`TurmiteLean/Parity/FoldProvenance.lean`)

```
def Receipt.rootValue (rc : Receipt) (v : Parity) : Prop :=
  (∃ w k', rc.result.outcome = .foundCoreAnchor w k' v) ∨ (∃ e, rc.result.outcome = .foundDecisionAnchor e v)
inductive Prov (c₀ : CurveCache) (rs : List Receipt) : Nat → LatticeHalfEdge → Parity → Prop
  | initial : (k, v) ∈ c₀.entries → Prov c₀ rs b k v
  | root    : j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.rootValue v → Prov c₀ rs b k v
  | hit     : j < b → rs[j]? = some rc → k ∈ rc.result.path → rc.result.outcome = .cacheHit e' v → Prov c₀ rs j e' v → Prov c₀ rs b k v
inductive ProvE (rs : List Receipt) : Nat → LatticeHalfEdge → Parity → Prop      -- root and hit only, no initial
theorem Prov.mono : Prov c₀ rs b k v → ∀ b', b ≤ b' → Prov c₀ rs b' k v
theorem Prov.shift (hc' : ∀ p ∈ c'.entries, Prov c (rc :: rs) 1 p.1 p.2) : Prov c' rs b k v → Prov c (rc :: rs) (b + 1) k v
theorem prov_of_empty : Prov CurveCache.empty rs b k v → ProvE rs b k v
theorem receipt_noValue_cache (h : rc ∈ receipts) (hv : rc.result.outcome.value = none) : rc.result.cache = rc.cacheBefore
theorem receipt_explains (ctx) (fuel) (c) (rs) : ∀ p ∈ (traceC R o ov ctx c fuel).cache.entries,
    Prov c (⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ :: rs) 1 p.1 p.2
theorem fold_prov : ∀ items c,
    (∀ p ∈ (processContextsQ R o ov items c).2.1.entries, Prov c receipts receipts.length p.1 p.2) ∧
    (∀ j rc, receipts[j]? = some rc → ∀ e' v, rc.result.outcome = .cacheHit e' v → Prov c receipts j e' v)
theorem foldFromEmpty_prov (items) : the two statements of fold_prov with ProvE, for foldFromEmpty R o ov items
theorem fold_entries_observed : ∀ p ∈ finalCache.entries, p ∈ c.entries ∨ ∃ rc ∈ receipts, p.1 ∈ rc.result.path ∧ rc.result.outcome.value = some p.2
```

(`receipts` abbreviates `(processContextsQ R o ov items c).1`.) A derivation `Prov c₀ rs b k v` justifies the label v for the key k from the initial cache and the receipts with index below b: an INITIAL entry of c₀; a ROOT — a receipt that returned v through a core anchor (B1–B3, C) or E, with k on its recorded path; or a HIT — a receipt that returned v through a cache hit at e', with k on its recorded path, where the hit's own label is derived at bound j, the index of that receipt, hence from strictly earlier receipts. `receipt_explains` is the one-step case: the cache a trace leaves is explained by the cache it received and that trace alone (a hit's label is an entry of the received cache, by `hit_state` and `lookup_some_mem`; a core-anchor or E value is a root; closure and exhaustion leave the cache unchanged). `fold_prov` threads it through the fold with `Prov.shift`: a derivation over the later receipts from the intermediate cache becomes a derivation over all receipts from the earlier cache, the intermediate entries being explained by the head receipt. Closure and exhaustion add no labelled entry (`receipt_noValue_cache`), and `fold_entries_observed` places every added entry on a recorded observed path carrying the returned value. From the empty cache the `initial` constructor is impossible (`prov_of_empty`), so `foldFromEmpty_prov` derives every final entry and every cache-hit value from recorded core-anchor or E results through strictly earlier cache hits — no unexplained initial-label root remains. The general nonempty case is kept distinct: its derivations may terminate at an explicitly identified initial entry, justified only by the initial cache's soundness (§5).

## 5. Actual-history correspondence (derived; odd block-aligned return, realising record, correct oracles, valid contexts)

```
theorem receipts_sound (hR) (hb) (hi : i % 2 = 1) (o) (ho) (ov) (hov) : ∀ items c,
    (∀ x ∈ items, ValidContext σ₀ i x.1) → CurveCache.Sound σ₀ hb i c → c.KeysEntry →
    (∀ rc ∈ receipts, Sound rc.cacheBefore ∧ rc.cacheBefore.KeysEntry ∧ ValidContext σ₀ i rc.ctx ∧ Sound rc.result.cache ∧
      ∀ v, rc.result.outcome.value = some v → historyParity σ₀ hb i rc.ctx.start = v ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v) ∧
    Sound finalCache ∧ finalCache.KeysEntry
theorem prov_history … (hc : Sound σ₀ hb i c) (hk : c.KeysEntry) (h : Prov c receipts b k v) : historyParity σ₀ hb i k = v
theorem fold_decisions_correct … : ∀ rc ∈ receipts, ∀ v, rc.result.outcome.value = some v → decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v
theorem foldFromEmpty_decisions_correct … : the same for foldFromEmpty R o ov items, with no initial-cache soundness assumed
theorem fold_decisions_ext (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb) (hb') (hi) (hi') (o o') (ho) (ho') (ov ov') (hov) (hov')
    (items) (c) (hvalid) (hvalid') (hc : Sound σ₀ hb i c) (hc' : Sound σ₀' hb' i' c) (hk)
    (hagree : ∀ q ∈ (processContextsQ R o ov items c).2.2, q.AgreesWith R o' ov') :
    processContextsQ R o' ov' items c = processContextsQ R o ov items c ∧
    ∀ rc ∈ receipts, ∀ v, rc.result.outcome.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v
```

Nothing about correctness is encoded in the receipts: `receipts_sound` is proved from `receipt_exec` and the baseline's `traceC_cache_sound`, `traceC_value_sound` and `traceC_decision`; `prov_history` reads a derivation's terminal receipt, places its recorded key on that receipt's starting curve (`traceC_path_on_curve`) and transports the returned actual parity along the component (`historyParity_connected`), the initial case being the initial cache's soundness. Labels are τ; each returned label is converted through the receiving context's `NodeKind.bitOf`. `fold_decisions_ext` combines whole-fold determinism with soundness: two actual returns realising the same record, the same supplied contexts valid in both, each oracle pair correct for its own return, an initial cache sound for both, and agreement of the second pair on the first execution's combined footprint — the executions are identical and every resolved decision is the same correct bit in both. Unresolved (closed) and exhausted outcomes are explicit, carry no label, and nothing is inferred about their parity values.

## 6. Information dependencies

The runtime inputs of `processContextsQ` are the refined record, the rotor oracle off M, the visitedness oracle off dom(N), the supplied (context, budget) list and the initial finite cache; no σ₀, actual history, hidden period, future state or external parity value enters any definition. The stored fields read by the core anchors, π included, remain permitted inputs; nothing claims they are eliminated. Every label has one of three provenances (§4), each a proved value; the fold is a processor for supplied contexts and budgets and computes neither the M6 decision domains, the context validity premises nor the transport schedule.

## 7. Classical decisions; model versus extraction

`processContextsQ`, `foldFromEmpty` and the tracer are total noncomputable functions — the proved operational model, not extracted executable code. `Prov` and `ProvE` are Prop-valued inductive families: the theorems establish the existence of a finite derivation for each label; they compute no certificate. Receipt indexing is `rs[j]?`; the cache lookup is a decidable list search; the probe's branch tests and the lookups' domain tests are the record's propositions decided classically. No running time, asymptotic growth, distinct-cell bound or one-traversal-per-curve property is claimed.

## 8. Verification evidence (`docs/fold_provenance_evidence/`)

`EVIDENCE=docs/fold_provenance_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](fold_provenance_evidence/verify_parity_output.txt)): PASS — the root build (35 jobs), the Parity root (thirty-four modules, 57 jobs), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](fold_provenance_evidence/theorem_statements.txt), 836 named declarations, 50 added by this milestone), the kernel dependency audit over 1631 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](fold_provenance_evidence/kernel_axiom_audit.txt)), no placeholder token in the 36 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). A first run into this destination failed at the statement probe because the generator's declaration-name pattern does not accept `?`: the lemma then named `mem_of_getElem?` was renamed `mem_of_getElemOpt`, the partial directory was removed, and the archived run is a fresh run into a destination that did not exist. The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](fold_provenance_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The eleven earlier evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the three new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier (its header, the protected list gaining `docs/curve_cache_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](fold_provenance_evidence/toolchain.txt)).

The verifier now protects `docs/curve_cache_evidence` alongside the ten earlier archives; the refusals were rehearsed on a scratch replica with a build shim ([refusal_rehearsal_log.txt](fold_provenance_evidence/refusal_rehearsal_log.txt)): the new archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, six earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — nineteen refusals with status 2, no build invoked, the replica's checksum unchanged.

## 9. Remaining gaps

* Deferred: the axis/reflection anchor (D), mirror-pair caching, the external residual-bit input, geometry-answer caching, the twin theorem and the complete M6/M7 transducer. No externally supplied parity bit; nothing is inferred about parity elimination, closure or necessity on R; no trajectory dilation and no Addendum 4.
* The fold processes supplied contexts and budgets: the M6 decision domains, the context validity premises (hypotheses throughout §5) and the transport schedule are not computed; sufficient budgets come from component periods established outside the runtime.
* The bounds count query events, recorded states and list entries (duplicates allowed), not distinct cells, running time, asymptotic growth or one traversal per curve; labels cover observed prefixes only.
* Cache soundness and every provenance derivation live at one fixed return; no transport across laps. A nonempty-start derivation may end at an initial entry justified only by the initial cache's soundness.
* Closed and exhausted outcomes carry no label and their parity values are unknown to the fold.
