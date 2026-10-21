# Instruction — the finite curve-label cache, its integration with contextual tracing, and sound reuse across supplied decision contexts (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 18:56 BST, the clock time of the recording) in the Claude Code session on branch `lean/decision-anchor-2026-10-21` (head f9d6afa). Recorded verbatim before any work began.

> Begin a bounded Lean milestone for a finite curve-label cache, its integration with contextual tracing, and sound reuse across supplied decision contexts.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `f9d6afa`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata.
> Preserve every frozen M6 file, M7 manuscript, research record and historical evidence archive. Do not append to the protected research living record.
> Read corrected M7_PARITY_REDUCTION.md v4 §4’s cache and anchor-search descriptions, and the completed Lean reports and proofs through decision_anchor_report.md.
>
> 1. Define a finite cache with explicit information content.
>
> Use a finite inspectable structure keyed by observed local arcs or their entry-half-edge representatives. Prove the correspondence between the chosen key and a local arc.
> Cache curve labels τ_i. Convert a cached value to the decision bit using NodeKind.bitOf: p′ = τ at node (7′), π′ = 1 + τ at node (11′).
> The public cache type must contain no σ₀, actual tiling, history, global component identifier or unrestricted component-membership function.
> Define cache soundness separately against actual crossing history at one fixed return T_i. Prove the empty cache is sound. The principal construction must start empty and derive every inserted value from a proved core anchor, E, or an already sound cache hit.
> Arbitrary initially sound caches may be treated in general lemmas, but must not become an unexplained source of parity information.
> Keep the cache’s lifetime within one fixed T_i configuration. Do not transport it across a lap without a separate theorem.
>
> 2. Record the geometry actually observed.
>
> Extend tracing with a finite record of the directed states or local arcs visited, including the terminal state where a value is obtained.
> Prove every recorded key lies on the starting curve under the existing correctness premises.
> An early-stopping trace has observed only a prefix. Insert labels only for keys justified by that observed prefix. Do not populate the untraced remainder through semantic CurveConnected membership, a hidden complete curve, or an unrecorded traversal.
> If the manuscript’s abstract whole-curve cache notation needs qualification for this implementation, record the distinction in the new Lean report. Preserve the manuscript itself.
> Closure and exhaustion supply no curve value. They must not create labelled entries by guessing. Unlabelled progress may be retained separately if useful, with its meaning explicit.
>
> 3. Add cache-aware contextual tracing.
>
> Preserve the existing cache-free definitions, outcomes and theorem statements. Add a new tracer with distinct provenance for cache hits, core anchors and E.
> At each entered directed state, check the finite cache before further anchor tests or advancement. A cache lookup must be an ordinary lookup on the stored finite keys, without geometry queries or semantic component tests.
> On a cache hit, return the cached curve label. On a proved anchor or cache hit, propagate that label to the newly observed prefix.
> Prove insertion preserves cache soundness and existing mappings under the invariant. Establish consistency of overlapping insertions rather than assuming it.
> State the exact order of normalisation, cache lookup, E testing, core probing, fuel handling, advancement and closure. Account for any normalisation query before an immediate cache hit.
> Prove correspondence with traceE/traceEQ when the initial cache is empty, accounting for the added path and cache outputs.
>
> 4. Prove sound reuse.
>
> For actual odd block-aligned returns, a realising refined record, correct oracles, a sound initial cache and a valid decision context, prove:
>
> * every returned curve value equals the actual crossing parity of the starting other arc;
> * every cache entry added is sound;
> * the resulting decision bit is NodeKind.bitOf that value;
> * labels reused between node kinds retain the correct complement.
>
> Prove that every successful update adds only observed keys and values justified by the existing proof chain.
> Prove a same-component reuse result: if the initial cache contains a sound entry on the new starting curve, sufficient fuel resolves the new decision through a cache hit or an earlier sound anchor. It cannot finish by closure without a value.
> Use finite-component coverage to justify reaching an existing cached entry. The runtime must not test global component equality.
> Retain the existing sufficient-period budget and stability guarantees, suitably extended to cache-aware outcomes.
>
> 5. Preserve query guarantees and support finite reuse.
>
> Give the cache-aware tracer an explicit query transcript. Prove:
>
> * every rotor question lies outside M;
> * every visitedness question lies outside dom(N);
> * cache lookup and insertion ask no oracle question;
> * the instrumented result agrees with the uninstrumented tracer;
> * finite-footprint determinism holds from agreement on one execution’s recorded answers, with the same initial cache and public inputs.
>
> Prove an event bound that accounts for normalisation, final probes and closure. Distinguish query events, distinct queried cells and visited arc keys.
> Do not claim every arc is globally traversed once: unresolved or exhausted prefixes may be revisited, and normalisation may repeat a question. A geometry-answer cache is outside this milestone.
> Add a small fold over a supplied finite list of valid decision contexts and public fuel budgets. Prove preservation of cache soundness and correctness of every returned decision bit. Keep unresolved and exhausted outcomes explicit.
> This is processing of supplied contexts. It does not establish that the full M6 schedule computes those contexts or their validity premises.
>
> 6. Verify and preserve scope.
>
> Defer axis/reflection anchor D, mirror-pair caching, external residual-bit input, the twin theorem, geometry-answer caching and the complete M6/M7 transducer. No externally supplied parity bit is authorised in this milestone.
> Infer no parity elimination, closure or necessity on R. A closed trace remains unresolved with respect to D and any later residual analysis.
> Use the current toolchain and standard library. Preserve existing definitions and theorem statements through new modules and bridge lemmas.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use genuinely fresh evidence. Protect docs/decision_anchor_evidence alongside every earlier archive, including aliases and descendants. Rehearse refusals on scratch copies only. Run required builds, preservation checks, statement probes and kernel dependency audits. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact definitions and theorem signatures, cache provenance and information dependencies, stopping and query semantics, actual-history correspondence, verification evidence and remaining gaps. Distinguish the proved operational model from executable extraction.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, cache invariant, tracing/reuse and finite-fold results, verification results and remaining gaps. If blocked, preserve compiling partial results and report the precise obstruction without silently strengthening assumptions. Stop there.
