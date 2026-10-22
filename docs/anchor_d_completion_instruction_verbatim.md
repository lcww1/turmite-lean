# Instruction — anchor D through conditional completion, the finite fold, provenance, the answer-independent request schedule and finite-vector factorisation (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 21:34 BST, the clock time of the recording) in the Claude Code session on branch `lean/anchor-d-tracing-2026-10-22` (head c8bf1a5). Recorded verbatim before any work began; the dedicated branch `lean/anchor-d-completion-2026-10-22` was created from the reviewed baseline immediately before this record.

> Continue from reviewed commit `c8bf1a5cb48a12316f845b8e53bac811b1a55d95` in `/Users/liamwelsh/Claude/turmite-lean`.
> Implement the next Lean milestone: integrate anchor D through conditional completion, the finite fold, provenance, the answer-independent request schedule and finite-vector factorisation.
> The completed per-trace foundation is `TracingD.lean` and `TracingDQueries.lean`. Preserve its operational meaning and exact assumptions. The objective is a complete D-aware conditional interface for a supplied finite list of contexts and budgets, with actual-history soundness—not automatic context production or the complete M6 transducer.
> Read the repository instructions and relevant correspondence reports first. Record this commission verbatim inside the Lean repository.
>
> 1. Preserve the existing interfaces; add D-aware entry points.
>
> Keep all completed definitions and theorem statements unchanged, including `traceC`, `traceCQ`, the existing folds, provenance, request schedule and vector interface. Add new modules and entry points, reusing generic helpers where their types and hypotheses fit.
> The new execution must use `traceDQ`, retaining its priority, exact path, zero-fuel D inspection and shared geometry read.
> Runtime inputs remain the stored record, restricted geometry and visitedness oracles, context, cache and fuel. Actual history, symmetry proofs, component membership and semantic correctness belong in theorem premises, not runtime inputs.
>
> 2. Define D-aware conditional completion and its finite fold.
>
> Reuse `ParityRequest`, event types and answer-correctness predicates where compatible.
> An external parity request may arise only from a raw `closedWithoutAnchor` outcome. Establish its representative and path from the new tracer’s exact-path and closure theorems. Prove the closed recorded path covers the component’s entry representatives before using that coverage to justify caching an externally supplied label.
> A D outcome supplies the curve label zero directly and emits no external parity request. Exhaustion remains unresolved and leaves the cache unchanged.
> Build a finite fold over the supplied ordered list of contexts and budgets. Preserve duplicates and record each receipt’s actual incoming cache. Prove:
>
> * exact receipt alignment and cache threading;
> * each raw receipt is `traceDQ` at that receipt’s actual incoming cache;
> * the combined transcript is the ordered concatenation of geometry/visitedness events and external-answer events;
> * an empty-cache entry point;
> * lawful oracle domains throughout the fold;
> * finite bounds derived from the per-trace bounds.
>
> Count query events separately from distinct cells. Include normalisation queries and mate-inspection queries at zero fuel.
> Do not claim the new completed fold projects to the old whole fold: D changes values, cache contents and later requests.
>
> 3. Carry provenance and footprint determinism through the fold.
>
> Distinguish core, E, D and external-answer roots. A D root must retain the recorded state, its `AxisEnd` witness and label zero. A cache hit must refer to an initial entry or a strictly earlier producing receipt. From an empty initial cache, prove every value has a justified root with no unexplained initial entry.
> Keep cache insertions restricted to recorded keys. Inspecting a tile mate must not create a key for an unrecorded state.
> Prove whole-fold finite-footprint determinism for arbitrary oracle functions and external answer functions: agreement on the first execution’s recorded events determines the entire result, including receipts, D witnesses, paths, caches, requests and transcript. Derive equality of successive caches through the fold rather than assuming it.
> Keep operational determinism separate from actual-history correctness.
>
> 4. Prove the new request population’s properties.
>
> Using `traceD_closed_not_meetsLine`, prove every emitted external request concerns a component that does not meet the mirror line, under the actual-geometry hypotheses needed by that theorem. Do not add reflection invariance, correct external answers or adequate fuel to this geometric result unless the proof requires them.
> Under adequate fuel, a context whose component meets the line must resolve without an external request. It may resolve through a cache hit, E or a core anchor before D.
> Prove distinct request positions concern distinct actual components, using closure coverage and persistent cache-key presence. This uniqueness must not depend on external answer correctness. Derive the request-count bound by the number of supplied contexts.
> Do not claim one bit per mirror pair, a literal subsequence of the old schedule, or measured savings.
>
> 5. Re-establish erasure, the schedule and vector factorisation.
>
> Prove the D-aware execution’s erased behaviour depends on cache-key presence, not cached label values. Preserve ordered keys with duplicates, outcome constructors, D states and endpoint witnesses, paths, query transcripts, exhaustion data and request identities.
> Use this to prove the external-request schedule is independent of external answer values. Define the new schedule from the empty-cache fold using a dummy answer function; the dummy function is a mathematical device and carries no correctness claim.
> Reuse generic indexing and vector helpers where possible. Establish the new schedule’s positional injectivity from the new request-uniqueness theorem.
> Provide encoding and decoding for a vector indexed by the new schedule. Prove:
>
> * reconstruction of the complete execution from its encoded answers;
> * agreement on scheduled answers suffices for equality of the complete execution;
> * each emitted input uses its corresponding coordinate;
> * every coordinate is used, with the required injectivity hypotheses;
> * defaults outside the schedule are irrelevant.
>
> The new schedule needs its own indexing proof. Do not identify its coordinates with the old schedule without a theorem.
>
> 6. Prove actual-history soundness and conditional completeness.
>
> State the complete assumptions explicitly, following the existing per-trace results: a realising stored record at one fixed return, block alignment, initial reflection invariance for D soundness, odd return where the decision formulas or parity-transfer lemmas require it, correct restricted geometry and visitedness oracles, valid supplied contexts, and a sound initial cache—or the empty-cache specialisation.
> Require external-answer or vector correctness only for the requests actually emitted by the new D-aware schedule.
> Prove returned labels, cache entries and decision results agree with actual history. D’s label zero must follow from the proved axis theorem, independently of external-answer correctness. Keep the distinction between the curve label and the decision bit: D gives bit zero at node (7) and bit one at node (11).
> With adequate supplied budgets, prove every receipt resolves, conditional on correct external inputs. Without adequate budgets, retain explicit exhaustion.
> Make clear which geometric theorems need fewer assumptions than the full soundness theorem. Do not extend these D-aware soundness claims to nonsymmetric starts or arbitrary class-𝒜 certificates.
>
> 7. Verification, preservation and reporting.
>
> Preserve frozen M6 documents, plan, tool, run outputs, transcript and hash lists. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata and generated files.
> Before any verification write, protect `docs/anchor_d_tracing_evidence` alongside every earlier evidence archive. Preserve all eighteen existing archives byte for byte. Use a fresh, previously absent evidence destination. Rehearse destination refusals only in scratch replicas, covering protected paths, descendants, aliases, existing destinations and paths outside the permitted evidence area.
> Run the required Lean builds, statement probes, kernel-axiom audit and preservation checks. Run verification that regenerates historical root outputs in a scratch copy, then compare those outputs byte for byte. Preserve existing definitions and theorem signatures; report any unavoidable integration change explicitly.
> Write a correspondence report giving the exact new APIs and theorem statements, their premises, provenance rules, request-uniqueness argument, vector indexing, verification evidence and remaining gaps.
> Leave mirror caching, mirror-pair vector compression, automatic context and budget generation, executable extraction and the complete M6/M7 transducer for later milestones. Make no claim of parity elimination, necessity on R, state closure or asymptotic behaviour.
> Do not start empirical runs, validation, replay, witness generation, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions, token creation or Addendum 4.
> Commit only explicit authorised paths on a new milestone branch. Do not amend earlier commits or push. If a substantive obstruction appears, preserve a compiling partial result, report the exact obstruction and stop without weakening the target through an unannounced assumption.
