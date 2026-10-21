# Instruction — the complete query transcript and empty-cache provenance of the finite fold (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 19:39 BST, the clock time of the recording) in the Claude Code session on branch `lean/curve-cache-2026-10-21` (head b51b8b5). Recorded verbatim before any work began.

> Begin a bounded Lean milestone proving a complete query transcript and empty-cache provenance for the finite fold over supplied decision contexts.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `b51b8b5`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata.
> Preserve every frozen M6 file, M7 manuscript, research record and historical evidence archive. Do not append to the protected research living record.
> Read the completed correspondence reports through curve_cache_report.md, M7_PARITY_REDUCTION.md v4 §4, and the existing cache, tracing, transcript and finite-fold proofs.
> The current boundary is that traceCQ has a transcript and finite-footprint determinism, while processContexts has output-length and soundness theorems. Lift the operational guarantees to the whole fold without assuming them.
>
> 1. Strengthen observed-path correspondence.
>
> Preserve all completed definitions and theorem statements.
> Prove an exact description of the public traceC path as the reverse of the finite directed prefix actually visited, beginning at the normalised start and including its terminal state. The current path_mem inclusion remains available, but the new result should identify the recorded prefix and its order.
> Relate the terminal position and prefix length to the outcome and fuel. Account explicitly for the final probe and closure handling.
> For a closed trace under the existing actual-return premises, prove that its recorded path covers every entry representative of the component. Derive this from the operational path and period results; do not manufacture a complete curve from semantic membership.
> These are geometry and provenance results. Closure still supplies no parity label.
>
> 2. Instrument the finite fold.
>
> Add an instrumented fold built from traceCQ. Preserve processContexts unchanged.
> Return the existing outcomes and final cache together with the ordered combined query transcript and finite per-context receipts. Each receipt should identify its context, public budget, trace result, observed path and local transcript, with the cache threading explicit or recoverable.
> Construct receipts from the execution itself. Do not define receipt validity by assuming the desired correctness, provenance or determinism conclusions.
> Prove projection to processContexts exactly, including outcome order and final cache. Prove that receipt contexts and budgets align with the supplied list, including duplicate contexts.
> Use explicit sharing of step results in the new definitions so each recorded step is used consistently.
> The runtime inputs remain the refined record, restricted oracles, supplied contexts and budgets, and an initial finite cache. No σ₀, actual history, hidden period, future state or external parity value may enter.
>
> 3. Prove whole-fold access and footprint determinism.
>
> Prove the combined transcript is the ordered concatenation of the per-context transcripts using the caches actually threaded by the fold.
> Prove every rotor question lies outside M and every visitedness question outside dom(N). Cache operations introduce no oracle question.
> With the same record, supplied list and initial cache, prove that agreement on the recorded answers of one complete fold execution gives equality of:
>
> * all outcomes;
> * all receipts and observed paths;
> * the final cache;
> * the combined transcript.
>
> Require agreement only on questions that execution asked. In the induction, derive equality of the cache passed to the next context from the preceding trace result; do not assume evolving caches agree independently.
> State this operational theorem for arbitrary oracle functions. Keep actual-oracle correctness as a separate premise for semantic soundness.
>
> 4. Prove provenance from an empty cache.
>
> Add an explicit empty-cache entry point or corollary for the instrumented fold.
> Prove every labelled entry added during the fold belongs to a recorded observed path carrying a returned curve value. Closure and exhaustion add no labelled entries.
> Prove a finite provenance derivation for every final cache entry and cache-hit value:
>
> * a root is a recorded core-anchor or E result;
> * reuse refers to an entry present before that trace;
> * cache-hit dependencies lead to strictly earlier traces;
> * with an empty initial cache, no unexplained initial-label root remains.
>
> Stored fields used by core anchors, including π, remain permitted inputs. Do not claim those stored parity fields have been eliminated.
> General nonempty-cache lemmas may terminate a derivation at an explicitly identified initial entry under its soundness assumption. Keep that general case distinct from the empty-start result.
> Derive actual crossing-history correctness and decision-bit correctness from these operational results and the completed soundness proofs. Do not encode correct labels in receipt assumptions.
> Cache labels remain τ. Convert each returned label through the receiving context’s NodeKind.bitOf.
>
> 5. State the finite interface and bounds precisely.
>
> Prove finite bounds for:
>
> * combined query events, using the sum of the existing per-trace bounds;
> * recorded path lengths;
> * cache-entry growth, counting list entries and allowing duplicates.
>
> Do not turn these into bounds on distinct cells, running time, asymptotic growth or one traversal per curve.
> Under adequate supplied budgets, prove the fold reports values or closures without fuel exhaustion. Sufficient budgets may be established externally from the existing component periods; the runtime must not select them from hidden executions.
> Combine footprint determinism with actual-history soundness: for two actual returns realising the same record, with the same supplied contexts valid in both and agreement on the first execution’s combined footprint, prove equality of the resolved decision answers.
> Keep unresolved and exhausted outcomes explicit. Infer nothing about their unknown parity values.
> This remains a processor for supplied contexts. Do not claim that it computes the M6 decision domains, context validity premises or the full transport schedule.
>
> 6. Verify and preserve scope.
>
> Defer axis/reflection anchor D, mirror-pair caching, external residual-bit input, geometry-answer caching, the twin theorem and the complete M6/M7 transducer. No externally supplied parity bit is authorised in this milestone.
> Infer no parity elimination, closure or necessity on R. Keep cache soundness at one fixed return; no transport across laps is authorised.
> Use the current toolchain and standard library. Add new modules and minimal integration, preserving existing definitions and theorem statements.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use genuinely fresh evidence. Protect docs/curve_cache_evidence alongside every earlier archive, including aliases and descendants. Rehearse refusals on scratch copies only. Run required builds, preservation checks, statement probes and kernel dependency audits. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact definitions and theorem signatures, receipt and label provenance, whole-fold query semantics and determinism, actual-history correspondence, verification evidence and remaining gaps. Distinguish the proved operational model from executable extraction.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, whole-fold interface and empty-cache provenance results, verification results and remaining gaps. If blocked, preserve compiling partial results and report the precise obstruction without silently strengthening assumptions. Stop there.
