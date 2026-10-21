# Instruction — explicit parity input for unresolved closed curves, with conditional completion of the finite supplied-context fold (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 21:50 BST, the clock time of the recording) in the Claude Code session on branch `lean/fold-provenance-2026-10-21` (head 46d81fb). Recorded verbatim before any work began; the dedicated branch `lean/parity-input-2026-10-21` was created from the reviewed baseline immediately before this record.

> Begin a bounded Lean milestone formalising explicit parity input for unresolved closed curves, with conditional completion of the finite supplied-context fold.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `46d81fb25c76559281033654c1d668c54ac3e1bb`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read the completed correspondence reports through `docs/fold_provenance_report.md`, M7 v4 §4, and the tracing, cache, exact-path, whole-fold transcript and provenance proofs.
> The current fold resolves core anchors, E and cache hits. Closed curves remain unresolved. Formalise a separate completion layer whose additional information is explicitly supplied and recorded.
>
> 1. Define the additional input precisely.
>
> Introduce a finite, inspectable request constructed from a trace’s public data when its outcome is `closedWithoutAnchor`. Identify the normalised entry representative and the recorded closed path. Derive request eligibility and path coverage from the execution and existing exact-path results.
> The request must contain no actual history, future state, hidden component identifier or semantic membership oracle.
> Model its answer as an explicitly supplied curve parity τ. This authorises a mathematical input interface only. Do not implement or invoke any external service or empirical source.
> Keep answer correctness separate from request construction. State the semantic premise relating an answer to the actual crossing parity of the requested curve. Do not assume that geometry, visitedness or closure determines that bit.
> Describe these as curves unresolved by the implemented core/E/cache search. Axis anchor D and mirror reduction remain deferred, so do not identify this population with the final minimal M7 residual.
>
> 2. Add a completion layer without changing completed definitions.
>
> Preserve all existing definitions and theorem statements.
> Wrap the existing instrumented trace. Retain its raw outcome, path and transcript, and distinguish an added input answer from an anchor result.
> Request a bit only after operational closure. Exhaustion remains explicit and requests nothing.
> On receiving a bit, insert that τ label only at keys in the recorded closed path. Thread the augmented cache into subsequent contexts.
> Construct every receipt from the actual definition. Prove that each raw trace receipt equals `traceCQ` at the cache actually supplied to that step.
> Provide an empty-cache entry point. Convert returned labels through the receiving context’s `NodeKind.bitOf`.
>
> 3. Prove reuse and the request bound.
>
> Using `traceC_closed_path_covers`, prove that insertion after a closed trace labels every entry representative of that component.
> Prove preservation of cached-key presence through subsequent steps. Derive that a later context on that component needs no further external parity answer. Account for the possible normalisation rotor question before a cache hit.
> For requests emitted at one actual return, prove that distinct request positions refer to distinct components. Derive the finite bound by the number of supplied contexts.
> Use component membership only in the theorem and its proof. Runtime reuse must use the finite stored keys.
> Do not claim one traversal per curve, one question per cell, or one bit per mirror pair.
>
> 4. Extend transcript determinism and provenance.
>
> Record the geometry/visitedness questions and additional parity requests with their answers in their actual order.
> Prove the existing oracle-domain restrictions remain valid. Additional parity inputs must appear as a separate, explicit event type.
> For arbitrary oracle and answer functions, prove that agreement on the recorded answers of one complete execution determines its receipts, paths, requests, decisions, final cache and combined transcript. Derive evolving-cache equality step by step.
> Extend provenance with an explicit external-input root carrying its recorded request and answer. From an empty cache, every cached label must derive from a core anchor, E or recorded additional input, through strictly earlier cache dependencies.
> Do not disguise supplied bits as proved anchor values.
>
> 5. Prove conditional actual-history correctness and completion.
>
> Under the existing actual-return premises, valid supplied contexts, correct restricted oracles and the separately stated correctness premise for additional answers, prove cache soundness and decision-bit correctness.
> Under adequate supplied budgets, prove that every supplied context receives a value. Preserve an explicit exhaustion outcome without that budget premise.
> Combine operational determinism with soundness across two actual returns realising the same record, requiring agreement on the first execution’s complete recorded footprint, including additional parity answers.
> Keep all caches and provenance at one fixed return.
>
> 6. Preserve the scientific boundary.
>
> This is conditional completion of a processor for supplied contexts and budgets. It does not compute M6 decision domains, establish context validity, select budgets from hidden periods or implement the full transport schedule.
> Defer axis/reflection anchor D, mirror-pair caching, geometry-answer caching, the twin theorem and the complete M6/M7 transducer.
> Infer no parity elimination, necessity, state closure, scaling law or asymptotic conclusion on R. Distinguish the noncomputable operational model from executable extraction.
>
> 7. Verify and report.
>
> Use the current toolchain and standard library. Add new modules with minimal integration. No `sorry`, `admit`, project-specific unproved axioms, `native_decide` or equivalent proof bypasses.
> Add `docs/fold_provenance_evidence` to the protected historical archives before new verification writes. Preserve all twelve existing evidence archives byte for byte, including aliases and descendants. Use a genuinely fresh evidence destination. Rehearse refusals on scratch copies only.
> Run required builds, statement probes, kernel dependency audits and preservation checks. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver the exact input interface, request eligibility, transcript semantics, provenance, conditional soundness, completion theorem, request bound, verification evidence and remaining gaps.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash and a precise account of what remains conditional. If blocked, preserve compiling partial results and report the obstruction without silently strengthening assumptions. Stop there.
