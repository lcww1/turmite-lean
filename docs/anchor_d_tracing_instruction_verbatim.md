# Instruction — anchor D integrated into cache-aware contextual tracing, with explicit query semantics and actual-history soundness (verbatim)

Received 2026-10-22 (recorded at 2026-10-22 19:44 BST, the clock time of the recording) in the Claude Code session on branch `lean/axis-zero-2026-10-22` (head 05944a8). Recorded verbatim before any work began; the dedicated branch `lean/anchor-d-tracing-2026-10-22` was created from the reviewed baseline immediately before this record.

> Begin a bounded Lean milestone integrating anchor D into cache-aware contextual tracing, with explicit query semantics and actual-history soundness.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `05944a8b88ad498cdcbb198f7236735071dc80dd`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read the completed reports through `docs/axis_zero_report.md`, M7 v4 §4’s anchor-search order, and the existing cache-aware tracer, query transcript, exact-path, cache and axis-zero proofs.
> The semantic theorem for D is complete. Implement its local recognition inside a new cache-aware tracer and prove the resulting operational guarantees. Preserve all completed definitions and theorem statements.
>
> 1. Define a local D detector.
>
> Recognise that either endpoint of the currently entered local tile arc lies on the mirror line:
>
> * the current half-edge’s midpoint is on the line; or
> * the midpoint of its tile mate is on the line.
>
> Use the existing doubled-coordinate convention and restricted geometry lookup. Do not recognise D merely from the cell’s row.
> The detector must use only the refined record, permitted geometry answers and local traversal data. `MeetsLine`, actual history, global component membership, future states and symmetry witnesses must not enter the runtime definition.
> Reflection invariance of the initial field is a semantic promise for soundness, not a runtime test or input.
> Retain a finite witness identifying the recorded state and which endpoint justified D.
>
> 2. Add a D-aware cache tracer and instrumented version.
>
> Keep `traceC`, `traceCQ` and all existing folds and interfaces unchanged. Add separate entry points with the same permitted operational inputs: record, restricted rotor and visitedness oracles, decision context, initial finite cache and public fuel.
> After normalisation, preserve this priority at each recorded state:
>
> * cache hit;
> * E;
> * core anchors B1–B3/C;
> * D;
> * exhaustion or advance and closure handling.
>
> Test D before exhaustion, including at zero remaining fuel. If inspecting the other endpoint requires geometry there, record that read. Advance only with positive fuel.
> Use explicit sharing: geometry obtained to inspect the other endpoint must also supply the subsequent advance if no D anchor is found. Avoid a second geometry lookup for that same operation.
> Give D a distinct outcome and provenance, returning curve label τ = 0. Do not disguise it as a core anchor or external parity answer.
> Record only directed states actually reached. Inspecting the other endpoint does not mean the neighbouring state was entered.
>
> 3. Prove path, termination and cache guarantees.
>
> Prove structural termination under the supplied fuel and the exact correspondence between the instrumented and uninstrumented new tracer.
> Establish that the recorded path is the reverse of the directed prefix actually visited, with its terminal state included. Account for D recognition through the other endpoint without a further advance.
> For a returned value, insert that label only at keys in the recorded prefix. Closure and exhaustion leave the cache unchanged.
> Prove:
>
> * every added entry is an observed key carrying the returned value;
> * recorded keys are entry representatives on the starting component under the existing actual-geometry premises;
> * the initial cache’s soundness and entry-key property are preserved under the soundness premises below;
> * D outcomes carry the proved local endpoint witness.
>
> Do not manufacture the untraced remainder of a component or claim one traversal per curve.
>
> 4. Prove query-domain compliance and footprint determinism.
>
> Record normalisation, core-probe and geometry questions in their actual order. Coordinate tests, cache operations and returning D’s proved constant introduce no parity question.
> Prove every rotor question lies outside the material and every visitedness question outside `dom(N)`.
> Account for:
>
> * a possible normalisation rotor question before an immediate cache hit;
> * the geometry read needed to inspect the other endpoint;
> * inspection at zero remaining fuel;
> * reuse of that geometry for an advance.
>
> Prove a finite event bound from the actual definition. Count events, not distinct cells.
> For arbitrary oracle functions, prove that agreement on one execution’s recorded answers determines the complete new result: outcome, D witness, observed path, cache and transcript. Require agreement only on questions that execution asked.
> Keep operational determinism separate from semantic oracle correctness.
>
> 5. Derive actual-history and decision correctness.
>
> Under a block-aligned reflection-invariant initial field, a realising record, correct restricted oracles, a valid context, an odd return where required by the decision formulas, and a sound initial cache:
>
> * prove every returned value is the actual crossing parity of the starting other arc;
> * prove resulting cache soundness;
> * prove decision correctness through the receiving context’s `NodeKind.bitOf`.
>
> For D, derive the non-origin premise from context validity and path connectivity, then apply the completed axis-zero theorem. Do not assume that every axis-crossing component has label zero.
> Labels remain τ. In particular, D’s τ = 0 gives decision bit 0 at node 7 and bit 1 at node 11.
> Give empty-cache corollaries without an initial-cache soundness hypothesis.
>
> 6. Prove completeness and the meaning of closure.
>
> With adequate supplied fuel, derive a returned value or closure without exhaustion from the component-period results.
> Prove that a component meeting the mirror line receives a value under adequate fuel. Earlier cache, E or core results may resolve it before D.
> Prove that a closed result, under the appropriate actual-geometry premises, certifies that the starting component does not meet the mirror line. Derive this from the operational negative tests and coverage of the recorded closed path.
> Keep exhaustion explicit and make no absence-of-axis conclusion from an exhausted prefix.
>
> 7. Preserve the remaining boundary and verify.
>
> This milestone integrates D per trace. Defer its lifting through completed folds, provenance families, answer-independent schedules and finite-vector factorisation. Do not claim those existing interfaces have acquired D.
> Also defer operational mirror caching, compressed vector inputs, classification corollaries, automatic context production, automatic budget selection and the complete M6/M7 transducer.
> Do not extend D’s semantic soundness to arbitrary class-𝒜 certificates or nonsymmetric starts. Infer no parity elimination, necessity, state closure, scaling law or asymptotic conclusion on R.
> Use the current toolchain and standard library. Add new modules with minimal integration. No `sorry`, `admit`, project-specific unproved axioms, `native_decide` or equivalent proof bypasses.
> Add `docs/axis_zero_evidence` to the protected historical archives before new verification writes. Preserve all seventeen existing evidence archives byte for byte, including aliases and descendants. Use genuinely fresh evidence and rehearse refusals on scratch copies only.
> Run required builds, statement probes, kernel dependency audits and preservation checks. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact definitions and theorem signatures, D recognition and witness semantics, traversal priority, fuel and query accounting, cache provenance, footprint determinism, actual-history soundness, completeness, verification evidence and remaining gaps.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash and clearly distinguish the new per-trace results from the deferred fold/vector integration. If blocked, preserve compiling partial results and report the precise obstruction without silently strengthening assumptions. Stop there.
