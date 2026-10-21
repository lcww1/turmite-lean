# Instruction — the decision-cell anchor E, its integration into single-curve tracing, and explicit semantic closure certificates (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 16:50 BST, the clock time of the recording) in the Claude Code session on branch `lean/curve-tracing-2026-10-21` (head ceef44a). Recorded verbatim before any work began.

> Begin a bounded Lean milestone for the M7 decision-cell anchor E, its integration into single-curve tracing, and explicit semantic closure certificates.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `ceef44a`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata.
> Preserve every frozen M6 file, M7 manuscript, research record and historical evidence archive. Do not append to the protected research living record.
> Read corrected M7_PARITY_REDUCTION.md v4 §3, especially Lemma P2(E), and §4’s anchor search. Read the existing Lean correspondence reports and completed decision-domain, history, tracing and query proofs.
>
> 1. Make semantic closure explicit.
>
> The completed `trace_closed_certifies` proves that every probe on the traced curve returns `none`. It does not require VisOracleCorrect, so its immediate conclusion concerns recognition by the supplied oracle.
> Preserve that theorem. Add a precise observable-data characterisation of a negative core probe, then derive a semantic closure corollary under both correct oracle promises.
> For a closed core trace at an actual block-aligned return, prove that every cell of its curve:
>
> * lies outside cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i);
> * is visited at T_i.
>
> Derive these conclusions from the completed probe and coverage results. Do not put them into a well-formedness assumption.
> Clarify relevant comments and record the distinction in the new report. Preserve historical reports byte-for-byte. Closure still says nothing about D/E until their respective rules have been incorporated.
>
> 2. Prove the decision-cell anchor E.
>
> For a valid node-(7) decision context, let b name the decision cell’s other arc and a its role arc. If the T_i curve through b also contains a, prove its actual crossing parity is 0.
> For a valid node-(11) decision context, prove the analogous value is 1.
> Derive the role information and time correspondence from existing decision-domain extraction, untouchedness, certificate and actual-history results. Do not assume the desired role label or decision bit.
> Consequently prove:
>
> * Node (7′): E gives p′ = 0 and the cell is not exchanged by lap i+3.
> * Node (11′): E gives π′ = 1 + 1 = 0.
>
> Both arcs must belong to the same T_i component. Mere incidence of that component with the decision cell is insufficient.
>
> 3. Recognise E using public traversal data.
>
> Introduce a public node-kind tag distinguishing node (7′) and node (11′). Any decision-context record must contain only permitted geometric context and that tag, with semantic validity stated separately.
> The tracer and detector must receive no σ₀, actual history, future state, crossing label or externally supplied E value.
> Use the directed entry-side representation where possible: after normalising the starting other arc to e₀, entering the starting cell through a different entry-side state identifies its other tile arc. Prove this local geometric fact and connect it to the role arc under the valid decision-context hypotheses.
> This recognition should need no new oracle question. Distinguish it carefully from returning to e₀, which closes the traversal.
> Keep existing role-incidence premises explicit where needed. This milestone does not establish that the complete M6 schedule computes those premises.
>
> 4. Extend the tracer without changing completed definitions.
>
> Add a contextual tracer incorporating E alongside B1–B3/C. Preserve the existing TraceOutcome, trace and traceQ meanings.
> Use a new outcome or provenance tag that distinguishes a core anchor from E; do not reinterpret foundCoreAnchor to include E silently.
> Specify the order of E testing, core probing, advancing and checking closure. The starting cell must still be probed for C, and a return through its other arc must be tested for E before being lost to a closure check.
> State normalisation’s query order explicitly, including any rotor lookup before the initial C probe. Claim correspondence only with the policy actually formalised.
> Keep explicit exhaustion and closure outcomes. Neither may return a guessed parity.
>
> 5. Preserve the operational guarantees.
>
> Extend the instrumented query semantics and prove agreement between instrumented and uninstrumented outcomes.
> Prove:
>
> * every rotor query remains outside M;
> * every visitedness query remains outside dom(N);
> * E recognition issues no additional oracle question;
> * finite-footprint determinism requires agreement only on recorded answers;
> * sufficient finite fuel exists at actual block-aligned returns;
> * the existing component period supplies a sufficient budget;
> * completed outcomes are stable under additional fuel.
>
> The runtime functions must not choose fuel from the hidden configuration or receive a complete curve or period. Use the period only in external sufficiency proofs.
> Account explicitly for normalisation, the final probe and closure handling in any event bound. These remain operational model results; executable extraction and runtime costs are separate.
>
> 6. Prove actual-history soundness and completeness of recognition.
>
> For odd block-aligned returns with a realising refined record, correct oracles and a valid decision context, prove every returned anchor value equals the actual crossing parity of the starting other arc.
> Prove consistency between E and any recognised core anchor on the same curve.
> Connect the extended tracer to the two actual-history decision formulas, preserving:
>
> * p′ = the returned curve value;
> * π′ = 1 + the returned curve value.
>
> Use coverage to prove that, if both decision-cell arcs lie on the traced component, a sufficiently funded trace resolves the value through E or an earlier sound anchor.
> For closure under correct oracles, prove absence of B1–B3/C anchors and absence of E for this decision context. Do not call the result fully anchor-free or residual: axis anchor D remains outside scope.
>
> 7. Verify and preserve scope.
>
> Keep this to one curve and E plus the core anchors. Defer reflection/axis anchor D, curve caches, residual-bit scheduling, the twin theorem and the complete M6/M7 transducer. Infer no parity elimination, closure or necessity on R.
> Use the current toolchain and standard library. Preserve existing definitions and theorem statements through new modules and bridge lemmas.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use genuinely fresh evidence. Protect docs/curve_tracing_evidence alongside every earlier archive, including aliases and descendants. Rehearse refusals on scratch copies only. Run required builds, preservation checks, statement probes and kernel dependency audits. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact definitions and theorem signatures, information dependencies, operational stopping and query semantics, actual-history correspondence, verification evidence and remaining gaps.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, semantic closure and E results, tracing guarantees and verification results. If blocked, preserve compiling partial results and report the precise obstruction without silently strengthening assumptions. Stop there.
