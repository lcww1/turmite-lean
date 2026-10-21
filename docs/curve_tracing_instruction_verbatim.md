# Instruction — the finite single-curve tracing and core-anchor recognition milestone (verbatim)

Received 2026-10-21 (recorded at 2026-10-21 16:13 BST, the clock time of the recording) in the Claude Code session on branch `lean/stored-arcs-2026-10-21` (head e19f179). Recorded verbatim before any work began.

> Begin a bounded Lean milestone for finite tracing of a single T_i curve and recognition of the core M7 anchors B1–B3 and C.
> Work in `/Users/liamwelsh/Claude/turmite-lean`. Read applicable AGENTS.md instructions and inspect the current state. The reviewed baseline is `e19f179`. Preserve intervening work and pre-existing changes. Use a dedicated branch; do not reset, stash, clean, amend earlier commits or push.
> All writes, builds, logs and records must remain inside turmite-lean or an explicitly authorised temporary location. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata. Preserve all frozen M6 files, M7 manuscripts, research records and historical evidence. Do not append to the protected research living record.
> Read corrected M7_PARITY_REDUCTION.md v4 §3–§4 and the existing Lean correspondence reports, especially stored_arcs_report.md. Use the completed StoredArcs, Lookups, Anchors, History and finite-support results.
>
> 1. Correct the small correspondence overstatement.
>
> The comment on `rotorLookup_ext_returns` says all three stages, but its conclusion establishes T_i agreement only. Narrow the comment to its actual statement. Preserve the theorem’s definition, statement and proof. Separate later-stage corollaries may be added if useful.
> Record this clarification in the new report; preserve the historical report byte-for-byte.
>
> 2. Define the local frozen traversal.
>
> Trace the T_i curve using geometry supplied by `rotorLookup`: K1 on M, Q_rot outside M.
> Use the existing step convention: internal tile mate, then cross to the neighbouring cell. Prove correspondence with the existing curveGraph Q operation.
> Support a named starting half-edge or arc. State and justify entry-side normalisation where required, using observable data and permitted lookups only. Prove it retains the relevant curve and crossing label.
> Keep half-edge representatives, physical edges, tile arcs and directed entry-side states distinct. A cell can occur through both arcs; revisiting a cell must not itself count as closure.
> The public tracer must receive no hidden σ₀, actual tiling, future state, complete curve, crossing labels or certificate-selected period.
>
> 3. Give the tracer explicit operational outcomes.
>
> A fuel-bounded definition is acceptable and preferred if it keeps the access model transparent. Its inputs should be the refined record, the two domain-restricted oracles, the starting context and a public natural-number fuel budget.
> Distinguish:
>
> * FoundCoreAnchor, with the named anchor and its value.
> * ClosedWithoutCoreAnchor.
> * Exhausted, carrying appropriate partial progress.
>
> Probe the starting cell, including C, so an unvisited decision cell cannot be missed. Subsequently test B1–B3 and C using the completed anchor rules, stored N and permitted visitedness lookup.
> Closure must mean a positive return to the appropriate initial directed state after the required probes. Specify the order of probing, advancing and checking closure.
> Return no parity value when the trace closes without a recognised core anchor or exhausts its budget. Exhaustion is a budget outcome, not a mathematical obstruction.
> Do not select runtime fuel or a stopping point from the hidden actual configuration. Termination proofs may establish externally that a sufficient finite budget exists.
>
> 4. Account for oracle access explicitly.
>
> Add instrumented lookup wrappers or equivalent operational query semantics. Prove their returned values agree with the completed lookup functions.
> Record rotor and visitedness questions, cells and answers. Prove every recorded rotor question lies outside M and every visitedness question outside dom(N). Stored reads require no oracle question.
> Ensure every external answer affecting traversal or anchor selection is accounted for. No per-cell parity oracle is available.
> Prove finite-footprint determinism: with the same stored record, start and fuel, agreement on the answers requested by one execution gives the same execution outcome and query transcript in the other. Avoid requiring agreement at unqueried cells when the stronger local statement can be proved.
> Caches are deferred. Distinguish repeated query events from distinct queried cells, and claim only bounds actually proved.
>
> 5. Prove finiteness, closure and coverage.
>
> The traced curve is generally not the origin curve. Derive finiteness of its component at every actual block-aligned return from finite rotor support and `component_finite_of_finiteRotorSupport`. FiniteOrigin alone is insufficient for this step.
> Generalise or bridge the existing itinerary/period results as needed. Prove a finite positive period, absence of premature repetition, and coverage of every tile arc of the component by the directed entry-side traversal.
> Account for the second Q-orbit: explain why entry-side traversal nevertheless covers every relevant arc and cell of the undirected curve.
> For correct oracles at an actual return, prove a sufficient finite fuel budget yields FoundCoreAnchor or ClosedWithoutCoreAnchor. Give an explicit sufficient bound in terms of the derived period, accounting for initial probing, normalisation and closure handling.
> Prove stability of completed outcomes under additional fuel.
> ClosedWithoutCoreAnchor must certify that no B1–B3 or C anchor was missed on the curve. It must not be called fully anchor-free or residual in the complete M7 sense: D/E anchors remain outside this milestone.
>
> 6. Prove soundness against actual crossing history.
>
> For an odd return of a block-aligned start, a realising refined record, correct oracles and a starting curve K distinct from Γ_i, prove every FoundCoreAnchor value equals K’s actual crossing parity.
> Use the completed anchor soundness and history bridge. Derive every needed incidence and change of representation or time; do not assume the desired label.
> Connect successful tracing to the existing decision formulas:
>
> * Node (7′): p′ = the returned value, with the corresponding exchange criterion.
> * Node (11′): π′ = 1 + the returned value.
>
> Derive K ≠ Γ_i from the existing decision-domain hypotheses in these applications. Existing semantic role-incidence premises may remain explicit; do not claim this milestone computes the full causal M6 schedule.
>
> 7. Preserve scope and verify.
>
> Keep this to one-curve tracing with B1–B3/C. Defer D/E anchors, reflection, curve caches, residual-bit scheduling, the twin theorem and the complete M6/M7 transducer. Infer no parity elimination, closure or necessity on R.
> Use the current toolchain and standard library. Preserve existing definitions and theorem statements through new modules and bridge lemmas.
> No sorry, admit, project-specific unproved axioms, native_decide or equivalent proof bypasses.
> Use genuinely fresh evidence. Protect docs/stored_arcs_evidence alongside every earlier archive, including aliases and descendants. Rehearse refusals on scratch copies only. Run required builds, preservation checks, statement probes and kernel dependency audits. Use scratch copies for checks that regenerate preserved evidence.
> No empirical execution is authorised: no trajectory evaluation, simulation, validator, preflight, replay, witness generation, benchmark, binary dump read, statistic recomputation or token use. Generic Lean proofs, compilation and scratch path checks are authorised. Do not begin trajectory dilation or Addendum 4.
> Deliver exact definitions and theorem signatures, an information-dependency account, operational stopping and query semantics, actual-history correspondence, verification evidence and remaining gaps. State the role of classical stored-membership decisions; distinguish the proved operational model from an extracted executable implementation.
> Commit only explicit authorised Lean paths, without amending or pushing. Finish with the commit hash, termination/coverage/soundness results, verification results and remaining gaps. Preserve compiling partial results if blocked and report the precise obstruction without silently strengthening assumptions. Stop there.
