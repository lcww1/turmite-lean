# Instruction — M6 target-state assembly: S_{i+2} and its RealisesArcs correspondence (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 16:30 BST, from the clock) in the Claude Code session on branch `lean/m6-node11-target-parity-2026-10-23` (head 6597b4e, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD 6597b4e0e4788d9189afc1c3783c71d4dc2598f8, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-target-state-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> 6597b4e0e4788d9189afc1c3783c71d4dc2598f8.
>
> Complete a bounded Lean milestone: assemble the recovered M6 target state
> S_{i+2} and prove its RealisesArcs correspondence.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch,
> and record this commission verbatim with the clock time before
> implementation. Preserve unrelated pre-existing material.
>
> First correct the documentation-only reference in Node11Pipeline’s
> header: node11Prepare_notReady must read node11Prepare_notReady_of.
> No existing definition or theorem statement should change.
>
> 1. Consume the captured pipeline output.
>
> Build on Node11Pipeline and the retained chain of node-(10), node-(9),
> node-(8) and node-(7) outputs.
>
> Assemble from the data actually produced: captured node-(5) companion
> receipts, Γ_{i+3} replay, exchange data, fossil receipts, visitedness table,
> and node-(11) parity output.
>
> Do not rerun tracing, folds, schedule preparation or oracle lookups to
> obtain replacement data. Pure reconstruction from the original record
> and presentation may reuse the reviewed prefix functions.
>
> Operational assembly must take no start σ₀, return index, actual history,
> semantic tiling, target state or semantic correctness certificate.
>
> Retain the source output and accounting on every branch. Derive payload
> provenance for the public composition consuming node11RunOf; arbitrary
> constructor payloads are not automatically authentic.
>
> 2. Package the exact target fields and timestamps.
>
> The assembled StoredArcState must have:
>
> - arcs0: Γ_{i+2} arcs in T_{i+2};
> - c0: Γ_{i+2} pass counts;
> - F0: F_{i+2};
> - arcsAtt: A_{i+2} arcs in T_{i+2};
> - arcs1: Γ_{i+3} arcs in T_{i+3};
> - c1: Γ_{i+3} pass counts;
> - F1: F_{i+3};
> - arcsFos: Φ_{i+2} arcs in T_{i+3};
> - N: visitedness at T_{i+2}, on the target record’s own N domain;
> - π: symbol parity at T_{i+2}, on the target record’s own Π domain.
>
> Reuse the registered cell/corner arc representation. Do not switch
> captured arcs again or erase their pairing information.
>
> Provide an explicit finite payload for the recovered collections and
> restricted fields, with a precise interpretation as StoredArcState.
> Do not attach a rotor field, history or external curve labels to that
> stored state.
>
> Counts and exchange membership must be correct on every cell, including
> cells outside the corresponding origin curve.
>
> 3. Derive domains before supplying dependent fields.
>
> Compute Π, K2 and dom(N) from the assembled geometry.
>
> Prove their correspondence with piDomainList, nDomainList and the domains
> of the captured parity and visitedness data. Derive these equalities
> from the constructed fields rather than assuming them.
>
> Keep keys, values and provenance explicit. Prove lookup coverage and
> uniqueness where required.
>
> Construct the dependent N and π fields only from proved availability on
> their own derived domains. Missing entries must not become false, zero
> or an invented parity. Do not fill fields from actual history.
>
> Avoid constructing a placeholder target record with guessed partial
> fields merely to define its domains.
>
> 4. Make readiness operational and explicit.
>
> Propagate upstream failures and missing payloads.
>
> A processed node-(11) constructor does not imply parity completeness.
> Check availability on the full target Π domain, using the carried parity
> output. Likewise establish coverage of the target visitedness domain.
>
> Keep incomplete results explicit, with their captured source and
> unresolved data. An empty receipt list from a skipped branch must never
> be interpreted as a completed empty fossil collection.
>
> Distinguish malformed payloads from ordinary incompleteness as needed.
> Prove branch laws for arbitrary inputs, then prove readiness and
> provenance for the authentic public composition.
>
> 5. Prove full target-state correspondence.
>
> Under the precise inherited hypotheses, prove that successful assembly
> produces R′ satisfying:
>
>     RealisesArcs R′ σ₀ (i + 2).
>
> Derive every field of this relation from the reviewed component results.
> Do not assume target realisation, target-domain equality, exchange
> correctness, context validity or field coverage.
>
> Retain explicitly:
> - RealisesArcs of the original record;
> - BlockAligned and its propagated H1 consequences;
> - PresentsOld;
> - odd return index and reflection invariance where inherited;
> - correctness of the original restricted T_i rotor and visitedness
>   oracles;
> - AllClosed of the node-(5) and node-(9) executions;
> - adequate node-(7) and node-(11) parity budgets;
> - separate CompCorrect premises for the two schedules.
>
> Separate successful-output soundness from sufficient conditions for
> completion. State exactly which budget assumptions each theorem needs.
>
> Restate the target partial fields against the actual walker state at
> T_{i+2} through the established return-time theorems. Keep the target’s
> second-lap fields explicitly at T_{i+3}.
>
> 6. Preserve accounting and prove determinism.
>
> Assembly adds no query or external input on any branch.
>
> Carry the existing chronological accounting through unchanged, including
> both schedule preparations and both completed parity folds. Preserve
> all questions made before an incomplete result.
>
> Derive lawful access and bounds from node11Chronological. Do not
> reconstruct accounting by performing fresh oracle work.
>
> Prove output, readiness and interpreted-state determinism as consequences
> of the reviewed node11_det and pure assembly, retaining its footprint
> agreements and explicit dependent-index transports.
>
> Keep the two parity stages’ separate empty-cache interfaces and vectors.
> The node-(11) task list may depend on upstream residual answers. Make no
> claim of a joint answer-independent schedule, global residual sharing,
> cross-stage query savings or automatic iteration.
>
> 7. Verify, preserve and report.
>
> Before any verification write, protect
> docs/m6_node11_target_parity_evidence
> alongside all earlier archives. Preserve all twenty-nine existing parity
> evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required
> builds, statement probes, kernel audit and preservation checks. Preserve
> all 2,581 existing named signatures and all 5,059 existing kernel
> dependency records exactly.
>
> Rehearse destination refusals only in scratch replicas. Run root
> verification in a scratch copy and compare regenerated outputs byte for
> byte. Report failures, changes and reruns honestly.
>
> Write a concise correspondence report covering field sources,
> timestamps, derived domains, completion gates, full RealisesArcs
> correspondence, accounting, assumptions by theorem and remaining gaps.
> Clearly distinguish this conditional assembly from a completed
> transducer or an unconditional dynamical theorem.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
> metadata, caches and generated files. Preserve every frozen M6 document,
> plan, tool, run output, transcript and hash list.
>
> No validation, simulation, trajectory replay, empirical witnesses,
> binary-dump inspection, statistic recomputation, benchmarks, trajectory
> extension or token creation. Generic Lean proofs and verification builds
> are authorised.
>
> Stop after conditional target-state assembly. Do not begin joint
> cross-stage cache/vector integration, automatic trace budgets,
> executable extraction, the complete transducer, new residual-elimination
> claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits
> or push.
