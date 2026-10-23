# Instruction — M6 node (8): finite recovery of F_{i+3} and the canonical singly passed exchange sites (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 13:05 BST, from the clock) in the Claude Code session on branch `lean/m6-node7-decision-contexts-2026-10-23` (head ab9d466, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD ab9d466b8d71f636de71d454559a0676671b1c5a, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node8-exchange-sites-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> ab9d466b8d71f636de71d454559a0676671b1c5a.
>
> Complete a bounded Lean milestone for M6 node (8): finite recovery of F_{i+3} and the canonical singly passed exchange sites, consuming the reviewed node-(7) result.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Preserve unrelated pre-existing material.
>
> 1. Carry forward the documentation cleanup.
>
> The node-(7) proofs passed review. Correct these current docstrings without changing existing definitions or theorem statements:
>
> - Gamma3Coverage: replace the remaining “exactly when the prefix reconstruction is closed” with “when the prefix reconstruction is closed”; no converse is proved.
> - Node7Parity: replace the nonexistent knownParity3_none_iff_context reference with the actual relevant results, distinguishing knownParity3_none_of_context from knownParity3_or_context.
> - Node7Pipeline: replace the nonexistent node7Run_det reference with the appropriate existing theorem.
>
> Record these corrections in the new report. Preserve historical instructions and evidence archives.
>
> 2. Define the finite node-(8) construction.
>
> Consume the captured replay and parity function of the processed Node7Result. Operational definitions must not take actual history, σ₀, a return index, semantic tilings, target exchange sets or correctness certificates as inputs.
>
> Use the registered exchange rule with curve membership explicit:
>
>   exchanged(x) iff count3(x) = 2
>                 or (count3(x) = 1 and parity3(x) = 1).
>
> A doubly passed cell is exchanged independently of a parity lookup. A cell outside the captured curve is not exchanged.
>
> Missing parity at a singly passed cell must remain unresolved. Do not interpret none as even, false or “not exchanged”.
>
> Produce finite exchange-cell data and finite unresolved-cell data with membership, provenance and duplicate-freedom results. Make unsupported counts or malformed input branches explicit rather than silently treating them as genuine curve data.
>
> Define a finite readiness check sufficient to certify that every singly passed curve cell has a parity value. Expose incomplete outcomes when that check fails. Distinguish processing a node-(7) result from having complete parity data.
>
> 3. Prepare canonical sites, without tracing fossils.
>
> For each singly passed exchanged cell, select the deterministic other-arc entry representative from its recorded Γ_{i+3} role entry, reusing otherEntry and the reviewed orientation results.
>
> Prove:
> - exact membership and provenance;
> - one site per cell and no duplicate sites;
> - entry orientation;
> - no doubly passed cell is a site;
> - the representative lies on the other arc and off Γ_{i+3} at an actual return.
>
> These are T_{i+3} arcs, before lap i+3. Do not switch the captured tiles by F_{i+3} when selecting them.
>
> Preparing these site inputs is authorised. Following their curves or beginning node (9) is deferred.
>
> 4. Connect the construction to the actual node-(7) result.
>
> Propagate failed node-(7) preparations without invoking further work. Retain the source result, including captured geometry, receipts, cache and events, for later integration.
>
> Prove the relationship between the parity function actually carried by a processed node7Run output and the assembledParity3 expression in the existing theorems. Establish correspondence for the consumed result, not only for a separately reconstructed helper expression.
>
> Using the existing correctness results, prove soundness of every resolved exchange decision and every returned site without assuming adequate trace budgets.
>
> Using the existing conditional-completeness results and their precise adequate-budget premise, prove:
> - the finite readiness check succeeds;
> - the completed exchange collection equals Exchanged (lapIter (i+3) σ₀) on every cell, including outside Γ_{i+3};
> - canonical sites are sound and complete for SiteAt σ₀ (i+3), with uniqueness by cell.
>
> Derive these results from node (7). Do not assume the desired exchange-set equality, site coverage or parity completeness in the final pipeline theorem.
>
> Restate the necessary correspondence at the actual walker return through the established return-time bridge.
>
> Separate the elementary exchange-rule assumptions from the stronger hypotheses inherited from node (7): realisation, block alignment and propagated H1, presentation, correct oracles, completed companion fold, odd return, reflection invariance, representative-label correctness and adequate budgets. Retain each only where used.
>
> 5. Preserve footprint accounting and prove determinism.
>
> Node (8) must be a pure transformation of captured data: no oracle, new parity request, tracing or schedule construction.
>
> Preserve both existing accounting phases explicitly:
> - node7PrepFootprint for schedule preparation;
> - node7Executed for node (6) plus the completed parity fold.
>
> The node7Executed_length theorem does not include preparation costs. Do not present it as a total bound. If a combined accounting API is useful, include preparation explicitly and distinguish dummy bookkeeping inputs from external residual answers.
>
> Prove that node (8) adds no queries or residual-input events on any branch and retains all previously captured accounting.
>
> Derive footprint determinism from the reviewed node-(7) determinism, including its preparation premise and explicit index/vector transport. Do not infer complete parity from the processed constructor.
>
> 6. Verify and preserve.
>
> Before any verification write, protect
> docs/m6_node7_decision_contexts_evidence
> alongside every earlier archive. Preserve all twenty-five existing parity evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required Lean builds, statement probes, kernel audit and preservation checks. Preserve all 2,071 existing named signatures and all 4,200 existing kernel dependency records exactly.
>
> Rehearse destination refusals only in scratch replicas. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Report failures and reruns honestly.
>
> Write a concise correspondence report covering operational inputs, incomplete branches, finite readiness, exchange and site specifications, exact times, actual-history assumptions, footprints and remaining gaps.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
>
> No validation, simulation, trajectory replay, empirical witnesses, binary-dump inspection, statistic recomputation, benchmarks, trajectory extension or token creation. Generic Lean proofs and verification builds are authorised.
>
> Stop after node (8) and canonical site preparation. Do not begin fossil tracing, nodes (9)–(11), automatic trace-budget generation, executable extraction, the complete transducer, new residual-elimination claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits or push.
