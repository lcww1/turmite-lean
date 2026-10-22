# Instruction — M6 node (5): bounded companion tracing from the reconstructed lap-(i+2) sites (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 00:11 BST, from the clock) in the Claude Code session on branch `lean/m6-prefix-reconstruction-2026-10-22` (head e226d2b, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD e226d2b4c8395596554d50dd240b7a38fa283d8b, the tree clean apart from the author's pre-existing untracked material) and the dedicated branch `lean/m6-node5-companion-tracing-2026-10-23` was created immediately before this record.

> Continue in `/Users/liamwelsh/Claude/turmite-lean` from reviewed commit `e226d2b4c8395596554d50dd240b7a38fa283d8b`.
> Begin the next Lean milestone: M6 node (5)—bounded companion tracing from the reconstructed lap-(i+2) sites, with restricted geometry queries, finite-fold coverage and actual-history soundness.
> Confirm the baseline and working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Read the applicable repository instructions and relevant correspondence reports.
>
> 1. Correct the preceding report first.
>
> Correct `docs/m6_prefix_reconstruction_report.md`:
>
> * Its assumption table and final gap discussion must acknowledge that parity recovery uses `recoverParity2_correct`, which invokes `stageH1` at laps i and i+1. `BlockAligned` supplies those propagated facts as well as finiteness and the actual-return bridge.
> * Restrict the suggested finite-origin weakening to the geometric reconstruction results for which that weakening is justified. Do not extend it to parity-dependent outputs without the necessary replacement hypotheses.
> * Correct the verification count to 63 compiled Parity modules and 65 scanned sources, including the two verification scripts.
>
> Record a concise review correction. Preserve the existing Lean definitions, theorem statements, instruction record and evidence archive.
>
> 2. Define the instrumented T_{i+2} geometry lookup.
>
> Reuse the existing `StoredArcState.rotorLookup2` and its correctness results.
> On the old material, geometry comes from the stored record with the F0/F1 reconciliation. Outside the old material, the only permitted external input is the existing restricted T_i rotor oracle:
> `{c : Cell // ¬ R.Material c} → Rotor`.
> Define an instrumented lookup with exact projection, lawful-domain and finite-footprint determinism theorems. Reuse `Query` where suitable and prove every emitted query is a rotor query outside the old material.
> State the timestamps precisely: external answers concern T_i; the resulting tiles concern T_{i+2}. Derive their correspondence using the existing untouchedness results.
> Do not introduce visitedness or parity oracle inputs. Do not use blank, axis or mirror shortcuts.
>
> 3. Trace whole companion curves.
>
> Define a bounded geometry-only traversal from an entry half-edge. It must follow the T_{i+2} tile mate and crossing until a positive return to the initial directed state, or explicit exhaustion.
> The reconstructed sites already supply entry representatives. Account explicitly for any normalisation if the generic API accepts other starts.
> Closure compares directed states, not cells. A later visit to the same cell through its other arc must continue. Do not stop at a parity anchor or an incidental repeated cell.
> Share each local tile lookup between arc construction and the advance. Retain enough recorded geometry to build the companion’s stored arcs without an unrecorded oracle reread.
> Prove the case equations, exact path and step invariants, entry status, recorded-geometry provenance, fuel accounting, stability of completed outcomes under larger fuel, and query bounds. Distinguish query events from distinct queried cells.
> An exhausted prefix must remain explicitly partial.
>
> 4. Fold over the complete reconstructed site list.
>
> Generate the site list from the reviewed prefix construction. Do not accept an arbitrary subset as the complete node-(5) input.
> A failed or exhausted prefix reconstruction must propagate as a failure; its partial site list must not be consumed as complete.
> Supply budgets with exact alignment to all site positions—for example, a function indexed by `Fin sites.length`. Avoid truncating a zip or silently omitting sites.
> Add a standalone theorem that the actual reconstructed site list has no duplicate entries or repeated site cells, using the count-one filter and the existing path results.
> Keep a receipt for each site, its budget, starting representative, outcome, recorded geometry and transcript. Prove alignment and ordered transcript concatenation.
> Several attachment sites may lie on the same companion. Preserve that possibility. No one-to-one correspondence between sites and components may be assumed.
> Construct the aggregate companion arcs from completed receipts. If deduplicating, prove membership preservation and the relevant uniqueness property. Prove recorded tiles at overlapping cells agree.
>
> 5. Prove component and aggregate coverage.
>
> At an actual return, prove a completed site trace records exactly one directed period of that site’s T_{i+2} component, with complete entry and tile-arc coverage and no premature repetition.
> Use the reviewed site soundness and completeness results to prove:
>
> * every recorded companion arc belongs to `OnCompanion (lapIter (i+2) σ₀)`;
> * when all site traces complete, the aggregate arcs are exactly the registered arcs of all lap-(i+2) attached companions;
> * multiple sites on one component do not invalidate aggregate coverage;
> * partial outputs have only their stated soundness guarantee and are never presented as a complete companion collection.
>
> Prove these results against the actual walker state through the existing return bridge.
>
> 6. Keep termination assumptions and determinism explicit.
>
> Each actual component is finite by the existing finite-rotor-support results. Prove adequate supplied budgets yield completion, and prove that sufficient budgets exist for the finite site family.
> Do not turn this existence theorem into an automatic budget-selection claim. In particular, do not assume a bound on fresh companion lengths from the size of the stored prefix.
> For arbitrary oracle functions, prove per-trace and whole-fold finite-footprint determinism: agreement on the first execution’s recorded rotor answers determines its complete receipts, paths, recorded tiles, aggregate output and transcript.
> Derive equality through successive fold steps. Account for every geometry answer used to construct output arcs.
> Keep operational determinism separate from semantic oracle correctness. Across actual returns, agreement must include the relevant fresh geometry; the stored record alone is not claimed to determine node (5).
> List assumptions by theorem. Preserve the propagated H1 dependencies inherited through site construction. Do not add oddness or reflection invariance where the proof does not use them.
>
> 7. Preserve scope and verify.
>
> Keep all existing definitions and theorem statements unchanged. Add small modules and reuse generic traversal or list helpers where appropriate.
> Defer Γ_{i+3}, nodes (7)–(11), automatic decision-context generation, operational mirror caching, executable extraction and the complete transducer. A confinement corollary preparing the next origin-curve reconstruction is acceptable; do not implement that reconstruction in this milestone.
> Before any verification write, protect `docs/m6_prefix_reconstruction_evidence` alongside every earlier archive. Preserve all twenty-one existing parity evidence archives byte for byte. Use a fresh, previously absent evidence destination.
> Rehearse destination refusals only in scratch replicas. Run required Lean builds, statement probes, kernel-axiom audit and preservation checks. Run verification that regenerates historical root outputs in a scratch copy and compare them byte for byte. Report compiled-module and scanned-source counts separately.
> Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
> Do not execute validation, simulations, replay, witness generation, benchmarks, binary-dump inspection, statistic recomputation, trajectory extensions or token creation. Do not start Addendum 4.
> Write a correspondence report covering the exact APIs, query domains and timestamps, closure and budget conventions, site alignment, component coverage, actual-history assumptions, verification evidence and remaining gaps.
> Commit only explicit authorised paths. Do not amend earlier commits or push. If a substantive obstruction appears, preserve a compiling partial result and report it without silently strengthening the assumptions.
