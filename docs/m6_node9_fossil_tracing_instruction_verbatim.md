# Instruction — M6 node (9): geometry-only tracing and finite reconstruction of the lap-(i+3) fossils Φ_{i+2} (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 13:52 BST, from the clock) in the Claude Code session on branch `lean/m6-node8-exchange-sites-2026-10-23` (head f7e83a7, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD f7e83a7a797387ffed074452f5d34d2f332d1fec, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node9-fossil-tracing-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> f7e83a7a797387ffed074452f5d34d2f332d1fec.
>
> Complete a bounded Lean milestone for M6 node (9): geometry-only tracing and finite reconstruction of the lap-(i+3) fossils Φ_{i+2}, starting from the canonical sites produced by the reviewed node-(8) pipeline.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Preserve unrelated pre-existing material.
>
> 1. Consume the authentic upstream output.
>
> Build on Node8Exchange and Node8Pipeline. The public composition must consume the output actually produced by node8 (node7Run …), retaining its captured geometry, receipts, cache and accounting.
>
> Only a complete upstream result may begin fossil tracing. Propagate failed, malformed and incomplete branches without new queries. A constructor tag alone does not certify that an arbitrary payload is genuine: derive the payload’s provenance in the actual-history theorems.
>
> Use exactly the returned canonical site list, with budgets supplied by position. Prove list, site, budget and receipt alignment, including the empty family. Do not replace the sites by semantically chosen witnesses.
>
> Operational definitions must not take σ₀, return indices, history, semantic tilings, target fossil sets or correctness certificates as inputs.
>
> 2. Construct the instrumented T_{i+3} geometry lookup.
>
> The fossils are curves of the T_{i+3} tiling, before lap i+3.
>
> Recover their geometry from:
> - the original stored record on R.Material;
> - the captured T_{i+2} Γ_{i+2}/A_{i+2} bundle from the reviewed node-(5)/(6) execution;
> - the restricted T_i rotor oracle outside the ORIGINAL R.Material.
>
> Reconcile T_{i+2} tiles to T_{i+3} by switching on F_{i+2}, derived from the reviewed prefix. Do not switch on F_{i+3}: that would produce the wrong time.
>
> Reuse the captured bundle at its cells instead of querying those cells again. State deterministic lookup precedence for arbitrary captured data; derive compatibility and correct timestamps for genuine pipeline data.
>
> Prove:
> - exact lookup projection and branch equations;
> - no query where the stored or captured geometry supplies the tile;
> - every new question is a rotor question outside the original material;
> - every external answer refers to T_i;
> - the returned tile is the actual T_{i+3} tile under the appropriate realisation, geometry and oracle hypotheses;
> - finite-footprint determinism and a local event bound.
>
> Derive the needed untouchedness outside the old material. Captured geometry does not enlarge the oracle’s authorised domain.
>
> No new visitedness or parity queries, blank shortcuts, axis shortcuts or residual inputs are needed for this geometry stage.
>
> 3. Trace one complete fossil curve with explicit exhaustion.
>
> Reuse the reviewed tracing machinery and types where suitable, adding an instrumented T_{i+3} tracer without changing existing definitions or theorem statements.
>
> Each recorded visit must retain the directed state and the tile used for both its arc and its advance. Do not reread geometry to manufacture the saved arc.
>
> Closure is the first positive return to the initial directed state. A repeated cell, an anchor, or a visit through the cell’s other arc does not close the trace. Do not record the closing arrival twice.
>
> Keep fuel exhaustion explicit. Do not record or query an unprocessed exhausted terminal state. Canonical starts are entry half-edges; prove that they require no normalisation query.
>
> Prove path and captured-tile provenance, entry orientation, exact transcript accounting, fuel bounds, stability after closure and finite-footprint determinism.
>
> Under a sufficient supplied budget, prove closure and equality with the first directed period of the actual T_{i+3} component. Do not use actual periods or history inside operational definitions.
>
> 4. Fold over every canonical site and reconstruct Φ_{i+2}.
>
> Trace the entire supplied site list with its position-indexed budgets and retain every receipt and query, including exhausted receipts.
>
> Several sites may lie on one fossil curve. Do not assume sites and components correspond one to one. Keep event counts distinct from distinct queried cells or components.
>
> Provide:
> - all recorded arcs, with their partial soundness guarantee;
> - completed-curve arcs from closed receipts;
> - duplicate removal with membership preserved;
> - compatibility of captured tiles on overlapping genuine traces;
> - an explicit AllClosed-style completeness condition.
>
> Under the inherited upstream soundness hypotheses, prove every recorded arc lies on a lap-(i+3) companion.
>
> With complete upstream sites and all node-(9) traces closed, prove the aggregate is exactly
>
>   arcsOf (tiling (lapIter (i+3) σ₀))
>          (OnCompanion (lapIter (i+3) σ₀)).
>
> This is Φ_{i+2}. Prove both directions, including coverage from arbitrary site half-edges through their canonical entry representative.
>
> Connect the result to the actual walker return. Do not claim exhausted or incomplete aggregates are the complete fossil collection.
>
> 5. Prove finite conditional completion.
>
> Use the existing finiteness of every component at actual returns to prove existence of sufficient budgets for the finite site family.
>
> Keep this distinct from an algorithm for generating budgets or a bound derived from the stored material. Automatic budget generation remains deferred.
>
> Separate hypotheses for:
> - local T_{i+3} geometry correctness;
> - soundness of the selected sites;
> - completeness of the upstream site list;
> - completion of the new fossil traces.
>
> Do not impose oddness, reflection invariance, visitedness correctness or residual-label correctness on local geometry lemmas unless their proofs use them. Retain them where inherited from node (7)’s site-selection correctness.
>
> 6. Preserve branch-faithful accounting and determinism.
>
> Derive the new transcript from the receipts actually produced. Skipped tracing contributes no new events; exhausted traces retain every query already made.
>
> Keep upstream accounting phases explicit. node7TotalFootprint is an accounting concatenation, not chronological order. If exposing a chronological transcript, place node-(6) queries before schedule preparation, then the completed parity fold, then node-(9) queries. Distinguish dummy preparation inputs from external residual answers.
>
> Prove lawful access and bounds for the new queries and the composed accounting.
>
> For determinism, first derive equal upstream outputs using the reviewed node-(8) hypotheses, including preparation-footprint agreement and explicit index/vector transport. Then derive equal site lists and transport node-(9) budgets before proving equal lookups, receipts, aggregates, outcomes and transcripts.
>
> Do not add global memoisation, operational mirror caching or query-saving claims in this milestone.
>
> 7. Verify, preserve and report.
>
> Before any verification write, protect
> docs/m6_node8_exchange_sites_evidence
> alongside every earlier archive. Preserve all twenty-six existing parity evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required Lean builds, statement probes, kernel audit and preservation checks. Preserve all 2,151 existing named signatures and all 4,382 existing kernel dependency records exactly.
>
> Rehearse destination refusals only in scratch replicas. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Report source changes, failures and reruns honestly.
>
> Write a concise correspondence report covering payload provenance, geometry timestamps, query domains, directed closure, budgets, partial versus complete coverage, footprints, assumptions by theorem and remaining gaps.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
>
> No validation, simulation, replay on trajectory data, empirical witnesses, binary-dump inspection, statistic recomputation, benchmarks, trajectory extension or token creation. Generic Lean proofs and verification builds are authorised.
>
> Stop after node (9). Do not begin nodes (10)–(11), automatic trace-budget generation, executable extraction, the complete transducer, new residual-elimination claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits or push.
