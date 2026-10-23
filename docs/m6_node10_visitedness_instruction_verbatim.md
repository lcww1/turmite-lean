# Instruction — M6 node (10): finite recovery of N′, the visitedness at T_{i+2} on dom(N_{i+2}) (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 14:45 BST, from the clock) in the Claude Code session on branch `lean/m6-node9-fossil-tracing-2026-10-23` (head ca3122c, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD ca3122c20716af1cf9ab19e41dd542e5e212f5f3, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node10-visitedness-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> ca3122c20716af1cf9ab19e41dd542e5e212f5f3.
>
> Complete a bounded Lean milestone for M6 node (10): finite recovery of N′, the visitedness at T_{i+2} on dom(N_{i+2}), consuming the reviewed node-(9) output.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Preserve unrelated pre-existing material.
>
> 1. Carry forward the documentation correction.
>
> The node-(9) proofs passed review. In FossilTracing.lean, correct the normalise3Q docstring’s “looked-up T_{i+2} tile” to “looked-up T_{i+3} tile”.
>
> This is text only. Preserve existing definitions, theorem statements, historical instructions and evidence archives. Record the correction in the new report.
>
> 2. Establish the readiness gate and payload provenance.
>
> Consume the output actually produced by node9Run, retaining its upstream source, geometry, receipts, cache and accounting.
>
> Before constructing the complete target domain, require:
> - the traced branch of node (9), rather than skipped;
> - all of its fossil receipts closed;
> - the retained payload needed to obtain the reconstructed Γ_{i+2} and captured Γ_{i+3} replay.
>
> A skipped output has an empty receipt list, so AllClosed holds vacuously there. It must not be interpreted as a complete empty fossil collection.
>
> Keep skipped, incomplete and malformed payload branches explicit, with no new visitedness queries. Do not silently replace missing geometry by an empty collection.
>
> Derive the provenance of the payload in the actual-history theorems. Constructor tags alone do not certify arbitrary captured data.
>
> Operational definitions must not take σ₀, return indices, actual history, target states, semantic domains or correctness certificates as inputs.
>
> 3. Construct the exact finite target domain.
>
> From captured data, construct a duplicate-free finite carrier for
>
>   cells(Γ_{i+2}) ∪ cells(Γ_{i+3}) ∪ cells(Φ_{i+2}),
>
> and extend it by all four lattice neighbours to obtain dom(N_{i+2}).
>
> Use the reconstructed prefix, captured replay and completed fossil arcs. Do not construct a placeholder S_{i+2} record with invented parity fields merely to obtain its domain.
>
> Prove finite membership specifications, provenance, duplicate-freedom and complete neighbour coverage. Resolve explicitly any reversal of neighbour directions needed to match the existing NDomain definition.
>
> Under the established actual-history and completeness hypotheses, prove equality with NDomain σ₀ (i+2), using the existing K2 characterisation where appropriate. Do not assume the desired domain equality.
>
> The boundary must include neighbours outside the captured geometry carrier or original material.
>
> 4. Implement the instrumented visitedness recovery.
>
> The values describe T_{i+2}, although their domain includes Γ_{i+3} and fossils represented using T_{i+3} geometry.
>
> Use the registered identity
>
>   V_{i+2} = V_i ∪ cells(Γ_i) ∪ cells(Γ_{i+1}).
>
> For each target-domain cell:
> - on the record’s Γ_i or Γ_{i+1} cells, return true without a query;
> - otherwise, inside the ORIGINAL R.erase.NDom, return the stored N value;
> - otherwise, ask the restricted T_i visitedness oracle.
>
> Reuse the existing visitedness lookup machinery where suitable, preserving the forced-visited branch and instrumenting the questions explicitly.
>
> Do not mark Γ_{i+2}, Γ_{i+3} or fossil cells visited merely because they belong to the target domain. Do not use V_{i+3}.
>
> Every fresh answer remains a T_i visitedness answer. Prove how the lap identity turns it into the required T_{i+2} value.
>
> No rotor query, parity query, new residual input, blank inference or new tracing is needed. The oracle’s authorised domain remains outside the ORIGINAL R.erase.NDom.
>
> 5. Produce a finite table with exact accounting.
>
> Process the duplicate-free target-domain list and retain a finite visitedness table with unique keys, exact domain coverage and ordered query accounting.
>
> Prove:
> - lookup and table projection laws;
> - true and false are both ordinary visitedness values;
> - no query on stored or forced-visited cells;
> - every emitted question is a visitedness question outside the original N domain;
> - no table entry or query outside the target domain;
> - finite termination without a new fuel parameter;
> - an event bound from the finite domain size.
>
> If proving at most one new query per cell, scope that claim to this table construction. Do not claim global query uniqueness or measured savings across earlier stages.
>
> Derive the public transcript from the branch and table actually produced. Failure branches add no events and retain all upstream accounting.
>
> Extend node9Chronological in chronological order. Preserve the distinction between dummy preparation inputs and external residual answers. Node (10) introduces neither kind of parity input.
>
> 6. Prove actual-history correctness and determinism.
>
> Derive the two-lap visitedness identity from the existing lap iteration and return-time bridge.
>
> Prove that every table entry equals
>
>   (W σ₀ (returnTime … (i+2))).visited
>
> at its cell, and that the completed table covers exactly NDomain σ₀ (i+2). Claim no full-field visitedness recovery.
>
> Separate:
> - local visitedness-update correctness;
> - correctness of the finite target domain;
> - readiness and completion of the upstream pipeline.
>
> Retain odd return, reflection invariance, residual-label correctness and budget hypotheses where inherited through upstream completeness. Do not impose them on elementary local visitedness lemmas unless used.
>
> Prove conditional completion from the established upstream hypotheses and closed fossil receipts. Node (10) requires no additional trace budget.
>
> For footprint determinism, first derive equal node-(9) outputs and hence equal ordered target-domain lists. Then derive equal table entries and transcripts from agreement on the new recorded visitedness answers.
>
> Preserve all preparation and completed-fold agreement premises and dependent-index transport. If proving equality of complete chronological transcripts, derive the required preparation-phase equality explicitly; node9_det does not itself state that conclusion.
>
> 7. Verify, preserve and report.
>
> Before any verification write, protect
> docs/m6_node9_fossil_tracing_evidence
> alongside every earlier archive. Preserve all twenty-seven existing parity evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required Lean builds, statement probes, kernel audit and preservation checks. Preserve all 2,324 existing named signatures and all 4,640 existing kernel dependency records exactly.
>
> Rehearse destination refusals only in scratch replicas. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Report failures, source changes and reruns honestly.
>
> Write a concise correspondence report covering readiness gates, payload provenance, exact domain and neighbour coverage, value timestamps, query domains, finite table coverage, footprints, assumptions by theorem and remaining gaps.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
>
> No validation, simulation, replay on trajectory data, empirical witnesses, binary-dump inspection, statistic recomputation, benchmarks, trajectory extension or token creation. Generic Lean proofs and verification builds are authorised.
>
> Stop after node (10). Do not begin node (11), target-parity recovery, automatic trace-budget generation, executable extraction, the complete transducer, new residual-elimination claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits or push.
