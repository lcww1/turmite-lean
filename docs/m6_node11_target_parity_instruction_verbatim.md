# Instruction — M6 node (11): automatic decision-context generation and conditional recovery of π′ = σ_{i+2} mod 2 on Π_{i+2} (verbatim)

Received 2026-10-23 (recorded at 2026-10-23 15:31 BST, from the clock) in the Claude Code session on branch `lean/m6-node10-visitedness-2026-10-23` (head 7548b0c, not pushed). Recorded verbatim before any work began; the baseline and the working tree were confirmed (HEAD 7548b0c3a892af79063b32323708cab579f006af, the tree clean apart from the author's pre-existing untracked material, listed unfiltered) and the dedicated branch `lean/m6-node11-target-parity-2026-10-23` was created immediately before this record.

> Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
> 7548b0c3a892af79063b32323708cab579f006af.
>
> Complete a bounded Lean milestone for M6 node (11): automatic decision-context generation and conditional recovery of π′ = σ_{i+2} mod 2 on Π_{i+2}, consuming the reviewed node-(10) output.
>
> Confirm HEAD and the unfiltered working tree, create a dedicated branch, and record this commission verbatim with the clock time before implementation. Preserve unrelated pre-existing material.
>
> 1. Consume the authentic upstream output.
>
> Build on Node10Pipeline and its retained replay and fossil receipts.
>
> Process only the successful table branch with its ready preparation. Propagate not-ready or missing-payload branches without new work. A constructor tag alone does not certify arbitrary captured data: derive payload provenance for the public composition consuming node10Run.
>
> Retain the complete upstream output, including geometry, receipts, caches, visitedness table and accounting.
>
> Operational definitions must not take σ₀, return indices, actual history, semantic tilings, target parities or correctness certificates as inputs.
>
> 2. Construct the exact finite target parity domain.
>
> From captured data, construct a duplicate-free list for
>
>   Π_{i+2} =
>     cells(Φ_{i+2}) \ (cells(Γ_{i+2}) ∪ cells(Γ_{i+3})).
>
> Use completed fossil arcs, the reconstructed prefix and the retained replay. Prove exact membership, provenance and duplicate-freedom.
>
> Under the established upstream hypotheses, prove equality with PiDomain σ₀ (i+2). Do not obtain the domain by constructing a placeholder target record with invented parity fields.
>
> The claimed output domain is Π_{i+2} only. Even a parity already recoverable from the old record must not be returned outside that domain.
>
> 3. Generate the unknown node-(11) contexts.
>
> Known cells are those in the ORIGINAL record’s K2 domain. For the remaining target-domain cells, generate one DecisionContext of kind node11 per cell.
>
> Select the role arc deterministically from captured fossil visits in closed receipts, using a specified first-occurrence rule or another explicit finite rule. Choose its other entry representative using the reviewed orientation machinery.
>
> Unlike node (7), a fossil cell need not have a unique recorded occurrence or a unique fossil arc. Multiple receipts may overlap, and both arcs at a cell may be fossil arcs. Do not import the count-one argument from Γ_{i+3}.
>
> Prove:
> - selected-role provenance;
> - exact membership and one context per unknown cell;
> - entry starts and complete coverage;
> - every generated context is ValidContext;
> - the selected other arc is correct at T_{i+3} and, by derived untouchedness at decision cells, at T_i.
>
> Choose witnesses from captured data, not from semantic existence proofs inside operational definitions. Keep missing-payload failures explicit.
>
> 4. Recover known parities and integrate the existing conditional interface.
>
> On target cells inside the original K2 domain, use recoverParity2 / parityAt: these are σ_{i+2} parities. Read stored π only through its established recovery domain.
>
> On the generated unknown contexts, reuse the reviewed D-aware completion and compressed interface.
>
> The exact node-(11) formula is
>
>   π′(z) = 1 + historyParity(T_i, other arc), modulo two.
>
> Raw trace values and compressed coordinates are T_i curve labels. Apply NodeKind.node11.bitOf exactly once. In particular, lookupValue already applies kind.bitOf; do not complement its result again.
>
> Prove the conversion explicitly: raw label 0 gives target parity 1, and raw label 1 gives target parity 0. Preserve the established E and D meanings.
>
> For this bounded milestone, use the existing empty-cache compressed interface on the generated node-(11) list. Retain the earlier node-(7) cache as captured source material. Cross-stage cache reuse, global residual-bit sharing and a joint vector interface are deferred.
>
> Any one-bit-per-curve or mirror-pair statement must be scoped to the node-(11) schedule. Its items depend on the captured upstream output, which may depend on upstream residual answers. Do not infer an answer-independent joint node-(7)/(11) schedule from fixed-item erasure results.
>
> Supply budgets by position. Prove alignment of contexts, budgets, receipts and values, including empty lists and explicit dependent-index transport.
>
> 5. Preserve timestamps and oracle domains.
>
> Parity-anchor tracing follows T_i curves using the ORIGINAL record and restricted T_i rotor and visitedness oracles.
>
> Do not use the T_{i+3} fossil lookup to advance these traces. Fossil geometry supplies the role witness; it is not the parity trace’s tiling.
>
> Do not substitute N′ for the tracer’s T_i visitedness. N′ describes T_{i+2}. Reuse it for a T_i claim only if an explicit time-reconciliation theorem justifies that use.
>
> Keep rotor questions outside the ORIGINAL R.Material and visitedness questions outside the ORIGINAL R.erase.NDom. Introduce no per-cell parity oracle, guessed residual value or blank shortcut.
>
> 6. Assemble the partial parity field and prove actual-history correctness.
>
> Produce finite parity data with exact target-domain keys and explicit unresolved values. Known recovery and table assembly add no queries.
>
> Prove:
> - every returned parity is the actual σ_{i+2} parity;
> - nothing is returned outside Π_{i+2};
> - exhausted traces remain unresolved;
> - under the precise adequate-budget premise and representative-label correctness, every target cell receives its correct parity;
> - any completion flag checks availability rather than inferring it from a processed constructor.
>
> Derive validity, domain coverage and known-parity availability. Do not assume these conclusions in the final pipeline theorem.
>
> Restate correspondence against the actual walker state at T_{i+2}. Separate local recovery assumptions from the inherited realisation, block alignment, odd return, reflection invariance, oracle correctness, upstream completeness and residual-label hypotheses.
>
> Prove existence of sufficient supplied budgets from finite return curves where needed. Do not introduce an automatic budget-generation algorithm.
>
> 7. Account for every phase and prove determinism.
>
> Expose node-(11) schedule preparation separately from the completed parity fold. Preparation inputs are dummy bookkeeping values; completed-fold inputs are external curve labels.
>
> Extend node10Chronological in order: upstream phases, node-(11) preparation, node-(11) completed fold. Skipped branches add nothing; exhausted receipts retain all questions actually made.
>
> Prove lawful access and inherited bounds, including preparation costs.
>
> For determinism, first derive equal upstream outputs, then equal ordered domains, role choices and context lists. Transport budgets only after those equalities. Derive equal schedules before transporting compressed vectors, then prove equal folds, parity data, outcomes and transcripts from the appropriate footprint agreements.
>
> Do not claim global query deduplication, cross-stage residual savings or measured costs.
>
> 8. Verify, preserve and report.
>
> Before any verification write, protect
> docs/m6_node10_visitedness_evidence
> alongside every earlier archive. Preserve all twenty-eight existing parity evidence archives byte for byte.
>
> Use a fresh, previously absent evidence destination. Run the required Lean builds, statement probes, kernel audit and preservation checks. Preserve all 2,462 existing named signatures and all 4,879 existing kernel dependency records exactly.
>
> Rehearse destination refusals only in scratch replicas. Run root verification in a scratch copy and compare regenerated outputs byte for byte. Report failures, source changes and reruns honestly.
>
> Write a concise correspondence report covering domain equality, role selection with overlapping fossils, context validity, the single complement, timestamps, stage-local residual coordinates, footprints, assumptions by theorem and remaining integration gaps.
>
> Treat /Users/liamwelsh/Claude/vant-hunts and
> /Users/liamwelsh/Claude/Turmites as strictly read-only, including Git metadata, caches and generated files. Preserve every frozen M6 document, plan, tool, run output, transcript and hash list.
>
> No validation, simulation, replay on trajectory data, empirical witnesses, binary-dump inspection, statistic recomputation, benchmarks, trajectory extension or token creation. Generic Lean proofs and verification builds are authorised.
>
> Stop after this conditional node-(11) field recovery. Do not begin full target-state assembly, joint cross-stage cache/vector integration, automatic trace-budget generation, executable extraction, the complete transducer, new residual-elimination claims or Addendum 4.
>
> Commit only explicit authorised paths. Do not amend earlier commits or push.
