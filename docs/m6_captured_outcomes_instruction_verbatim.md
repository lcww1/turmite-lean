# Commission — bounded correction milestone for captured stage outcomes in the finite packet-driven iteration (recorded verbatim)

Received and recorded 2026-11-01 12:39 GMT, before implementation, on branch `lean/m6-captured-outcomes-2026-11-01` created from commit 14caaf7038cc2f4c6031ed8591d55ad837a1c178 (confirmed as HEAD on branch `lean/m6-packet-iteration-2026-11-01`; the unfiltered working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material; `docs/m6_captured_outcomes_evidence` did not exist).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
14caaf7038cc2f4c6031ed8591d55ad837a1c178.

Complete a bounded correction milestone for captured stage outcomes in
the finite packet-driven iteration.

Review found one gap: PacketTrace stores hand-offs, packets and transition
equations, but no StageOutcome value. PacketTrace.accountL and executed
call h.stage pk again; segments calls stageRun through chainStageSegment.
The existing pure-function theorems remain valid, but the claim that
accounting reads captured results without rerunning the pipeline is not
established by this construction.

Preserve every existing operational definition and theorem statement.
Add a refinement layer with distinct names, and prove its correspondence
with the existing iteration.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Retain each stage outcome.

Define a captured receipt or trace that stores the actual StageOutcome
produced at each attempted stage, including failed stages.

Retain an equation identifying the stored outcome with the reviewed
stageRun at that hand-off and packet. This is execution provenance,
not a semantic correctness assumption.

The new runner must bind the stage outcome, derive handoffResult from
that bound value, and store it in the appropriate stop or advance branch.
Recurse structurally on the remaining packet list only after an assembled
hand-off.

Do not construct the new trace by running the old runner and then
recomputing its stages to populate receipts.

Cover all shape failures, pipeline stops, completed-but-not-assembled
outcomes, successful advances, and the empty list.

Keep attempted stages, advances and unconsumed packets distinct.
Preserve each produced payload, presentation and nested oracle hand-off.

2. Derive observations and accounting from stored outcomes.

Construct executed observations, failed-stage information, logical
footprints, phase accounts and per-stage views from the stored outcomes.

Their value-producing definitions must not call stageRun, Handoff.stage,
Handoff.next, runPackets, or helpers that recompute a pipeline stage.
References in types, provenance proofs and correspondence theorems are
allowed; distinguish these from value computation.

Use the reviewed adapter translation on the saved logical footprints.
Preserve query order, repetitions, input values, stage boundaries, phases
actually reached and questions made before failure.

Do not use the old chainStageSegment as an operational projection: it
calls stageRun. It may appear in correspondence theorem statements.

This correction requires no pipeline re-evaluation by the projections.
It does not change the reviewed adapter translation or establish
executable extraction, machine-level evaluation counts or runtime costs.

3. Prove refinement and correspondence.

Define erasure to the existing PacketTrace using the retained provenance
and transition equations, without rerunning a stage.

Prove that erasing the new runner gives runPackets on the same initial
hand-off and packet list.

Prove agreement of:
- attempted and advance counts, stopping and unconsumed suffixes;
- produced hand-offs, records, presentations and final hand-off;
- every captured stage outcome and its provenance;
- executed observations;
- logical and translated segments and the composed account.

Include one-packet and two-packet correspondence, all failure branches,
and the empty list.

Provide captured-trace continuation/graft and unused-tail laws.
Continuation must retain the prefix's saved outcomes and start from its
actual final hand-off.

4. Transfer the reviewed guarantees.

State public corollaries for the new runner covering:
- lawful original-domain access and answer provenance;
- correspondence with the nested-call evaluator;
- footprint determinism from agreement on the first execution's account;
- independently decoded input transport;
- successful-prefix actual-history soundness;
- conditional completion at i+2*n.

Use the proved correspondence to reuse existing results. Derive all
needed equality and transport premises; do not assume them.

Keep the original σ₀, absolute indices, StageSoundAt and StageCompleteAt
requirements. Do not strengthen or weaken their mathematical meaning.
Keep equality of observable data separate from equality of retained
oracle closures.

Preserve the existing bound's precise limitation: a stage that has not
decoded its packet contributes its actual footprint length. Do not
present this as an a-priori budget bound or expand this correction into
new budget-generation work.

5. Correct the record.

Append a labelled review correction to
docs/m6_packet_iteration_report.md explaining the original construction,
the overstated capture/no-replay claim, and the new refinement.

Correct affected explanatory comments without changing definitions or
theorem statements. Preserve historical evidence byte for byte.

Write a new correspondence report distinguishing:
- stored outcome data;
- execution-provenance equations;
- projections that read captured values;
- correspondence with the original pure-function model;
- guarantees transferred without changed semantic premises;
- remaining limitations.

Audit the value-producing definitions of the new projections and list
their relevant dependencies. Do not infer the absence of recomputation
from equality theorems or assumed compiler optimisation.

6. Verify and stop.

Before any verification write, protect
docs/m6_packet_iteration_evidence alongside every earlier archive.
Preserve all 38 existing parity evidence archives byte for byte.

Preserve all 3,998 existing named signatures and all 7,444 existing
kernel dependency records exactly. Use a fresh, previously absent
evidence destination.

Run required builds, statement probes, kernel audits and preservation
checks. Rehearse destination refusals only in scratch replicas. Run the
root verifier in a scratch copy and compare regenerated outputs byte
for byte. Report failures, fixes and reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent shortcuts.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6 document,
plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification builds
are authorised.

Stop after this correction. Do not begin packet-existence proofs,
automatic budgets, infinite iteration, joint caches or vectors,
executable extraction, residual elimination or Addendum 4.

Commit only explicit authorised paths. Do not amend earlier commits
or push. Attribute contributors accurately.
