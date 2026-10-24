# Commission — the adapted schedule, finite-vector factorisation and mirror-orbit compression at R′ (recorded verbatim)

Received and recorded 2026-10-24 11:17 BST, before implementation, on branch `lean/m6-adapted-schedule-2026-10-24`
created from the reviewed commit `32c43ead9e1355a4516abb295418846a48af6ea4` (confirmed as HEAD; the unfiltered
working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
32c43ead9e1355a4516abb295418846a48af6ea4.

Complete a bounded Lean milestone connecting the adapted finite fold
to the reviewed answer-independent request schedule, finite-vector
factorisation and existing mirror-orbit compressed interface.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Instantiate the schedule at the new record.

Build on AdaptedFold, AdaptedFoldProvenance, ErasureD,
RequestScheduleD, VectorInterfaceD and MirrorCompression.

For fixed R, R′, original oracles and supplied (context, budget) items,
instantiate the reviewed empty-cache D-aware schedule at R′ with the
re-entry adapters.

Prove that this is the request list of the adapted empty-cache fold
for every supplied answer function.

Preserve item order, duplicate contexts and positional budgets.
Do not deduplicate the supplied list.

Lift the reviewed answer-erasure results precisely:
- request lists, paths and relevant control structure are independent
  of supplied label values;
- logical and underlying query sequences have the corresponding
  independence;
- parity-input values themselves remain answer-dependent.

Do not claim equality of full event lists with different input values.

This independence is for FIXED items and a fixed record. Upstream
payloads and future generated item lists may depend on earlier answers;
no answer-independent joint pipeline schedule follows.

2. Expose schedule preparation separately.

The schedule is named through the reviewed empty-cache dummy fold.

Expose its logical and underlying preparation footprints. Prove lawful
original-domain access, ordered translation and the inherited bound.

Prove that preparation input events carry dummy bookkeeping values.
They are not correct residual labels and require no label-correctness
premise.

Keep preparation distinct from the actual completed fold. Do not seed
the completed fold with the dummy fold’s cache.

Account for both phases explicitly, including their chronological
concatenation and total bound. Preparation queries cannot disappear
from a total footprint or cost statement.

3. Lift finite-vector factorisation and indexing.

Reuse the reviewed encode/decode machinery on the adapted schedule.

Retain the precise positional-injectivity hypotheses wherever required.
At an actual return, derive injectivity from the reviewed adapted
request-distinctness theorem rather than assuming it.

Prove the correspondence among:
- schedule positions;
- emitted requests and input events;
- vector coordinates;
- supplied values recorded in receipts.

Handle empty schedules, repeated contexts, bounds on Fin indices,
every-coordinate usage and default irrelevance outside the schedule.

Prove reconstruction and agreement-suffices results with their exact
hypotheses. Do not assert factorisation through compressed coordinates
for arbitrary incompatible answer functions.

4. Instantiate the existing mirror-orbit compression.

Reuse the established recognition, partition and compression machinery
on the adapted schedule. Do not introduce operational mirror caching.

Preserve the reviewed entry orientation and saved-path recognition test;
do not substitute the raw reflected half-edge for reflectEntry.

Lift the existing representative, coordinate and compatibility results:
- compress after expand is the identity;
- expand after compress requires ClassConstant;
- actual-history-correct full vectors satisfy the required compatibility;
- representative-label correctness suffices for the expanded vector.

Instantiate compressedFold at R′ with the adapters and prove exact
projection to the adapted empty-cache fold with the decoded expanded
vector.

Preserve receipts, cache provenance, explicit exhaustion and D witnesses.
Show that input roots retain their scheduled position, compressed
coordinate and representative.

Keep request-event counts distinct from coordinate counts. Scope all
component/orbit statements to this one schedule at this return, and
claim only the bounds already supported by the reviewed machinery.

5. Prove footprint determinism with explicit transport.

For fixed R′ and supplied items, derive in order:
- agreement on the FIRST preparation’s underlying queries;
- equal schedules;
- equal layouts, dimensions and representatives;
- explicit vector transport along the schedule equality;
- equal decoded answer functions where justified;
- agreement at the completed fold’s logical events;
- equal receipts, final cache, completed execution and underlying events.

Use the established Fin.cast/transportVec machinery. Never identify
dependent coordinates before proving the data equality that permits it.

Derive input agreement from the transported decoded vector when the
same vector is supplied. If different vectors are permitted, state
the required coordinate agreement explicitly.

Prove equality of both preparation and completed-run accounting, then
of the chronological concatenation. Require agreement only on the
appropriate recorded footprints, not on unqueried cells.

For an authentic handed state, first derive equal upstream assembly
outputs with the reviewed theorem, then perform schedule and vector
transport at that equal state and payload.

6. Prove actual-history correctness and completeness.

Keep the ORIGINAL σ₀ and ABSOLUTE index i+2.

State vector and compressed-vector correctness at i+2, scoped to the
adapted schedule. Do not recycle an earlier return’s labels or vector.

Lift:
- correctness of resolved decisions through kind.bitOf exactly once;
- cache and provenance soundness at i+2;
- explicit unresolved exhaustion;
- conditional completeness under the precise per-item period premise;
- the returned-value availability completion check.

Separate local geometry assumptions, semantic label assumptions and
completeness budgets. Do not require dummy preparation labels to be
correct.

Provide authentic hand-off corollaries deriving R′ realisation and
adapter correctness through handoff_actual or handoff_realises,
retaining all upstream premises.

Contexts remain supplied and must be valid at i+2; automatic next-stage
context generation is outside this milestone.

7. Preserve the bounded scope.

Stop after the adapted schedule and finite/compressed vector interface.

Defer automatic next-stage contexts, a second full pipeline, arbitrary
iteration, joint cross-stage caches or vectors, automatic budgets,
executable extraction, residual elimination and Addendum 4.

The adapters retain the original record and original external oracles.
Do not infer autonomy of R′ or fixed-domain closure.

Preserve existing operational definitions and theorem statements.
Add wrappers and supporting proofs.

8. Verify, preserve and report.

Before any verification write, protect
docs/m6_adapted_fold_evidence
alongside every earlier archive. Preserve all thirty-three existing
parity evidence archives byte for byte.

Use a fresh, previously absent evidence destination. Run required
builds, statement probes, kernel audit and preservation checks.
Preserve all 3,036 existing named signatures and all 5,752 existing
kernel dependency records exactly.

Rehearse destination refusals only in scratch replicas. Run root
verification in a scratch copy and compare regenerated outputs byte
for byte. Report failures, changes and reruns honestly.

Write a concise correspondence report covering fixed-item erasure,
dummy preparation, indexing, mirror compatibility, explicit vector
transport, both footprints, timestamps, assumptions by theorem and
remaining pipeline integration gaps.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6 document,
plan, tool, run output, transcript and hash list.

No validation, simulation, trajectory replay, empirical witnesses,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification builds
are authorised.

Commit only explicit authorised paths. Do not amend earlier commits
or push.
