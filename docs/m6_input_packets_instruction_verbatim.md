# Commission — finite supplied-input packets for the reviewed pipeline and its two-stage composition (recorded verbatim)

Received and recorded 2026-10-31 21:11 GMT, before implementation, on branch `lean/m6-input-packets-2026-10-31`
created from the reviewed commit `45f1821743e34e2da573572349789913b8f7f645` (confirmed as HEAD; the unfiltered
working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
45f1821743e34e2da573572349789913b8f7f645.

Complete a bounded Lean milestone providing finite supplied-input packets
for the reviewed pipeline and its two-stage composition, with footprint
determinism for the same packets.

The existing conditional two-stage realisation proof has passed review.
Its determinism theorem legitimately requires hin because HandedInputs
is an unrestricted function of a Handoff containing oracle functions.
Address that interface limitation before general iteration.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Preserve and clarify the reviewed result.

Preserve all existing operational definitions and theorem statements.

In the new report, state precisely:
- twoStage_realises proves conditional realisation at i+4;
- twoStage_det_composed requires transported second-stage inputs;
- equal assembled results, stored states and footprints do not imply
  equality of the oracle functions retained inside Handoff.

Correct any existing prose that claims literal equality of the entire
oracle-containing outputs. Make any such correction explicitly labelled;
do not alter archived evidence.

2. Introduce finite, externally supplied input packets.

Use a data-only packet containing finite collections for the four budget
families and two compressed parity vectors of one stage.

The packet type must not depend on oracle functions, semantic histories,
return indices, correctness certificates or a callback receiving Handoff.
The two-stage wrapper receives two separate packets as explicit inputs.

Budgets and parity values remain supplied. Do not generate them from
semantic existence proofs or infer residual labels.

Decode the packet in dependency order against the actual generated
sites, contexts and schedules. Derive the Fin-indexed fields needed by
the existing StageInputs interface.

Specify length handling explicitly. Reject missing or malformed data;
never fill a missing parity coordinate with zero or invent a budget.
Handle empty domains and schedules explicitly.

3. Make packet decoding and execution faithful to the existing gates.

Reuse the reviewed node constructions.

Checking later lengths must not silently perform unaccounted oracle
work. Generate each domain or schedule at its proper phase and account
for all questions required to obtain it.

On a pipeline failure or packet-shape failure:
- preserve the captured results and questions already produced;
- identify the failed phase and relevant length mismatch;
- do not execute later phases merely to validate unused packet fields.

Keep preparation and completed-fold accounting separate. Dummy
preparation zeros remain bookkeeping, and completed folds start from
their prescribed empty caches.

Do not reconstruct an execution log by running the pipeline again.

4. Prove correspondence with the dependent interface.

Provide a canonical finite encoding of supplied StageInputs data.

Prove that canonical packets reproduce the reviewed run, assembly and
ordered phase footprints, including existing failure branches.

Conversely, whenever packet decoding succeeds, derive correspondence
with the StageInputs value it constructs. Do not assume equality with
the desired run or desired schedule.

Preserve positional ordering, duplicates where permitted, compressed
coordinate indexing and the existing mirror recognition convention.

Distinguish structural packet validity from semantic vector correctness.

5. Prove determinism for fixed packets.

For one stage, prove that the same packet and agreement of a second
oracle pair with the first execution's recorded questions determine the
same observable result and footprint, including packet failures.

Derive equal geometry and contexts before budget indexing, and equal
schedules before vector indexing. Prove that the independently decoded
fields are the reviewed transports; do not assume this as hin or an
equivalent unexplained compatibility premise.

Lift this to the two-stage wrapper using the same first and second
packets. Derive the equal first-stage assembly before comparing the
second stage at the handed state. Transfer agreement through the
reviewed adapter translation.

Cover both a stopped first stage and every second-stage outcome.

State equality for an explicit observable projection that retains the
pipeline results, stored states, failure information and accounting.
Do not require equality of retained oracle closures or agreement at
unqueried cells.

Keep stage and phase boundaries explicit; do not combine the four
residual vectors into one global answer function.

6. Recover actual-history soundness and conditional completion.

Derive successful two-stage target correctness through the reviewed
composition results:

    RealisesArcs R″ σ₀ (i + 4).

Retain the original σ₀, visited history and absolute indices.

List structural packet requirements separately from the base hypotheses,
adequate period budgets and schedule-scoped CompCorrect premises.

Derive generated-context validity, domain coverage, the intermediate
state's realisation and adapter correctness. Do not introduce these as
new assumptions of the final theorem.

Keep successful-output soundness separate from sufficient conditions
for completion. Preserve the existing timestamps, decision formulas,
oracle domains and empty-cache discipline.

7. Scope and verification.

This milestone is limited to the finite input interface and the existing
two-stage composition. Do not construct a third stage, arbitrary
iteration or a second hand-off of R″. Defer multi-level adapter
translation, joint caches or vectors, automatic budgets, executable
extraction, residual elimination and Addendum 4.

Before any verification write, protect docs/m6_two_stage_evidence
alongside every earlier archive. Preserve all 35 existing evidence
archives byte for byte, including the failed first-run log.

Preserve all 3,378 existing named signatures and all 6,172 existing
kernel dependency records exactly. Use a fresh, previously absent
evidence destination. Run required builds, statement probes, kernel
audits and preservation checks.

Rehearse destination refusals only in scratch replicas. Run root
verification in a scratch copy and compare regenerated outputs byte for
byte. Report all failures, fixes and reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent proof shortcuts.

Write a correspondence report explaining packet decoding, failure
accounting, correspondence with StageInputs, the elimination of hin
for fixed packets, exact semantic assumptions and remaining obstacles
to iteration.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6 document,
plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification builds
are authorised.

Commit only explicit authorised paths. Do not amend earlier commits
or push.
