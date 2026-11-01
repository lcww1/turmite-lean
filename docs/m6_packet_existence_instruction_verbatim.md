# Commission — bounded milestone proving existence of sufficient finite input packets for the reviewed captured iteration (recorded verbatim)

Received and recorded 2026-11-01 16:28 GMT, before implementation, on branch `lean/m6-packet-existence-2026-11-01` created from commit d0927b4c91d2687099b68aeb2132479a53f8d5ac (confirmed as HEAD on branch `lean/m6-captured-outcomes-2026-11-01`; the unfiltered working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material; `docs/m6_packet_existence_evidence` did not exist).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
d0927b4c91d2687099b68aeb2132479a53f8d5ac.

Complete a bounded Lean milestone proving existence of sufficient finite
input packets for the reviewed captured iteration.

The captured-outcomes correction is accepted. Preserve all existing
operational definitions and theorem statements, including runCaptured,
StageCompleteAt and the captured accounting. Add new proofs and any
necessary auxiliary definitions under distinct names.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Establish sufficient dependent inputs in dependency order.

At an authentic hand-off h at absolute return j, construct or prove the
existence of StageInputs satisfying the exact six semantic requirements
used by StageCompleteAt:

- node-(5) period budgets at j+2;
- node-(7) period budgets at j;
- node-(7) compressed-vector correctness on its generated schedule;
- node-(9) period budgets at j+3;
- node-(11) period budgets at j;
- node-(11) compressed-vector correctness on its generated schedule.

Respect the dependency order of StageInputs:
b, b7, w, b9, b11, w11.

Each later domain must be the domain generated using the already chosen
earlier inputs. Preserve list order, positional indexing and duplicates.
Handle empty domains explicitly.

Use the reviewed finiteness and period-existence results, including
exists_curvePeriod_at_return. Where existing budget-existence theorems
only conclude closure, retain or derive the actual period witnesses and
inequalities required by StageCompleteAt.

Choose compressed labels from historyParity at each schedule's existing
repFin representative. Prove CompCorrect directly. Supply raw crossing
labels; leave kind.bitOf and the node-(11) complement to the existing
interface.

This is a mathematical existence proof. Classical choice and actual
history may be used explicitly in that proof. Do not present these
choices as an algorithm using only the stored state and permitted
queries.

2. Bridge dependent inputs to the six-list packet.

Prove that an authentic hand-off admits a packet pk satisfying the
UNCHANGED StageCompleteAt predicate.

Address its universal quantifier over all StageInputs encoded by pk.
Prove or reuse injectivity of StageInputs.toPacket at fixed
R, D, o and ov, or an equally explicit field-recovery theorem. Derive
the required equalities in dependency order from the exact list
decoders. Do not assume uniqueness or packet validity.

Keep structural validity separate from semantic correctness.
Do not weaken StageCompleteAt to refer only to a chosen witness.

Derive a one-stage corollary: the packet produces an assembled hand-off,
and that produced hand-off satisfies HandoffAtReturn at j+2. Obtain the
output from the reviewed stage and captured runner, not from an
independently supplied target record.

3. Prove existence for every finite horizon.

From the existing initial hypotheses — RealisesArcs, BlockAligned,
odd starting index, ReflInvariant, PresentsOld and correct restricted
rotor and visitedness oracles — prove:

For every natural n, there exists a List InputPacket of length n such
that runCaptured completes all n stages.

The conclusion should include:
- no stop and no unconsumed packets;
- exactly n attempts, advances, receipts and produced records;
- StageCompleteAt at every reached stage with index i+2*k;
- every produced hand-off correct at its corresponding absolute return;
- final RealisesArcs and HandoffAtReturn at i+2*n;
- ChainRealises for the produced record chain.

Construct the packet list by finite induction. Select each next packet
for the hand-off actually produced by the preceding stage, retaining its
presentation and nested adapters. Derive each intermediate realisation
and oracle-correctness fact before using it.

Do not assume future completion, future realisations, an adequate packet
supply, or the theorem's conclusion. Reuse runCaptured_complete and the
reviewed soundness and continuation results where appropriate, deriving
their premises.

Include n=0 and a continuation corollary: any authentic final hand-off
of a successfully completed captured prefix admits any finite number of
further stages. Preserve the prefix's stored receipts.

4. State the mathematical scope accurately.

Distinguish:
- finite existence of budgets and correct residual inputs;
- conditional correctness of the existing operational model;
- information obtainable from the stored state and allowed queries.

The result must not claim a computable packet generator, a uniform
budget, a bound determined by stored material, residual elimination,
autonomous closure, infinite iteration, eventual periodicity or a
highway theorem.

Keep the original σ₀ and absolute return indices throughout. Do not
restart crossing or visitedness history at an intermediate hand-off.
Keep node-(7) and node-(11) schedules, vectors and empty caches separate.

No changes to captured projections are needed. Preserve the documented
stageBound limitation.

5. Record and verify.

Write a correspondence report giving the exact hypotheses, dependency
order of the existence construction, packet-encoding argument, finite
induction, and remaining gaps. Identify every use of classical choice
and actual-history information.

Before any verification write, protect
docs/m6_captured_outcomes_evidence alongside every earlier archive:
39 archives containing 235 tracked files, all preserved byte for byte.

Preserve all 4,262 existing named signatures and all 8,009 existing
kernel dependency records exactly. Use a fresh, previously absent
evidence destination.

Run the required builds, statement probes, kernel audits and
preservation checks. Rehearse destination refusals only in scratch.
Run the root verifier in scratch and compare regenerated outputs byte
for byte. Report failures, fixes and reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent shortcuts.

6. Preserve the boundaries and stop.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6
document, plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation. Generic Lean proofs and verification
builds are authorised.

Stop after finite packet existence and its captured-iteration
corollaries. Do not begin executable or state-only budget generation,
infinite iteration, joint caches or vectors, executable extraction,
residual elimination or Addendum 4.

Commit only explicit authorised paths. Do not amend earlier commits
or push. Attribute contributors accurately.
