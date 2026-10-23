# Commission — conditional re-entry after M6 target-state assembly (recorded verbatim)

Received and recorded 2026-10-23 17:41 BST, before implementation, on branch `lean/m6-reentry-handoff-2026-10-23`
created from the reviewed commit `b294c9c456a5d03db030034430a7bbb31f75af09` (confirmed as HEAD; the unfiltered
working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from reviewed commit
b294c9c456a5d03db030034430a7bbb31f75af09.

Complete a bounded Lean milestone for conditional re-entry after M6
target-state assembly: derive the next finite presentation and construct
correct, instrumented T_{i+2} oracle adapters from the original record
and its restricted T_i oracles.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

First append a labelled clarification to m6_target_state_report.md:
TargetPayload has six captured fields, including a Cell → Option Parity
function. Its parity is not a materialised finite table; targetState
restricts its reads to the finite derived Π domain. No executable
representation or extraction was supplied. Correct the “six lists/tables
and one parity function” wording without changing existing definitions,
theorem statements or evidence.

1. Derive the next presentation from captured geometry.

For an assembled target R′ = targetState R D P hok, construct a
duplicate-free cell list D′ from the captured Γ_{i+3} replay arcs and
completed fossil arcs.

Prove directly from the field definitions:

    PresentsOld R′ D′.

This should be an operational membership theorem, requiring no history,
semantic curve enumeration or choice of a presentation from an existence
proof. Prove exact membership and duplicate-freedom.

Reuse the existing presentation-derived budget 2 * D′.length. Do not
generate companion or parity-trace budgets.

2. Construct correctly timed restricted oracle adapters.

Keep the original record R and its original restricted oracles explicit
as adapter parameters.

Construct:
- a rotor adapter on cells outside R′.Material;
- a visitedness adapter on cells outside R′.erase.NDom.

Their values must describe T_{i+2}.

Reuse the reviewed R.rotorLookup2 reconciliation and visited2 lookup,
with explicit tile/rotor conversion where necessary. Do not choose the
adapters from actual walker fields or semantic correctness witnesses.

Do not assume either inclusion between the old and new material domains,
or between their visitedness domains. A request outside the new domain
may still be answerable from the original record.

Under original record realisation, BlockAligned and correctness of the
original restricted T_i oracles, prove:

    RotorOracleCorrect σ₀ hb (i+2) R′ o′
    VisOracleCorrect σ₀ hb (i+2) R′.erase ov′.

Separate these local adapter hypotheses from the stronger hypotheses
needed to establish that an authentic assembly produces R′.

3. Expose the adapters’ underlying questions.

Instrument adapter evaluation. For each logical request at T_{i+2},
return its value and the ordered underlying T_i questions.

Reuse the reviewed geometry and visitedness instrumentation where
possible. Prove projection to the uninstrumented adapter, branch laws,
lawful access in the ORIGINAL domains, and a local bound of at most one
underlying query per adapter call.

Stored or forced branches must ask nothing. Every external rotor
question must remain outside R.Material, and every external visitedness
question outside R.erase.NDom.

Prove the timestamp reconciliation for emitted answers. Do not relabel
an arbitrary T_i answer as a T_{i+2} answer without the corresponding
untouchedness or visitedness identity.

Distinguish:
- a logical oracle request relative to R′;
- the underlying query actually sent to an original oracle.

Do not count a logical request as an external question when the original
record supplies its answer.

4. Prove finite-footprint determinism.

Provide a finite request-list evaluator, or an equivalent compositional
interface, retaining requested values and ordered underlying questions.

Prove projection, lawful domains, the inherited event bound and
determinism from agreement on the first evaluation’s underlying
footprint. Handle empty lists and repeated requests explicitly.

Keep query events distinct from distinct cells. Make no memoisation,
global uniqueness or savings claim.

Hand-off construction itself must ask nothing: oracle questions arise
only when an adapter is evaluated.

This milestone need not integrate the adapters into every tracing,
folding and vector module. State that remaining integration gap
explicitly.

5. Establish the authentic hand-off theorem.

Consume the actual output of assemble, preserving its source and
accounting. Non-assembled branches must propagate without inventing
a state, presentation or missing values.

For an authentic successful assembly, derive:
- RealisesArcs R′ σ₀ (i+2);
- PresentsOld R′ D′;
- correctness of the adapted rotor and visitedness oracles at T_{i+2};
- oddness of i+2 from oddness of i.

Use targetState_realises / assemble_actual rather than assuming the
assembled state’s realisation.

Keep the ORIGINAL start σ₀ and absolute return index i+2. Do not restart
the history at lapIter (i+2) σ₀ with emptyVisited or reset crossing
counts. The parity certificates refer to the original actual history.

Demonstrate re-entry through the existing pure prefix reconstruction:
derive its correctness at index i+2, hence its Γ_{i+4} correspondence,
from the new presentation and realisation. This is a generic theorem,
not a trajectory execution.

Retain all inherited assumptions precisely. Future parity stages still
require their own supplied budgets and residual-label correctness at
their own return index. Do not recycle earlier curve labels without a
proved relation.

6. Preserve the scope of the result.

The adapters retain access to the original record and original external
oracles. Do not claim that R′ alone determines them.

Do not infer an autonomous state map, fixed-domain closure, an
answer-independent joint schedule or elimination of residual inputs.

Stop after this conditional hand-off and pure prefix re-entry. Do not
instantiate a second full pipeline or begin arbitrary multistep
iteration, joint cache/vector integration, automatic trace budgets,
executable extraction, residual elimination or Addendum 4.

7. Verify, preserve and report.

Before any verification write, protect
docs/m6_target_state_evidence
alongside every earlier archive. Preserve all thirty existing parity
evidence archives byte for byte.

Use a fresh, previously absent evidence destination. Run required
builds, statement probes, kernel audit and preservation checks.
Preserve all 2,660 existing named signatures and all 5,216 existing
kernel dependency records exactly.

Rehearse destination refusals only in scratch replicas. Run root
verification in a scratch copy and compare regenerated outputs byte
for byte. Report failures, changes and reruns honestly.

Write a concise correspondence report covering presentation provenance,
old/new domains, timestamp reconciliation, logical versus underlying
queries, footprint determinism, authentic hand-off, assumptions by
theorem and remaining iteration gaps.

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
