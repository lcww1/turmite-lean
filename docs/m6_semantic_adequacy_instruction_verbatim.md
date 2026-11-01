# Commission — bounded milestone connecting the captured finite iteration to the canonical actual-return states, including the blank trajectory, with independence of the produced stored states from adequate packet choices (recorded verbatim)

Received and recorded 2026-11-01 17:54 GMT, before implementation, on branch `lean/m6-semantic-adequacy-2026-11-01` created from commit 030fe6cbea18c1656c09c2dda9d6d2c024f92e8e (confirmed as HEAD on branch `lean/m6-packet-existence-2026-11-01`; the unfiltered working tree showed only the author's pre-existing untracked `backups/` and `docs/postrelease_*` material; `docs/m6_semantic_adequacy_evidence` did not exist).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
030fe6cbea18c1656c09c2dda9d6d2c024f92e8e.

Complete a bounded Lean milestone connecting the captured finite
iteration to the canonical actual-return states, including the blank
trajectory, and proving independence of the produced stored states
from adequate packet choices.

The packet-existence milestone is accepted. Preserve all existing
definitions and theorem statements. Reuse observeArcs,
observeArcs_realises, observeArcs_actual, exists_presentation and the
reviewed captured soundness, completion and existence theorems.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

1. Identify the realised stored state uniquely.

Prove that RealisesArcs R σ₀ i identifies R with the existing
observeArcs σ₀ i. Prefer an equivalence and a uniqueness corollary.

Prove equality of all ten stored fields. Handle the dependent domains
of N and π explicitly after identifying the arc fields. Do not add
off-domain defaults or weaken equality to agreement on a few queried
cells.

Use the existing observeArcs definition unchanged. This is a semantic
projection from actual history, not a state-only constructor.

Keep its timestamps explicit:
- arcs0, arcsAtt, c0 and F0 describe return i;
- arcs1, arcsFos, c1 and F1 describe return i+1;
- N and π are restricted actual-history fields at return i.

2. Supply an authentic initial hand-off from the existing semantics.

For a block-aligned start and an odd return i, derive an authentic
hand-off whose state is observeArcs σ₀ i.

Obtain its finite presentation from exists_presentation and
observeArcs_realises. Define or reuse the actual restricted rotor and
visitedness oracles, on exactly the reviewed domains, and prove their
correctness using the existing actual-return identities.

Keep the presentation and root oracles fixed before quantifying over
the finite horizon. Do not choose a different initial hand-off merely
because n changes.

Do not introduce new assumptions that a presentation, correct oracles
or a realising initial record exist. Derive them from the existing
results.

These semantic oracles may read actual history in their definitions.
Keep that fact explicit; they are witnesses for an adequacy theorem,
not implementations using stored data alone.

3. Identify the outputs of arbitrary adequate finite runs.

For any authentic initial hand-off and any finite packet list satisfying
the unchanged StageCompleteAt premise along its actual captured run,
prove that every produced record is exactly

  observeArcs σ₀ (i + 2*(k+1))

at position k, and that the final state is exactly

  observeArcs σ₀ (i + 2*pks.length).

Where convenient, give an equality between the produced record list
and the corresponding finite list of these semantic projections.

Derive these results from captured completion and RealisesArcs
uniqueness. Do not assume equality of output records.

Include the empty list and preserve the original σ₀ throughout.
Restate the semantic connection through observeArcs_actual so that
the result is tied to the actual walker returns, including the mixed
timestamps within each stored state.

4. Prove independence of adequate packet choices.

For two adequate runs describing the same original history, starting
at the same absolute return and completing the same number of stages,
prove equality of their produced stored-record lists and final states.

Allow different adequate budgets and separately generated correct
vectors. Where the formulation permits, allow different valid
presentations of the same initial state.

Each run must satisfy its own generated-domain and schedule-scoped
premises. Do not assume equal schedules, transport one vector into
another without proof, or compare only the specially chosen
sufficientPacket witnesses.

Limit the conclusion to what is proved. Do not infer equality of
presentations, packet lists, receipts, query transcripts, request
counts, costs or retained hand-offs from equality of stored states.

5. Give the finite-horizon theorem for the blank trajectory.

Instantiate the semantic initialisation and packet-existence results
using blank_blockAligned and blank_reflInvariant.

Provide a public theorem beginning at the first return, i=1:
there is one fixed authentic initial hand-off with state
observeArcs blank 1 such that, for every finite n, there is a list of
n packets whose captured run completes n stages and ends with state
observeArcs blank (1 + 2*n).

Include the exact produced record sequence, counts, absence of a stop,
and actual-history correctness. A general odd-return version may be
proved first.

The public blank theorem must not require the caller to supply
RealisesArcs, PresentsOld, oracle-correctness or per-stage adequate-input
hypotheses. Derive those witnesses and premises.

This is a generic symbolic Lean proof. Do not evaluate a concrete
walker trajectory, compute example packets or run empirical tests.

6. Report the scope and verify.

Explain precisely what this closes: the finite operational model has
actual blank-trajectory instances, and all adequate choices give the
same semantic stored states.

Keep the remaining limitations explicit: the witnesses use actual
history; no state-only packet generator, uniform budget, residual
elimination, autonomous closure, infinite iteration, eventual
periodicity or highway theorem is established.

Before any verification write, protect
docs/m6_packet_existence_evidence alongside all earlier archives:
40 archives containing 245 tracked files, preserved byte for byte.

Preserve all 4,312 existing named signatures and all 8,077 existing
kernel dependency records exactly. Use a genuinely new evidence
destination.

Run required builds, statement probes, kernel audits and preservation
checks. Rehearse destination refusals only in scratch, retaining the
existing dangling-symlink case. Run the root verifier in scratch and
compare regenerated outputs byte for byte. Report failures, fixes and
reruns honestly.

No sorry, admit, new axioms, native_decide or equivalent shortcuts.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6
document, plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation.

Stop after semantic adequacy, choice independence of stored states and
the finite blank-trajectory corollaries. Do not begin automatic budget
generation, infinite iteration, joint caches or vectors, executable
extraction, residual elimination or Addendum 4.

Commit only explicit authorised paths. Do not amend earlier commits
or push. Attribute contributors accurately.
