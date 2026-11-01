# Commission — bounded milestone on the geometry and three-lap persistence of components that actually emit D-aware parity requests (recorded verbatim)

Received and recorded 2026-11-01 21:17 GMT, before implementation, on branch `lean/m6-request-localisation-2026-11-01` created from commit 0bc8a21fae0fe704e4cc85205ce2d2fa169ba9b9 (confirmed as HEAD on branch `lean/m6-semantic-adequacy-2026-11-01` at 2026-11-01 21:16:37 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `docs/m6_request_localisation_evidence` did not exist).

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
0bc8a21fae0fe704e4cc85205ce2d2fa169ba9b9.

The semantic-adequacy milestone is accepted.

Complete a bounded Lean milestone on the geometry and three-lap
persistence of components that actually emit D-aware parity requests.
The purpose is to sharpen the remaining R-parity problem, while keeping
the operational request population distinct from any claimed minimal
or necessary residual.

Confirm HEAD and the unfiltered working tree, create a dedicated branch,
and record this commission verbatim with the clock time before
implementation. Preserve unrelated pre-existing material.

Preserve every existing definition and theorem statement. Add proof
modules and the necessary verification integration only. Do not alter
tracing, caching, scheduling, compression, packets or captured execution.

1. Derive semantic facts from actual D-aware closure.

Starting from traceD's closedWithoutAnchor outcome, prove that every
half-edge of its actual component has a negative core probe.

Use closed_periodD and component coverage, handling both entry and exit
half-edges. Reuse probe_none_semantic and the existing normalisation and
mate lemmas. Do not assume the semantic absence of anchors as an input.

With a realising record and correct rotor and visitedness oracles,
derive for every cell of that component:
- absence from Gamma_i and Gamma_(i+1);
- absence from the stored fossil cell population at i+1;
- equivalently, absence from K2_i;
- actual visitedness at return i.

Keep recognition facts separate from facts requiring oracle correctness.
Use the weakest justified hypotheses; do not add reflection invariance,
oddness, answer correctness or cache soundness where unused.

2. Include E and D precisely.

Derive the no-E property from the same closed execution: among entry
representatives of the component at the decision cell, only the
normalised starting representative can occur.

Reuse the existing D theorem to establish that the whole component does
not meet the mirror line, including exit half-edges.

State these as consequences of closure and then of an actually emitted
request. Exhaustion is not a closure certificate.

Do not assume that the incoming cache is empty. Where cache facts are
stated, refer to the actual incoming cache.

3. Prove three-lap persistence.

Use the reviewed inclusion

  cells(Gamma_(i+2)) ⊆ cells(Gamma_(i+1)) ∪ cells(Phi_i)

to derive that every cell of such a component also avoids Gamma_(i+2).
Reuse gammaCells_succ_subset and the existing identification of K2;
do not reintroduce the paper inclusion as an assumption.

Conclude untouchedness during laps i, i+1 and i+2, then use the reviewed
transport lemmas to prove preservation of symbols, tiles, crossing
counters, labels and visitedness through these three laps.

Prove that the component through the same starting half-edge is the
same component at returns i, i+1, i+2 and i+3. Prove component equality
or a two-way connectivity equivalence, not only that the original
recorded path remains connected.

Derive that it is distinct from the origin component at i+3.

Be precise: distinct components may share cells. Do not claim cell
disjointness from Gamma_(i+3). Do not infer avoidance of all Material
from avoidance of K2.

State exactly the block-aligned scope proved in Lean; do not promote
this to the paper's more general class-A statement.

4. Connect the results to emitted requests.

Lift the geometric certificate to traceDX requests using the existing
request provenance. Then provide a fold/schedule corollary for each
emitted request, deriving its originating receipt, context and incoming
cache from the reviewed provenance theorems.

Give the resulting classification for compressed representatives,
using their existing schedule membership. Keep request positions,
component representatives and compressed coordinates distinct.

This is an additive proof layer. Add no oracle questions, no new
transcript and no new cache behaviour. Cite the unchanged footprint
and determinism results rather than rebuilding the execution model.

Provide actual-walker restatements with absolute return indices and a
blank-start specialisation. Keep the original start throughout.

5. Explain what remains open.

The result should identify restrictions on any emitted request, not
assert that such requests exist on the blank trajectory.

Do not claim:
- that every geometrically eligible component emits a request;
- that these requests equal a minimal M7 residual;
- that their labels are zero, necessary, or determined by stored data;
- that labels or components persist beyond the proved three laps;
- any cross-stage caching or compressed-vector savings.

Explain which further mathematical question this localisation exposes.

6. Verification and preservation.

Before any verification write, add
docs/m6_semantic_adequacy_evidence to the protected archives:
41 archives containing 255 tracked files, preserved byte-for-byte.

Preserve all 4,359 existing named signatures and all 8,125 existing
kernel dependency records exactly. Use a genuinely new evidence
destination. Check that added declarations and auxiliary records
belong to the new modules.

Run required builds, statement probes, kernel audits and inclusion
checks. Rehearse destination refusals only in scratch, retaining the
dangling-symlink case; the expected total after adding this archive
is 54 checks including the control. Run the root verifier in scratch
and compare regenerated outputs byte-for-byte.

Report failed attempts, fixes and reruns honestly. Avoid proof
placeholders in scratch probes as well as final sources. No sorry,
admit, new axioms, native_decide or equivalent shortcuts.

Treat /Users/liamwelsh/Claude/vant-hunts and
/Users/liamwelsh/Claude/Turmites as strictly read-only, including Git
metadata, caches and generated files. Preserve every frozen M6
document, plan, tool, run output, transcript and hash list.

No empirical validation, simulation, trajectory replay, witness runs,
binary-dump inspection, statistic recomputation, benchmarks, trajectory
extension or token creation.

Stop after request localisation, three-lap persistence and their
request-interface corollaries. Do not begin residual elimination,
automatic budget generation, infinite iteration, cross-stage caches,
executable extraction or Addendum 4.

Commit only explicit authorised paths. Do not amend earlier commits
or push. Attribute contributors accurately.
