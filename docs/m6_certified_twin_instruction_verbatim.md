# Commission — bounded milestone formalising the certificate-level component toggle, its stored-state bridge, and its application to an emitted request (recorded verbatim)

Received 2026-11-03 (the orchestrating session's clock: about 22:49 GMT); recorded 2026-11-03 23:03:10 GMT, before any other work of the milestone, on branch `lean/m6-certified-twin-2026-11-03` created at 2026-11-03 23:02:45 GMT from commit 9d17eddad5f84e3342fa03038af04a0c00336186 (confirmed as HEAD on branch `lean/m6-current-data-determination-2026-11-02` at 2026-11-03 23:02:34 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `docs/m6_certified_twin_evidence` did not exist). The commission text below is appended by `cat` from the file supplied by the orchestrating session (122 lines, sha256 1bf87108bafdde019729fbe7ee922c63df9db7c32acb4abfe70000b0e31cfb84), not retyped.

---

Continue in /Users/liamwelsh/Claude/turmite-lean from commit
9d17eddad5f84e3342fa03038af04a0c00336186.

Complete a bounded Lean milestone formalising the certificate-level
component toggle, its stored-state bridge, and its application to an
emitted request.

Confirm HEAD and the unfiltered working tree, create a dedicated
branch, and record this commission verbatim with the actual clock
time before implementation. Preserve unrelated material.

0. Append the review corrections.

Append a dated correction to m6_current_data_determination_report.md,
preserving all earlier bytes.

First: symmetric-twin realisability for one mirror pair is a sufficient
route to a negative result on R, not an exhaustive decision criterion.
Excluding all single-pair twins does not exclude reachable alternatives
differing on several pairs. Determination requires agreement of the
target label across ALL admissible situations with equal permitted
data. Even that would not alone establish finite-observation recovery
or a terminating operational rule.

Second: Lemma U proves full-field sufficiency. It does not prove that
recovering a label requires reconstructing hidden symbol bits.
Restrict §6's backward-reconstruction obstruction to the particular
procedure analysed. Likewise, “not directly observed” must not become
“not inferable on R” without a proof.

Keep the certificate-level deductions separate from reachability.

1. Define the toggle on the existing geometry.

Use the reviewed Symbol, Parity, tiling, curve connectivity and entry
sides. Define flip0, the component's one-arc cells, and the corresponding
field toggle as proposed in §9.

Prove the finite-symbol identities: flip0 preserves the rotor and
complements parity. Prove component-membership invariance along a
physical edge and a tile arc, and the cell identity connecting the
one-arc indicator with the two arc-membership indicators.

Do not introduce an alternative curve model.

2. Prove the certificate-level theorem.

For arbitrary origin label o, given Certificate σ V o and a component
whose cells are visited and avoid GammaCell σ,
GammaCell (lapSymbols σ), and CompanionCell (lapSymbols σ):

- prove equality of the rotor fields and tilings;
- derive the required exchange and companion equalities at both stages;
- construct the toggled certificate field by field;
- prove its label at EVERY half-edge equals the original label plus
  that half-edge's component-membership indicator;
- prove equality of the complete stored stage records, including the
  dependent N and π fields.

Derive the origin exclusion and unvisited-zero condition from the
stated hypotheses. Do not assume them separately or assume the desired
record equality.

Use the exact Lean certificate class. State separately any additional
hypotheses needed to identify it with the manuscript's finite class.

3. Establish the stage-record bridge.

Define stageRecord from the existing observeArcs fields without
changing observeArcs or StoredArcState.

Prove:
  observeArcs σ₀ i =
    stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited).

Account explicitly for the i+1 timestamp and dependent domains.

4. Apply the theorem to an emitted request.

Use the existing request-localisation and visitedness theorems to
derive the toggle hypotheses from an actual emitted request.

Prove that the twin has the same stored record and restricted rotor
and visitedness answers, and carries a certificate whose label at
req.entry is the complement of the actual historyParity.

Retain the original start and absolute index. Keep req.entry, the
recorded answer v, and the correct actual label distinct. Do not
equate v with the label without an answer-correctness hypothesis.

The conclusion is a CERTIFIED twin. Do not assert its reachability,
context validity as an actual return, or necessity on R.

5. Verification and scope.

Preserve every existing definition and theorem statement, every
operational evaluator, and all frozen M6 files. Keep vant-hunts and
Turmites read-only.

Baseline: 4,504 signatures, 8,299 kernel records, 43 evidence archives
containing 275 files. Protect the last-contact evidence archive in the
verifier before any new verification write. Use a genuinely absent
evidence destination. Rehearse the refusal guards on scratch only.

Compile the new modules, run the appropriate verifier, compare all
prior signatures and kernel records, verify every protected archive,
and reproduce the root verification in scratch. Report failures and
reruns accurately.

Keep the correspondence report concise: theorem statements, assumptions,
proof dependencies, verification, and limitations. Distinguish newly
kernel-checked results from the remaining paper deductions.

Do not expand this milestone to certificate uniqueness, anchor
completeness, Example E, symmetric toggles, reachability, automatic
budgets, extraction or residual elimination.

Commit explicit authorised paths only; do not push or amend.

No empirical validation, simulation, trajectory replay, witness run,
dump inspection, statistic recomputation, benchmark, trajectory
extension, token creation or Addendum 4.
