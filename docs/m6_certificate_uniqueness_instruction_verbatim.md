# Commission — bounded milestone proving certificate uniqueness and classifying simultaneous curve-label changes (recorded verbatim)

Received 2026-11-04 (the orchestrating session's clock: about 22:23 GMT); recorded 2026-11-04 22:47:29 GMT, before any other work of the milestone, on branch `lean/m6-certificate-uniqueness-2026-11-04` created at 2026-11-04 22:47:05 GMT from commit ee456beb297a824ab0e277c22323176ab6477a2e (confirmed as HEAD on branch `lean/m6-certified-twin-2026-11-03` at 2026-11-04 22:46:57 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `docs/m6_certificate_uniqueness_evidence` did not exist). The commission text below is appended by `cat` from the file supplied by the orchestrating session (67 lines, sha256 3186b8648f66619d36419395c4f135e93214a7a40b6856eaf6640a8cd4f10cb7), not retyped.

---

Begin the next bounded Lean milestone: certificate uniqueness and classification of simultaneous curve-label changes.
Work in `/Users/liamwelsh/Claude/turmite-lean`, from reviewed baseline `ee456beb297a824ab0e277c22323176ab6477a2e`. Confirm HEAD and the unfiltered working tree, preserve the author’s existing untracked material, create a dedicated branch, and record this commission verbatim with the clock time before implementation.
Preserve all frozen M6 documents, tools, plans, outputs, transcripts and hash lists. Treat `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` as read-only. Preserve existing Lean definitions and theorem statements.
The objective is a certificate-level classification. It must not imply that the alternatives constructed are reachable returns, occur on R, or supply an operational recovery algorithm.

1. Record the review correction.

Append a labelled correction to `docs/m6_certified_twin_report.md`, preserving its existing bytes as an exact prefix:
The archived correspondence checker prints a failure summary without returning a nonzero exit status. All 43 recorded comparisons pass, so the existing correspondence result is unaffected.
Do not alter that archive. Any correspondence checker created for this milestone must return nonzero on failure. Rehearse a deliberate mismatch on a scratch copy and retain both the successful check and the negative-control result.

2. Prove certificate uniqueness for a fixed symbol field and origin label.

For certificates of the same symbol field σ and the same arbitrary origin label o, prove equality of their label functions. Allow their visited-set parameters to differ if the proof does not need equality.
Do not assume finiteness, reflection invariance, block alignment, actual history or reachability.
Derive the lattice connectivity step explicitly. A suitable route is to show that the difference of the two labels agrees on both arcs of every cell, hence on every side, propagates across neighbouring cells, and vanishes by the origin condition. Do not add global connectivity or label equality as a premise.
Use this result to prove that the reviewed anchor-free component twin has a symbol field different from σ. If convenient, also derive that its one-arc toggle set is nonempty. Keep these as certificate-level consequences.
State carefully that uniqueness establishes full-field sufficiency. It does not establish that recovering the full field is necessary for recovering a requested label.

3. Generalise the construction to simultaneous changes.

Define an admissible label change δ on the half-edges of the fixed tiling of σ. Require:

* consistency across physical edges and constancy along tile arcs;
* zero on every half-edge of every unvisited cell;
* zero on every half-edge of every cell in
`GammaCell σ`, `GammaCell (lapSymbols σ)`, or
`CompanionCell (lapSymbols σ)`.

These conditions allow simultaneous changes on multiple components. Do not restrict δ to one component, a finite list or one mirror pair.
For each cell, use the two existing entry sides to define the toggle mask: toggle precisely when their δ values differ. Construct the new field using the reviewed `toggleOn`, and the new certificate labels as `C.τ + δ`.
Prove, for an arbitrary origin label:

* the origin condition is derived from the zero condition on the current origin-curve cells;
* the rotor field and tiling are unchanged;
* the full stage record is unchanged, including dependent N and π;
* all certificate fields hold;
* the label formula holds at every half-edge.

Reuse `stageRecord_toggleOn`, deriving its hypotheses. Do not assume record equality or certificate validity.
Prove the zero-change case and recover the existing single-component construction by taking δ to be `memInd σ p` under `StageAnchorFree`. Account explicitly for the case where both arcs carry change 1: their changes cancel in the cell’s toggle mask.

4. Prove the converse at origin label 1.

Take certificates for σ and σ′ with the same visited set V and origin label 1. Assume equality of the full rotor fields and equality of `stageRecord σ V` and `stageRecord σ′ V`.
Define δ as the pointwise sum of their certificate labels. Prove:

* δ satisfies the admissibility conditions above;
* σ′ is exactly the field constructed from σ and δ;
* the second certificate’s labels are exactly the constructed labels.

Derive the zero conditions on the core anchor cells from the existing certificate-level anchor theorems and the equal stored fields. Handle the dependent π domain explicitly. Do not assume anchor agreement, introduce an actual-return realisation premise, or assume the desired reconstruction.
Keep the converse’s origin-label restriction visible. The general construction in item 3 remains valid for arbitrary origin labels.
Present the result as a classification of same-record, same-full-rotor, same-visited certified alternatives. Do not silently replace full rotor equality with agreement on a restricted query footprint. Do not claim a classification of reachable states or of the complete operational input equivalence relation.

5. Keep the mathematical scope bounded.

Use additive modules with a concise correspondence report stating the exact hypotheses of each principal theorem.
Explain what this classification contributes: alternatives may change several components simultaneously, so excluding individual component or mirror-pair twins alone cannot settle determination.
Defer reflection-equivariant specialisation, mirror-pair compression, reachability, necessity or residual elimination on R, executable recovery, automatic budgets and changes to the operational pipeline. Do not begin new empirical runs, simulations, witness searches, validation, benchmark work, authorisation tokens or Addendum 4.
If a proposed converse fails, report the precise obstruction and retain any valid construction and uniqueness results. Do not weaken the conclusion silently or move it into a hypothesis.

6. Verify and report.

The reviewed baseline has 4,578 named signatures and 8,375 kernel records. Protect all 44 existing evidence archives, containing 285 tracked files, including `docs/m6_certified_twin_evidence`, before any verification write.
Run the established verifier into a fresh destination, prove inclusion and identity of all prior signatures and kernel records, check standard foundations, rehearse the destination refusals on scratch, and reproduce the root verifier on a fresh scratch replica with byte comparisons. Include the correspondence checker’s failure-exit negative control. Report actual counts and every failed verification attempt honestly.
Preserve frozen files and previous evidence byte for byte. Commit only explicit authorised paths on the new branch, without pushing or amending earlier commits. Give the resulting commit, proof scope, remaining gaps, verification results and an accurate account of who performed the work.
