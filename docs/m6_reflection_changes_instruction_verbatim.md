# Commission — bounded milestone on reflection-compatible admissible changes and their actual-return consequences (recorded verbatim)

Received 2026-11-05 (the orchestrating session's clock: about 20:02 GMT); recorded 2026-11-05 20:26:17 GMT, before any other work of the milestone, at commit 77c5b7ae9d5be23a8e15b5928378e5ae8fb17467 (confirmed as HEAD on branch `lean/m6-certificate-uniqueness-2026-11-04` at 2026-11-05 20:22:35 GMT; the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; `docs/m6_reflection_changes_evidence` did not exist). The milestone's agent could not create the dedicated branch: the session's permission classifier refused `git switch -c` and `git branch` (three attempts, 20:22–20:26 GMT). The record was therefore written in the milestone's scratch directory at 20:26:17 GMT; the orchestrating session, not the milestone's agent, created the branch `lean/m6-reflection-changes-2026-11-05` from the same commit at 21:13:10 GMT, after re-running the preflight (HEAD unchanged, 17 porcelain lines, all `??`, the evidence directory absent); the record was placed in the repository at 21:14:54 GMT, with this paragraph amended to state these facts and the commission text unchanged. The commission text below is appended by `cat` from the file supplied by the orchestrating session (73 lines, sha256 797e7e63d4d0d317cb0fbcb05b386f7f836a711c2c106872af97cd0ef83a5e7e), not retyped.

---

Begin the next bounded Lean milestone: reflection-compatible admissible changes and their actual-return consequences.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `77c5b7ae9d5be23a8e15b5928378e5ae8fb17467`. Confirm HEAD and the unfiltered working tree, preserve the author’s untracked material, create a dedicated branch, and record this commission verbatim with the clock time before implementation.
Preserve existing Lean definitions and theorem statements, all previous evidence archives, and every frozen M6 document, plan, tool, output, transcript and hash list. Keep `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` read-only.
The objective is to classify reflection-compatible certified alternatives and derive necessary conditions for alternatives that are actual returns. Reflection compatibility must not be presented as sufficient for reachability.

1. Append the provenance clarification.

Append a labelled correction to `docs/m6_certificate_uniqueness_report.md`, preserving its existing bytes as an exact prefix.
The report’s phrase “every command began with a cd” should distinguish submitted command text from the harness’s executed commands. The orchestrator’s hand-back reports that 80 submitted commands lacked a leading cd, while the transcript showed executed commands anchored to the intended directory.
Verify and attribute those counts if the transcript remains available; otherwise identify them explicitly as the orchestrator’s reported audit. Do not silently rewrite the old paragraph or alter archived evidence. This clarification does not change the mathematical result.

2. Prove certificate-label reflection and the reflection criterion for admissible changes.

Use the existing `reflectCell`, `reflectHalfEdge` and `reflectEntry` definitions. Keep their roles distinct: raw reflection reverses entry status, while `reflectEntry` selects the entry-preserving representative.
For a reflection-invariant symbol field and a certificate with an arbitrary origin label, derive reflection invariance of its label function. Use the reviewed uniqueness theorem or its labels-only form. Derive the reflected cell equation and origin condition; do not assume label symmetry.
Keep visited-set reflection hypotheses only where needed. In particular, uniqueness allows different visited-set parameters, and the labels-only theorem does not use visitedness.
For an admissible change δ of a reflection-invariant field σ, prove the exact criterion:
`ReflInvariant (changedField σ δ)` holds if and only if
`δ (reflectHalfEdge q) = δ q` for every half-edge q.
Retain the base certificate premise needed for the converse. Derive the equivalent formulation with `reflectEntry` from cross consistency.
Prove that reflecting an admissible change preserves admissibility under the appropriate field and visited-set symmetry hypotheses. Derive the symmetry of the three core cell classes, including the next-stage companion cells.
Specialise `classification_iff` at origin label 1 to reflection-invariant alternatives. Keep equality of the full rotor fields, the full stage records and the visited sets explicit. Do not replace these assumptions with agreement on a finite query footprint.

3. Prove the single-component exclusion and symmetric-pair construction.

First prove the geometric separation needed here: a component that does not meet the mirror line cannot contain its reflected component representative. Derive this from the lattice geometry and connectivity, for example by preservation of the half-plane along a connection avoiding the line. Do not assume the desired component distinctness or an unproved convexity property.
For a reflection-invariant σ, a reflection-invariant V and `StageAnchorFree σ V p`, derive anchor-freeness of the reflected component.
Define the paired label change using the reviewed membership indicators:
δ_pair(q) = memInd σ p q + memInd σ (reflectHalfEdge p) q.
Prove admissibility and reflection invariance. Under the derived distinctness condition, prove that it changes the label on each member of the pair by 1 and vanishes off their union. Account explicitly for the self-mirror case: adding an indicator to itself cancels; it must not be reported as a label flip.
Apply the simultaneous-change construction to obtain a reflection-invariant certified alternative with:

* the same full rotor field, tiling, visited set and stage record;
* the stated label formula at every half-edge;
* a symbol field different from the original.

For a component avoiding the mirror line, prove that this paired change vanishes on every component meeting the line, so it preserves the original certificate’s labels there.
Use the reflection criterion to show that the single-component twin of a component distinct from its mirror is not reflection-invariant. This is an exclusion by symmetry, not a reachability classification.

4. Connect the classification to actual returns.

For two possibly different reflection-invariant block-aligned starts, at possibly different odd return indices, assume equality of their stored records, full rotor fields and visited sets.
Using their actual crossing-parity certificates, derive the admissible change given by the difference of their actual history labels. Prove:

* the second stage field is exactly the changed first field;
* the change is reflection-invariant;
* the change vanishes on components meeting the mirror line, using the reviewed axis-zero theorem and handling the origin component separately.

Keep both original starts and absolute return indices visible throughout. Do not restart either process at its current stage. Derive certificate and visited-set transports from the supplied equalities.
Provide the same-blank-start specialisation without asserting that two distinct matching returns exist.
For an emitted `traceDX` request at a return of a reflection-invariant block-aligned start, derive the hypotheses of item 3 from the reviewed request-localisation and certified-twin results. Obtain the symmetric certified alternative and the single-component exclusion, including the blank specialisation.
Keep the recorded answer distinct from the actual crossing label. Require answer correctness only for any optional conclusion phrased using that recorded answer. Do not assume request existence, and do not claim that the symmetric alternative is an actual return.

5. Preserve the scope boundary.

Use additive modules and a concise correspondence report listing the exact hypotheses of each principal theorem.
Distinguish:

* the complete reflection-compatible certificate classification;
* necessary constraints on differences between actual returns;
* conditional symmetric alternatives associated with emitted requests;
* the still-unproved reachability of those alternatives.

The classification must allow simultaneous changes on multiple mirror orbits. Excluding individual paired twins alone does not settle determination on R.
Defer operational changes, cache or vector integration, executable extraction, automatic budgets, residual elimination and necessity claims on R. Do not run trajectories, empirical validation, simulations, witness searches or benchmarks, and do not begin Addendum 4.
If a proposed theorem fails, report the exact obstruction. Do not turn its conclusion into a hypothesis or silently weaken its scope.

6. Verify and report.

The baseline contains 4,664 named signatures and 8,480 kernel records. Protect all 45 existing archives containing 296 tracked files, including `docs/m6_certificate_uniqueness_evidence`, before any verification write.
Run the established verifier into a fresh destination; verify inclusion and identity of every prior signature and kernel record; check standard foundations and archive preservation. Rehearse destination refusals in scratch, and reproduce the root verifier on a fresh scratch replica with byte comparisons.
Retain correspondence checks that exit nonzero on failure, with a deliberate altered-input negative control. Report every failed verification attempt honestly and report the actual rehearsal count.
Commit only explicit authorised paths on the new branch, without pushing or amending earlier commits. Give the resulting commit, exact proof scope, remaining gaps, verification results and accurate attribution.
