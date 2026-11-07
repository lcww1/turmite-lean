# Commission — bounded milestone proving the finite-projection and bounded-return reduction for the blank trajectory (recorded verbatim)

Received 2026-11-06 (the orchestrating session's clock: about 23:53 GMT); recorded 2026-11-07 00:12:45 GMT, before any other work of the milestone, with branch `lean/m6-finite-projection-2026-11-07` checked out at commit 78ad21a3a98972aeda434f97803fe3437185a3c6. The milestone's agent confirmed that commit as HEAD on branch `lean/m6-finite-projection-2026-11-07` at 2026-11-07 00:11:38 GMT (the unfiltered working tree, `git status --porcelain`, showed exactly 17 lines, all untracked: the author's pre-existing `backups/` and sixteen `docs/postrelease_*` entries; none of `docs/m6_finite_projection_instruction_verbatim.md`, `docs/m6_finite_projection_report.md` and `docs/m6_finite_projection_evidence` existed). The commission's dedicated branch was created by the orchestrating session, not by the milestone's agent: after its own preflight (HEAD `78ad21a3a98972aeda434f97803fe3437185a3c6`, 17 porcelain lines, the destinations absent) it created `lean/m6-finite-projection-2026-11-07` from that commit (the HEAD of `lean/m6-finite-reduction-audit-2026-11-06`) at 2026-11-07 00:02:51 GMT, because the permission classifier had refused the branch commands of the previous milestones' agents; the milestone's agent ran no branch command. The record was written in the milestone's scratch directory at 00:12:45 GMT and placed in the repository with one `cp`. The commission text below is appended by `cat` from the file supplied by the orchestrating session (70 lines, sha256 f41dd4c103da5f413d1cb24c99b9d757532d87e3231332587608fa247e9a4870), not retyped.

---

Begin a bounded Lean milestone: prove the finite-projection and bounded-return reduction for the blank trajectory.
Work in `/Users/liamwelsh/Claude/turmite-lean` from reviewed baseline `78ad21a3a98972aeda434f97803fe3437185a3c6`. Confirm HEAD and the unfiltered working tree, preserve the author’s untracked material, create a dedicated branch, and record this commission verbatim with the clock time before substantive work.
Preserve frozen M6 files and every existing evidence archive. Keep `/Users/liamwelsh/Claude/vant-hunts` and `/Users/liamwelsh/Claude/Turmites` untouched. No empirical run, trajectory evaluation, synthetic witness, extraction, validation rerun or Addendum 4 work is authorised.
The mathematical target is the bounded-representative theorem L8 and the bounded semantic characterisation L9 in Appendix C of `docs/m6_finite_reduction_audit_report.md`. This milestone does not implement the recovery procedure P or establish operational achievement (c).

1. Append the review clarifications.

Append a labelled correction to the finite-reduction audit report, preserving its existing bytes as an exact prefix:

* L9 formalises the bounded semantic characterisation of Λ. It does not by itself formalise Theorem F’s terminating recovery procedure, finite exploration, candidate enumeration, pointwise comparison or footprint determinism.
* Replace the interpretation of U1’s “no computable procedure exists” with “no computable implementation under the present representation has been supplied”; no impossibility theorem was proved.
* Clarify that the fuelled rule is not an authenticity test. It returns none when it has not completed with a singleton; no blanket rejection theorem for inauthentic inputs is claimed.

Retain the distinction between M1/M2 and computable implementation. The semantic theorems commissioned below do not require adopting an operational access-policy interpretation.

2. Prove the visited-set foundations.

Derive from the genuine walker:

* An unvisited cell retains its start symbol.
* Visitedness is monotone.
* The visited set at each finite time has a finite presentation.
* The origin-containing closure property L2, using the walk’s actual path.
* Origin membership at positive returns.
* The authentic-lookup closure consequence L2b, if useful for the later exploration milestone.

Keep the convention exact: stepping at a cell marks the cell being left; merely arriving does not.
These are semantic theorems. Do not introduce a supplied exhaustive visited-set list as an input to a claimed recovery operation.

3. Define and prove the finite projection.

For a finite cell set D, retain:

* Full symbols on D.
* Head position and heading.
* Visitedness on D.
* Counter parity on every physical edge incident to D, including boundary edges.

Give an explicit finite representation. Justify identifying the two half-edge representatives using actual counter cross-consistency. Prove that the incident physical-edge set has at most four times the number of cells in D.
Prove that equal projections have equal next projections while the head lies in D. Handle an exit explicitly; do not consult an unknown symbol outside D.
Prove the before-departure defaults: outside D the symbols remain their initial values, visitedness is false, and counters on edges not incident to D are zero.
Derive the advertised bound on running projected states:
S(m) = m · 2^(7m + 2).
Do not assume a finite-state encoding, its cardinality, cross-consistency, commutation or a pigeonhole conclusion as hypotheses. Prove the necessary facts using the existing dependencies. If the advertised bound has a mathematical obstruction, report it explicitly rather than silently weakening the theorem.
Defining this mathematical transition is authorised; evaluating a trajectory or implementing the end-to-end search is not.

4. Prove return recognition, departure and bounded representatives.

Use the reviewed first-return results to prove that origin encounters with the correct heading are exactly return times. Use the axis-edge counter parity to recognise odd returns; no extra phase bit or supplied index is needed.
Prove that first departure from D excludes every later return with visited set exactly D. Include the pending arrival itself.
Prove L8, with the bound and all conclusions intact: every blank return has a representative return within S(m) with the same index parity, full symbol field, full visited set and crossing parity at every half-edge.
The proof must transport repetition of the complete projection, not repetition of rotors alone. Derive equality outside D from the before-departure facts.
Handle the zero return and empty set explicitly. If the public statement uses a list L, handle duplicates and show why its length gives the advertised conservative bound.
Do not infer a bound on the original return time or index.

5. Prove the bounded semantic characterisation.

Define Λ with the exact permitted-data target from the audit: all odd blank returns realising the same stored record and the same restricted rotor and visitedness oracle functions, with the requested crossing-parity label.
Prove L0 and L9. Preserve L9’s lack of an authenticity hypothesis: a compatible return supplies the needed semantic facts when one exists.
Derive preservation of the entire record through `observeArcs_eq_stageRecord`, including both timestamps and the dependent N and π fields. Treat the restricted oracle domains explicitly.
State clearly that L9 still contains semantic compatibility conditions. It is not an implemented finite test for those conditions, nor a finite-query recovery theorem.

6. Verify, report and stop.

Use additive modules. Preserve every existing definition and theorem statement. Limit integration edits to necessary imports, generated statements and the established verifier registration and protection changes.
Before any verifier write, protect all 46 existing archives, including `docs/m6_reflection_changes_evidence`. Run the established refusal rehearsal on a scratch replica and the verifier into a fresh destination. The baseline is 4,727 named signatures and 8,549 kernel records; prove inclusion without changes. Verify all 307 existing archive files unchanged and reproduce the established scratch root-verifier comparison.
Do not use placeholders, new axioms or unreviewed execution shortcuts. Report every verification attempt accurately.
Write a concise correspondence report identifying the proved statements, exact hypotheses, state-count argument and remaining obligations. Distinguish this semantic reduction from the future exploration, finite record-comparison and operational transcript milestones.
Commit only authorised paths, without pushing or amending earlier commits. Report the commit, verification results and precise remaining gaps.
Stop before the recovery procedure, the optional spatial-carrier lemmas, empirical execution, residual determination or non-determination claims, and Addendum 4.
