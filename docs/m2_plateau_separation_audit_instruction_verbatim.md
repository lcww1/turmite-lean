# Commission — paper-only audit of return-data separation within a plateau (recorded verbatim)

Received 2026-11-25 23:36:11 GMT (the session record's stamp on the author's message: 23:36:11.697Z). The message consists of pasted text only, with no typed words: one text block of 12,583 characters, made of two blank lines, the harness's opening pasted-content tag, 207 lines of text, the closing tag and a final line break; it has no code fence. The 207 lines between the tags are reproduced below the rule, exactly as recorded (12,559 bytes with their final line break, sha256 `eca3e453982f3448a2b91735ea5cb243abb099283bc4da1650255b7048324dd2`); the harness's tags are not part of the text and are not reproduced. The session extracted the message by script from its own session record; it did not retype it. Everything above the rule is the session's own header; everything below it is the instruction. Recorded 2026-11-25 23:37:58 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before the work: before any report was touched, before any Lean source, theorem statement or review file was opened in this round, and before the brief for the subagent was written. What preceded this record is disclosed here. (1) The session's part so far. It orchestrated the previous milestone (the plateau reduction, commit `f0f5a9ca940f980b51dc50a51460be5b7a199099`, made by its subagent on its go-ahead) and handed back at 23:07:51 GMT today. It took no part in the Codex review of that milestone which this commission reports and had seen none of its material when this record was written. (2) Thought. On reading the commission the session planned the round: the two append-only corrections first; then a paper investigation in which one subagent makes a blind first pass, the session writes its own note before reading that pass, and the two are reconciled; one local commit. It has formed no view yet on which of the three outcomes the investigation will reach. (3) Context. The session's context was last compacted at 07:42:33 GMT today (the stamp of the summary record); it holds a summary of what came before and everything displayed to it since, which includes the whole previous milestone. With this commission the harness displayed to it, as with every message, the index of the session's own notes and the project notes of the `Turmites` application tree; the session itself opened nothing in that tree. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the `Turmites` or `vant-hunts` trees. At 23:36:59 the first clock reading, with the state: HEAD `f0f5a9ca940f980b51dc50a51460be5b7a199099`, the expected baseline, on `lean/m2-plateau-reduction-2026-11-25`; an unfiltered working tree of 17 untracked entries, all the author's (`backups/` and sixteen `docs/postrelease_*` entries; 1,514 files when listed one by one); nothing staged; no tracked file differing from HEAD; 6,034 tracked files; the toolchain file reads `leanprover/lean4:v4.34.1`. In the same command the extraction described above. Then the first entry of the session's clock log (23:37:14) and the baseline lists, hashed between 23:37:14 and 23:37:22: the 6,034 tracked files; the 99 tracked directories under `docs`, with 5,389 tracked files; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. At 23:37:28 (the reflog's time) the branch `docs/m2-plateau-separation-audit-2026-11-25` was created from that baseline, alone in its command; the date in its name is the commission's and is the actual date. One further command read, from the session's own record, the stamps of its compactions and of its messages of the day, confirmed the branch, counted 91 local branches, 4 tags and no stash, found the repository instructions `AGENTS.md` unchanged (sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), found no path under `docs` with this commission's stem, and listed the names and sizes of the files in the review folder that the commission names (nothing in it was opened). No command of the session failed before this record. Everything below the rule is the commissioned text exactly as recorded.

---

Commission: paper-only audit of return-data separation within a plateau

Work in /Users/liamwelsh/Claude/turmite-lean on the M2 MacBook Air.

Expected baseline:
f0f5a9ca940f980b51dc50a51460be5b7a199099
lean/m2-plateau-reduction-2026-11-25

The objective is to advance determination on R by investigating whether distinct odd returns within one visited-set plateau must have different permitted data. Do not merely repackage the plateau reduction or propose a polynomial bound as if that established injectivity.

This commission authorises documentation corrections and a paper investigation only. It does not authorise Lean implementation, compilation, verification runs, further stage evaluation, empirical work or Addendum 4.

1. Baseline and preservation

Confirm HEAD and the unfiltered working tree. Preserve all pre-existing work and untracked material. If HEAD differs from the expected baseline, report the discrepancy without resetting or switching away from someone else’s work.

Create a dedicated local branch from the confirmed baseline. Record this commission verbatim with a time obtained from the clock before beginning the work.

Preserve byte for byte:
- every existing Lean source, definition and theorem statement;
- frozen M6 documents, plan, validator, outputs, transcripts and hash lists;
- all existing evidence archives and verification outputs;
- toolchains, dependencies and build scripts.

Do not access or modify the vant-hunts or Turmites reference trees, contact the M5, fetch sources, change GitHub settings or push.

The authorised existing-file changes are append-only corrections to:
- /Users/liamwelsh/Claude/turmite-lean/docs/m2_growth_clock_integration_report.md
- /Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_reduction_report.md

Create a new instruction record and paper report under docs, using the stem m2_plateau_separation_audit. Small new preservation/citation evidence files are allowed if useful; do not duplicate historical archives.

2. Append the review corrections first

(a) Endpoint order.

Append to the growth-clock integration report the qualification missing from section 3.2, step 2: the argument concluding V_a = V_b requires a ≤ b, where

a = tour(H4 m) + 1,
b = tour(H4(m+1)).

Treat the empty case separately: a > b gives zero gap, not an established equality between those endpoint visited sets. Distinguish the singleton and proper-interval cases. Cite the reviewed plateau lemmas, which already handle these cases correctly.

(b) Exponent-zero scope.

Append to the plateau report a correction to the unqualified “open at every exponent” wording, including the corresponding docstring in Polynomial.lean. Leave that Lean file unchanged.

TimeAreaBound 0 is false: its definition would give a constant K such that t ≤ K for every natural t; taking t = K+1 contradicts it. This is symbolic arithmetic, not stage evaluation.

State that the commissioned existential equivalences concern exponents at least one. The correction does not change any proved theorem or establish a positive-exponent polynomial bound. Do not replace the overstatement with an unsupported claim that every individual positive-exponent case is open.

(c) Earlier audit bookkeeping.

In the growth-clock report’s appendix, record the previously disclosed correction to the earlier nanoda partition: 417 new, 806 library and 2,543 core declarations, total 3,766. The total and proof-checking result are unchanged. Do not edit the archived README.

Record the independent Codex review accurately. Codex rebuilt the 167-module plateau dependency closure, regenerated all 106 new kernel records, obtained the byte-identical export and independently ran nanoda successfully on 3,685 declarations. Codex found no defect in the Lean results and checked the exponent-zero counterstatement in an isolated review file.

The review’s JSON is available read-only at:
/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/plateau-review-f0f5a9ca-20261125/RESULT.json

Distinguish reading that evidence from reproducing its checks. Do not rerun them.

3. Fix the mathematical question precisely

Use the existing definitions unchanged:

σ_i = lapIter i blank
V_i = visitedIter i blank emptyVisited
T_i = the reviewed blank return time

a_m = Plateau.firstReturn m
b_m = Plateau.lastReturn m
D_m = Plateau.footprint m

BlankReturnDataEq i j consists of:
- V_i = V_j;
- equality of the complete rotor fields;
- equality of the complete stage records, including their dependent fields and reviewed timestamps.

The principal paper target is:

For every m ≥ 1 and odd returns i < j with
a_m ≤ i < j ≤ b_m,
if the complete rotor fields at i and j agree, then

stageRecord σ_i V_i ≠ stageRecord σ_j V_j.

Investigate this statement; do not assume it or weaken it silently.

Explain on paper how this target relates to OddBlankReturnDataInjective and the reviewed determination equivalence. Derive common visitedness from plateau membership. Conversely, derive common plateau membership from any hypothetical distinct odd equal-data pair. Keep the zero-return and index-order conditions explicit.

An equivalence with the open determination target is a reduction, not a solution.

4. Start from the existing chronological witness

Read the relevant theorem statements and proofs directly, especially:
- plateau_correspondence;
- equal_visited_same_plateau and odd_collision_same_plateau;
- returns_label_separation;
- extremal_single_visit;
- returns_even_cell_raised and returns_changed_even_cell;
- corner_avoidance;
- the actual-return classification of admissible changes;
- the stored-state recovery and anchor results needed for the argument.

Follow directly needed dependencies. Prefer current declarations to historical report summaries.

For equal endpoint rotor fields at i < j, the reviewed results force a cell that is even at i, is raised by one at j, and, in the stronger interval theorem, is departed exactly once during [T_i,T_j).

Retain the strongest useful witness information, including its interval geometry and exact departure count. Do not discard it immediately into the weaker statement “some labels differ.”

Determine whether one can prove that at least one such witness forces a difference in the complete stored record. Examine:
- parity recoverable on the current and next origin curves;
- exchange information and visit counts;
- stored fossil parity on its exact domain;
- geometry and companion fields that might change even when the witness’s parity is not directly stored.

For each proposed route, identify the precise field, domain and timestamp through which the change becomes observable. Under an assumed record equality, derive domain identifications before comparing dependent values.

An existential changed-cell witness and an existential observable cell are not automatically the same cell. State the quantifiers of every proposed observability lemma.

5. Test the obstruction rather than assuming it away

If the witness can evade all reviewed observation rules, describe exactly what remains possible.

Translate the chronological witness into restrictions on the admissible difference between the two actual returns. Determine which restrictions are:
- already consequences of the certificate and record equations;
- already known chronological restrictions;
- genuinely added by the proposed plateau argument;
- still unsupported.

Check the interaction with reflection, axis anchors, corner avoidance and the reviewed run constraints only where they contribute to this witness problem.

In particular:
- A corner of the interval’s departure footprint need not be a corner of the full common visited set.
- Do not iterate corner deletion without proving that the required hypotheses survive.
- A fixed visited set does not freeze origin curves, companion curves or component identities through the interval.
- Equal endpoint rotors do not imply unchanged intermediate rotors.
- Do not assume a component persists throughout a plateau or cannot re-form later.
- Do not assume every residual component is all-odd. The stage-13 construction and its reachability exclusion do not classify every possible collision.
- Full symbol-field injectivity and crossing-label separation do not by themselves imply permitted-data injectivity.

A certified alternative is not an actual second blank return. If using an abstract symbolic obstruction, state exactly which axioms it satisfies and which actual-history obligations remain absent. Do not label it a counterexample on R.

6. Determine what the plateau clock actually adds

Identify every step that uses a newly integrated growth-clock identity rather than equal visitedness or previously available confinement.

Test whether the clock supplies a qualitative constraint on the chronological witness or its observation. If it supplies only an interval description and a duration bound, say so plainly.

Neither exponential nor hypothetical polynomial duration bounds alone establish return-data separation. Do not assume determination, reconstruct the actual index as an input, or use an unknown parity label as supplied data.

Compare any proposed missing lemma with the earlier collision, residual-component and reachability analyses. Cite the earlier obstruction if this route reaches it again. Renaming an existing gap is not new progress.

7. Required outcome

Give one of these outcomes, with a complete justification:

A. A paper proof of the principal separation statement, with all hypotheses and dependencies explicit.

B. A strictly weaker new consequence for actual blank-return collision candidates, together with an exact explanation of what it excludes and what remains possible.

C. A precise obstruction to this proof route, identifying the first unsupported implication and why the plateau results do not discharge it.

Do not force a positive verdict. If a stronger theorem fails or remains unproved, preserve that fact in the report rather than replacing it without notice.

If there is a genuine advance, propose one sharply stated next Lean theorem, with its exact premises and a proof dependency outline. It must not smuggle determination or witness observability into a hypothesis presented as already proved.

If no advance is found, recommend the next genuinely different dynamical question and explain why it is different. Do not recommend another equivalence-only milestone merely to produce a formalisation target.

8. Evaluation and execution boundary

Allowed:
- reading existing source, reports and evidence;
- symbolic paper deductions at variable indices;
- read-only repository inspection;
- hashing, byte-prefix checks and citation checks;
- writing the authorised documentation.

Not allowed:
- constructing or evaluating any additional concrete blank stage, by hand or machine;
- replay, simulation, enumeration, solver searches or empirical measurements;
- Lean probes, builds, verifiers, nanoda reruns, #eval or #reduce;
- edits to mathematical source or existing evidence;
- operational recovery implementation, residual elimination claims without proof, or Addendum 4.

Existing concrete-stage theorems may be cited as established results. Do not extend their calculations.

9. Report and completion

Keep the main report concise; put detailed derivations in an appendix. Include:
- the exact principal target;
- a table of load-bearing implications and their status;
- a field/domain/timestamp analysis of proposed observability;
- what the plateau clock contributes beyond older results;
- the verdict and smallest remaining gap;
- one justified next target, if any.

Separate kernel-checked inherited statements, new paper proofs, conditional claims and conjectures. Give declaration names and source locations for load-bearing citations.

Verify the old report bytes remain exact prefixes, all other existing tracked files are unchanged, and the pre-existing untracked material is preserved. Report checks actually reproduced separately from evidence merely read.

Make one local commit containing only the authorised paths. Do not amend earlier commits, push, tag or change the default branch.

Proceed within this commission without intermediate approval requests for routine reversible work. If an actual tool refusal prevents an authorised action, preserve the prepared result and report the refusal without attempting a bypass.

Stop after the paper report and local commit. Do not begin the proposed Lean milestone.
