# Commission — investigate the residual-component target at stage 13 in Lean (recorded verbatim)

Received 2026-11-19 19:02:05 GMT (the session transcript's stamp on the author's message: 19:02:05.822Z). The message is one text block of 10,735 characters, recorded without any pasted-content marking; it begins with the words "push it; then, investigate the residual-component target at stage 13 in Lean". The whole message is reproduced below the rule, exactly as recorded (196 lines; the extraction added the final line break). Recorded 2026-11-19 19:05:49 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any new stage calculation by a command, before any scratch evaluation, and before any Lean code or text of the milestone other than this header was written. What preceded this record is disclosed here. (1) The push. On the words "push it" the session first pushed the reviewed stage-11 commit: after a read-only preflight at 19:03:21 (HEAD `a22ca04e6b083bc6741145ba0144d26ae212906d` on `lean/m6-stage11-residual-components-2026-11-18`; an unfiltered working tree of 17 untracked entries, all the author's, nothing staged, no unstaged change, no stash; 82 branch heads on the remote, whose default branch was the stage-7 branch at `3faac026e20862a7eb5b15ef8b9a8aa6242296f4`), one `git push` of that one branch by explicit refspec, alone in its command, without tags and without force; verified at 19:03:39 (83 heads on the remote, the one new line being that branch at `a22ca04e…`; the remote tags and the default branch unchanged; every local head equal to its remote head). (2) Thought. On reading the commission the session planned the round, recalled the general form of the lap update (a stage field plus the increment of its visit counts) without computing a value, and wondered, without any calculation, whether the new periods would be much longer. It took ONE step of stage calculation: from the reviewed cell list of the stage-11 period and the reviewed stage-11 visited set (the 34 cells of the box [−3, 2]² without (2, −1) and (2, 0)) it noted that every cell of the stage-11 period is already visited, so that lap 11 would leave the visited set unchanged (V₁₂ = V₁₁). It determined nothing else about stage 12 or a later stage — no symbol at any cell, no rotor, itinerary, period or visit count — and formed no expectation about the verdict. (3) Context. The session carried out the stage-11 milestone on 2026-11-18 and 2026-11-19 and its context holds that work (the reviewed stage-10 and stage-11 fields, the two frozen periods, the visited sets, the sixteen odd cells off Γ₁₁ and their exclusion); its notes say that it had not considered what lap 11 gives. With this message the harness displayed no file to the session; with the author's preceding message (the acceptance note of 18:57:42) it had displayed the session's own notes index, which holds the stage-11 result and the author's sentence about a next investigation at stage 13, and no fact about stage 12 or a later stage. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees, and none touched the two retained stage-9 scratch replicas. At 19:03:06 the first clock reading; the same command created a new scratch folder and extracted the message by script from the session transcript's record into a new scratch file (the script refuses to overwrite; 196 lines, 10,773 bytes, sha256 `1dd8bd3c87ff0911b0248c24d97e3ad800194a75a97ffae4bb283e44191699aa`). Then the push as in (1). The session displayed its baseline-hashing script and that script's previous output, and derived this round's clock helper and baseline script from the previous ones by `sed`. Between 19:03:59 and 19:04:06 the baseline was hashed: the 5,182 tracked files; the 93 tracked directories under `docs`, listed afresh from the repository, with 4,579 tracked files (the 4,520 lines of the previous list all present, the 59 new ones being the stage-11 residual-components evidence); and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. This hashing reads the bytes of every tracked file and displays none. Seven Finder `.DS_Store` files inside seven of those directories are not tracked and are in none of the tracked lists. A further command listed the 70 archive directories that the verifier will protect after this milestone's edit (the 69 of its present list, read from `scripts/verify_parity.sh`, and the stage-11 evidence directory; 895 tracked files). HEAD was `a22ca04e6b083bc6741145ba0144d26ae212906d`, the expected baseline named in the commission, with the working tree as in (1), 83 local branches and 4 tags; no tracked path has "stage12", "stage13", "stage14" or "stage15" in its name, in either letter case. At 19:04:39 the first entry of the session's clock log was written. At 19:04:41 (the reflog's time) the branch `lean/m6-stage13-residual-components-2026-11-19` was created from that baseline, alone in its command. The next command confirmed the branch and displayed the session's record-composing script of the previous milestone; the one after it checked that the record, report, evidence and module paths of this milestone were unused. The repository instructions `AGENTS.md` have 99 lines and the sha256 recorded in the previous milestones' headers (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`). No command of the session failed before this record. Everything below the rule is the message exactly as recorded.

---

push it; then, investigate the residual-component target at stage 13 in Lean, from the reviewed stage-11 baseline. This is a bounded proof milestone. Preserve frozen M6 files and stop before empirical runs or Addendum 4.

1. Baseline and preservation

Work in /Users/liamwelsh/Claude/turmite-lean.

Expected HEAD:
a22ca04e6b083bc6741145ba0144d26ae212906d

This is the reviewed stage-11 milestone, parent 86fff8ba.

Confirm HEAD and the unfiltered working tree. If they differ from the expected baseline, report the difference without resetting, cleaning or overwriting anything.

Create a dedicated local branch, preferably:
lean/m6-stage13-residual-components-2026-11-19

Record this commission verbatim with a fresh clock reading before any new stage calculation or implementation.

Keep existing mathematical definitions and theorem statements unchanged, particularly AllOddCornerFreeResidual and BlankResidualOccurrence. Preserve all existing evidence archives and author-owned untracked material.

Do not modify or execute anything in:
- /Users/liamwelsh/Claude/vant-hunts
- /Users/liamwelsh/Claude/Turmites

All frozen M6 documents, plans, tools, manifests, dumps, run outputs, transcripts and hash lists remain untouched. Leave the two retained stage-9 scratch replicas alone.

2. Target and acceptable outcomes

Determine, with a kernel-checked proof if possible, whether:

  ∃ p : LatticeHalfEdge, BlankResidualOccurrence 13 p

Acceptable outcomes:

A. Occurrence: exhibit an explicit half-edge and prove the unchanged target.
B. Exclusion: prove ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 13 p.
C. Unresolved: identify the exact remaining obligation and retain sound partial results without weakening the target.

Do not extrapolate from earlier stages. Stage 11 has sixteen odd cells off its origin curve; exclusion required a connected even cell for every candidate. Neither the earlier own-cell shortcut nor the stage-11 three-step obstruction is assumed to persist.

3. Precise evaluation authorisation

Unconditionally permitted:
- Reuse reviewed results through stage 11.
- Apply lap 11 to construct stage 12.
- Apply lap 12 to construct stage 13.
- Establish the authentic stage-12 and stage-13 symbol fields and visited sets.
- Inspect their frozen tilings, complete origin periods and visit counts.
- Inspect stage-13 components and the current-stage conditions of the target.

Do not initially apply lap 13.

First test the stage-13-only conditions. For a candidate component these are:
- every component cell is visited at stage 13;
- no component cell lies on Γ₁₃;
- the component avoids the mirror line;
- all its half-edges satisfy the required upper-half-plane condition;
- every component cell is odd;
- no component cell is a corner of the actual stage-13 visited set.

Only if an explicit candidate is proved to satisfy ALL these current-stage conditions may you apply lap 13 to construct stage 14. Record the candidate, the justification and the opening of this gate before proceeding. This conditional authorisation requires no further permission.

Stage 14 is permitted solely to decide the two remaining lookahead conditions for surviving stage-13 candidates:
- none of their cells lies on Γ₁₄;
- none belongs to the companion-cell collection defined at stage 14.

For this purpose you may inspect the frozen stage-14 tiling, its complete origin period, visit counts, exchange-site predicates and relevant companion components. Computing these frozen predicates does not authorise applying lap 14.

Hard boundary:
- Do not apply lap 14.
- Do not construct the stage-15 symbol field or visited set.
- Do not investigate the occurrence target at another return or search later stages.
- Do not evaluate the actual walker W or a step-by-step trajectory.
- No Golly, CPU/GPU simulation, empirical witness run, benchmark, extracted executable or external trajectory-search program.

This boundary applies to every participant and every new calculation, proof, probe, scratch file, script and negative control.

Ordinary compilation and the established verification pipeline are authorised. Describe their scope accurately: they re-check existing modules. Do not claim that all historical computations in those modules were inspected.

4. Authenticity, coverage and proof strategy

Connect every explicit stage field to lapIter at its stated index. Derive visitedness from visitedIter and the reviewed updates, not from nonzero symbol support.

For each origin trace used, establish:
- closure at a positive return to the initial directed state;
- the complete first period;
- visit counts at every cell, including outside the trace;
- correspondence with the reviewed semantic origin-curve definitions.

Use the simplest sufficient obstruction.

First consider the reviewed allOddCornerFreeResidual_own_cell lemma. If every odd stage-13 cell lies on Γ₁₃, prove this and derive universal exclusion without constructing stage 14.

If odd cells off Γ₁₃ exist, give a finite presentation covering every possible target representative, including every side of every candidate cell. Justify any deduplication or identification of components; do not assume that two representatives describe the same component.

A connected counterexample can suffice for exclusion:
- an even cell;
- an unvisited cell;
- a cell on the current origin curve;
- a corner;
- or another directly proved violation of a current-stage clause.

For example, you may adapt the stage-11 nearby-even-cell method, but derive its success at stage 13 rather than assuming the same three-step neighbourhood works.

For exclusion, one rigorously connected counterexample is enough; complete component enumeration is unnecessary.

For a positive candidate satisfying universal component conditions, prove full component coverage. A directed cycle or finite trace prefix must not silently stand in for the whole CurveConnected component. Use the reviewed graph lemmas and account for all required orientations and entry/exit states. Trace exhaustion is not exclusion.

Use whole-cell origin-curve membership, not merely membership of the representative half-edge. Use the actual visited set for corner predicates.

If the stage-14 gate opens, test the lookahead conditions on cells of the original stage-13 component. Do not replace it by a component of the stage-14 tiling.

Provide a compact condition table. Mark unused clauses “not checked—not needed for exclusion”.

5. Deliverables and interpretation

Add only the modules needed. Suggested names:
- BlankStage1213
- Stage13ResidualTarget
- a separate lookahead module only if the conditional gate opens.

Resolve name clashes without changing existing definitions.

For verdict A:
- exhibit an explicit witness and prove every conjunct;
- use blankResidualOccurrence_lower_bound_thirteen to establish that the first possible occurrence is attained, if useful.

For verdict B:
- prove universal exclusion at stage 13;
- optionally derive that any occurrence has 15 ≤ r, using the reviewed lower bound, oddness and the new exclusion.

That lower-bound proof must be symbolic. It authorises no evaluation at stage 15.

For verdict C:
- state the remaining obligation precisely;
- distinguish a mathematical obstruction from incomplete implementation or insufficient trace fuel.

Keep these conclusions separate:
- OC is already established at stage 3.
- This milestone concerns the stronger residual-component target.
- A positive occurrence establishes neither an actual collision nor failure of determination on R.
- A negative result at stage 13 does not exclude later occurrence.
- Full authentic fields may be used here; this does not establish recovery from M6’s permitted data alone.

Do not start a general zero-forcing theorem, twin-reachability investigation, collision search or determination proof.

6. Verification and evaluation-scope checks

Use the pinned repository toolchain and ordinary kernel-checked proofs. No sorry, admit, new axiom, native_decide or untrusted computation shortcut.

Before writing evidence, protect all existing archives. Use a genuinely fresh destination:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_residual_components_evidence

Limit modifications of existing files to necessary imports, verifier integration and the regenerated statement listing. Do not edit earlier reports.

The reviewed baseline has:
- 6,445 named signatures;
- 11,183 kernel records.

Require every prior signature and kernel record to remain present and unchanged. Explain additions and audit their axioms. Recompile the new modules independently and check the principal statements against their intended types.

Use meaningful fixed-index negative controls within the authorised boundary. Do not elaborate return-index mutations that could unfold unauthorised stages or lookahead. Out-of-bound examples may be checked as inert text only.

Distinguish:
- a proposed proof rejected by type mismatch;
- a timeout;
- a mathematical refutation of the mutated statement.

Do not describe these as interchangeable.

Audit all new sources of stage computation, including rejected controls and scratch probes. State which stages were constructed, which frozen curves were inspected, whether the stage-14 gate opened, and what the established verifier re-checked.

Scope-checking tools must themselves respect their declared reading boundaries. Avoid broad content scans whose coverage is later described more narrowly.

Preserve failed verification logs and report subsequent attempts honestly. Use fresh destinations as required by the existing verifier; do not erase a failure to present a clean first run.

7. Report, commit and stop

Write a concise report at:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_residual_components_report.md

Include:
- the verdict and exact principal statements;
- authentic-field and complete-trace bridges;
- candidate coverage and the decisive condition;
- the condition table where applicable;
- the highest newly constructed stage and the gate decision;
- verification and preservation results;
- brief factual deviations;
- the precise remaining mathematical question.

Keep detailed procedural logs in the evidence. Separate independently reproduced checks from evidence merely read, and do not claim a blind derivation unless the information available to each participant supports that description.

After verification, make one local commit by explicit paths. Do not push, tag, amend earlier commits, change GitHub’s default branch or remove retained scratch replicas.

Stop after the report and commit. No further stage investigation, empirical run, frozen M6 rerun, extraction, transducer modification or Addendum 4.
