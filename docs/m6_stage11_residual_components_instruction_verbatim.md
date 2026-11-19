# Commission — investigate the residual-component target at stage 11 in Lean (recorded verbatim)

Received 2026-11-18 22:09:10 GMT (the session transcript's stamp on the author's message: 22:09:10.042Z). The message consisted of the typed words "push it; then:" followed by one pasted block. The block has 171 lines and no code-fence line; its first line begins "Investigate the residual-component target at stage 11 in Lean". The whole block is reproduced below the rule, exactly as pasted. Recorded 2026-11-18 22:12:48 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any new stage calculation by a command, before any scratch evaluation, and before any Lean code or text of the milestone other than this header was written. What preceded this record is disclosed here. (1) The push. On the typed words the session first pushed the reviewed stage-9 commit: after a read-only preflight at 22:10:27 (HEAD `86fff8ba54755d3314eb377f40ee580d590e600b` on `lean/m6-stage9-residual-components-2026-11-18`; an unfiltered working tree of 17 untracked entries, all the author's, nothing staged, no stash; 81 branch heads on the remote, whose default branch was the stage-7 branch at `3faac026e20862a7eb5b15ef8b9a8aa6242296f4`), one `git push` of that one branch by explicit refspec, alone in its command, without tags and without force; verified at 22:10:48 (82 heads on the remote, the one new line being that branch at `86fff8ba…`; the remote tags and the default branch unchanged; every local head equal to its remote head). (2) Thought. On reading the commission the session planned the round. It took one step of stage calculation and stopped: from the reviewed stage-9 results (the frozen stage-9 traversal passes each cell of `blankEast` once; `blankStage9` is 3 there) it began to form the stage-10 symbol on `blankEast` (3 + 1 in `Fin 4`). It determined nothing else about stage 10 or a later stage — no other symbol, no rotor, itinerary, visit count or visited set — and formed no expectation about the verdict. (3) Context. The session carried out the stage-9 milestone earlier the same day and its context holds that work (the reviewed stage-8 and stage-9 fields and the frozen stage-9 traversal); its notes say that it had not considered what lap 9 gives. With this message the harness displayed no file to the session. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees, and none touched the two retained stage-9 scratch replicas. At 22:10:09 the first clock reading, with a listing of the session's own record of the previous push. Then the push as in (1). At 22:11:01 the pasted block was extracted by script from the session transcript's record of the message into a new scratch file (the script refuses to overwrite; 171 lines, 10,443 bytes, sha256 `d45d0b4210af50fe97940fa552ba064d4e56a799f7d7ddafc28aa798e57efab5`), and a new scratch folder received four helper scripts of the previous milestone, two of them then adapted by `sed`; the session displayed its baseline-hashing script. At 22:11:22 the first entry of the session's clock log was written. Between 22:11:30 and 22:11:37 the baseline was hashed: the 5,119 tracked files; the 92 tracked directories under `docs`, listed afresh from the repository, with 4,520 tracked files (the 4,481 lines of the previous list all present, the 39 new ones being the stage-9 residual-components evidence); and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone. Seven Finder `.DS_Store` files inside seven of those directories are not tracked and are in none of the tracked lists. HEAD was `86fff8ba54755d3314eb377f40ee580d590e600b`, the expected baseline named in the commission, with the working tree as in (1), 82 local branches and 4 tags; no tracked path has "stage10", "stage11", "stage12" or "stage13" in its name, in either letter case. At 22:11:42 (the reflog's time) the branch `lean/m6-stage11-residual-components-2026-11-18` was created from that baseline, alone in its command. The next command confirmed the branch and that the record, report and evidence paths of this milestone were unused, and displayed the session's record-composing script of the previous milestone. The repository instructions `AGENTS.md` have 99 lines and the sha256 recorded in the previous milestones' headers (`7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`). No command of the session failed before this record. Everything below the rule is the pasted block exactly as pasted.

---

Investigate the residual-component target at stage 11 in Lean, from the reviewed stage-9 baseline. This is a bounded proof milestone. Preserve frozen M6 files and stop before empirical runs or Addendum 4.

1. Baseline and preservation

Work in /Users/liamwelsh/Claude/turmite-lean.

Expected HEAD:
86fff8ba54755d3314eb377f40ee580d590e600b
(stage-9 residual components, parent 3faac026).

Confirm HEAD and the unfiltered working tree. If they differ from the expected baseline, report the difference without resetting, cleaning or overwriting anything.

Create a dedicated local branch for this milestone. Record this commission verbatim with a fresh clock reading before any new stage calculation or implementation.

Keep all existing mathematical definitions and theorem statements unchanged. In particular, reuse the exact existing definitions of AllOddCornerFreeResidual and BlankResidualOccurrence.

Preserve every existing evidence archive and all author-owned untracked material. Do not modify or execute anything in:
- /Users/liamwelsh/Claude/vant-hunts
- /Users/liamwelsh/Claude/Turmites

All frozen M6 documents, plans, tools, manifests, dumps, run outputs, transcripts and hash lists remain untouched. Leave the two retained stage-9 scratch replicas alone.

2. Target and verdict

Determine, with a kernel-checked proof if possible, whether:

  ∃ p : LatticeHalfEdge, BlankResidualOccurrence 11 p

The acceptable outcomes are:

A. Occurrence: exhibit an explicit half-edge and prove the unchanged target.
B. Exclusion: prove ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 11 p.
C. Unresolved: identify the exact remaining obligation and preserve the partial results without weakening the target.

Do not assume the negative pattern from stages 5, 7 and 9 continues. Stage 9 already required a different origin loop, so derive the new geometry from the authentic fields.

3. Precise evaluation authorisation

Bounded Lean proof calculations are authorised as follows.

Unconditionally permitted:
- Reuse the reviewed results through stage 9.
- Apply lap 9 to construct stage 10.
- Apply lap 10 to construct stage 11.
- Establish the authentic stage-10 and stage-11 symbol fields and visited sets.
- Inspect the frozen tilings at stages 10 and 11: complete origin periods, visit counts, components and the stage-11 conditions of the target.

Do not initially apply lap 11.

First test the stage-11-only conditions. These are the current-stage parts of the unchanged target:
- every cell of the component is visited at stage 11;
- no cell of it lies on Γ₁₁;
- it avoids the mirror line and has the required upper-half-plane property;
- every cell of it is odd;
- none is a corner of the actual stage-11 visited set.

Only if an explicit candidate is proved to satisfy all these current-stage conditions may you apply lap 11 to construct stage 12. Record that gate and its justification before proceeding. This conditional authorisation requires no further permission.

Stage 12 is permitted solely to settle the two remaining lookahead conditions in StageAnchorFree for surviving stage-11 candidates:
- absence from Γ₁₂;
- absence from the companion-cell collection defined at stage 12.

For that purpose you may inspect the frozen stage-12 tiling, its complete origin period, visit counts, exchange-site predicates and the relevant companion components. Computing those predicates does not authorise applying lap 12.

Hard boundary:
- Do not construct the stage-13 symbol field or visited set.
- Do not apply lap 12.
- Do not investigate the occurrence target at another return.
- Do not search later stages.
- Do not evaluate the actual walker W, run a step-by-step trajectory, or use an external simulator.
- No Golly, CPU/GPU simulation, empirical witness run, benchmark, extracted executable or candidate-search program.

The boundary applies to both parties, all new proof calculations, probes, scratch files, negative controls and scripts. Do not use a failed elaboration as a way to evaluate an otherwise forbidden term.

Normal compilation and the established verification pipeline are authorised. Describe their scope accurately: they re-check existing modules; do not claim that their entire historical contents were newly inspected or contain no later-stage calculation.

4. Authentic fields, complete coverage and economical exclusion

Connect every explicit field used to lapIter at the stated index. Connect visitedness to visitedIter through the reviewed update lemmas. Do not substitute nonzero symbol support for the visited set.

For each origin trace used:
- prove closure at a positive return to the initial directed state;
- prove it is the complete first period;
- derive visit counts at every cell, including outside the listed trace;
- connect the finite trace to the reviewed semantic curve definitions.

Use the simplest sufficient obstruction. In particular, check whether the reviewed allOddCornerFreeResidual_own_cell lemma settles stage 11 immediately. If every odd stage-11 cell lies on Γ₁₁, prove that fact and derive the universal exclusion. Stop without constructing stage 12.

If this shortcut fails, obtain a finite, complete candidate presentation from the odd cells off Γ₁₁ and all their incident half-edges. Prove coverage of every possible target representative. Any identification of duplicate representatives or mirror-related components must be justified.

For component tracing, certify the full CurveConnected component using the reviewed graph lemmas. A closed directed itinerary alone must not silently stand in for the whole undirected component; account for all required orientations and entry/exit states. Exhaustion is an unresolved trace, not an exclusion.

Check whole-cell origin-curve membership, not merely whether the representative half-edge lies on the curve. Use the actual visited set for corner predicates.

For surviving candidates, evaluate the two lookahead conditions on the cells of the original stage-11 component. Do not substitute a stage-12 component for that component.

Provide a compact condition table showing which clause proves or excludes each candidate class. Mark unused clauses “not checked—not needed for exclusion”; do not infer them.

5. Mathematical deliverables and interpretation

Add only the modules needed for the bounded construction and target proof. Suggested names are BlankStage1011 and Stage11ResidualTarget, with a separate lookahead module only if the conditional gate is reached. Resolve name clashes without changing existing definitions.

For verdict A:
- give an explicit witness;
- prove every conjunct of BlankResidualOccurrence 11 p;
- use blankResidualOccurrence_lower_bound_eleven to establish the first possible occurrence is attained, if useful.

For verdict B:
- prove the universal exclusion at stage 11;
- optionally derive that any occurrence has 13 ≤ r from the existing lower bound, oddness and the new exclusion.

That lower-bound corollary must be symbolic. It does not authorise evaluating stage 13.

For verdict C:
- state the remaining obligation exactly;
- distinguish a mathematical obstruction from unfinished implementation or insufficient trace fuel.

Keep the conclusions separate:
- OC is already established at stage 3.
- This milestone concerns the stronger residual-component target.
- A positive residual occurrence establishes neither an actual collision nor failure of determination on R.
- A negative result at stage 11 does not exclude later occurrence.
- Full authentic stage fields may be used here; this is not recovery from M6’s permitted data alone.

Do not start a general zero-forcing theorem, twin-reachability investigation, collision search or determination proof.

6. Verification and scope audit

Use the pinned repository toolchain and ordinary kernel-checked proofs. No sorry, admit, new axiom, native_decide or untrusted computation shortcut.

Before writing evidence, protect all prior archives. Use a genuinely fresh evidence destination:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage11_residual_components_evidence

Limit changes to existing files to the necessary imports, verifier integration and regenerated statement listing. Do not edit earlier reports for this milestone.

Run the established verification procedure and preservation checks. The reviewed baseline contains:
- 6,415 named signatures;
- 11,151 kernel records.

Require every prior signature and record to remain present and unchanged. Explain all additions and audit their axioms. Recompile the new modules independently and check the principal statements against their intended types.

Use meaningful negative controls within the authorised evaluation boundary. Out-of-bound examples may be checked as inert text by a scope checker, never elaborated. Distinguish a type mismatch, a timeout and a successful refutation; a timeout is not evidence that a mathematical statement is false.

Audit every new source of stage computation, including probes and rejected controls. State separately:
- which new stages were constructed;
- which frozen curves were inspected;
- whether the stage-12 gate was reached;
- what the established verifier re-checked.

If verification fails, preserve the failure log and report subsequent attempts honestly. Do not erase failed evidence merely to describe a clean first run.

7. Report, commit and stop

Write a concise correspondence report at:
  /Users/liamwelsh/Claude/turmite-lean/docs/m6_stage11_residual_components_report.md

Include:
- the verdict and exact principal theorem statements;
- the authentic-field and complete-trace bridges;
- the decisive condition or remaining obligation;
- the condition table where applicable;
- the highest newly constructed stage and the lookahead-gate decision;
- verification and preservation results;
- a brief factual account of deviations;
- the precise remaining mathematical question.

Keep detailed procedural logs in the evidence rather than allowing them to overwhelm the mathematical report. Separate independently reproduced checks from evidence merely read.

Make one local commit by explicit paths after verification. Do not push, tag, amend earlier commits, change GitHub’s default branch or remove retained scratch replicas.

Stop after the report and commit. No further stage investigation, empirical run, frozen M6 rerun, extraction, transducer modification or Addendum 4.
