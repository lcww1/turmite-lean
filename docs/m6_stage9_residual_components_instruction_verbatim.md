# Commission — investigate the all-odd, corner-free residual target at stage 9 in Lean (recorded verbatim)

Received 2026-11-18 18:52:11 GMT (the session transcript's stamp on the author's message: 18:52:11.826Z). The message consisted of one pasted block, with nothing typed outside it. The block has 197 lines and no code-fence line; its first line is the commission's title line. The whole block is reproduced below the rule, exactly as pasted. Recorded 2026-11-18 18:55:55 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before the session opened any Lean source, report or evidence file by a command for this milestone, before any scratch evaluation, and before any Lean code or text of the milestone other than this header was written. What preceded this record is disclosed here. (1) Thought. On reading the commission the session planned the round (this record, the baseline, the branch, one subagent). It remarked that the work at stage 9 might be larger than at stage 7, because the earlier core/ring pattern need not persist — a remark about effort. It recalled the stage-7 field as the committed module states it (1 on the core, 2 on the ring, 0 elsewhere), began the phrase "lap 7 from this: rotors" and stopped there: it determined no rotor, itinerary, visit count or symbol of stage 8 or of a later stage, and it formed no expectation about the verdict. (2) Context. The session's notes of the previous milestone (stage 7) say that it did not consider what lap 7 gives, and its summarised context contains no calculation about the stage-8, stage-9 or stage-10 fields. The commission: "Do not extrapolate the earlier core/ring pattern or use undocumented calculations as evidence." Stages 8 and 9 will be established only by proof from the reviewed stage-7 data. (3) Display by the harness. The session's context had been summarised before the message arrived; together with the message the harness re-displayed to the session, complete, the two committed stage-7 modules `TurmiteLean/Parity/BlankStage67.lean` and `TurmiteLean/Parity/Stage7ResidualTarget.lean`. The session opened neither by a command. (4) Commands. Every shell command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees. At 18:52:37 the first clock reading (`date -u`), with a listing of the section headings of the session's own memory notes; the session then read the two sections of those notes on the stage-5 and stage-7 milestones (the working procedure, the counts and lessons of those rounds and their committed results), listed its scratch folders and displayed three of its helper scripts of the previous milestone (paste extraction, clock log, baseline hashing). At 18:53:20 (the file's time) the pasted block was extracted by script from the session transcript's record of the message into a new scratch file (the script refuses to overwrite; 197 lines, 9,806 bytes, sha256 `3499ef0189fca23903ec39f84cd9c05bbcd8cc21f64b428aab51ae9646ed7867`); the same command created a new scratch folder and copied the three helper scripts into it, two of them adapted by `sed`. At 18:53:29 the first entry of the session's clock log was written and the preflight read HEAD `3faac026e20862a7eb5b15ef8b9a8aa6242296f4` on `lean/m6-stage7-residual-components-2026-11-18` (equal to the expected baseline named in the commission), an unfiltered working tree of 17 untracked entries (the author's `backups/` and sixteen `docs/postrelease_*` entries; 1,514 files) with no tracked change, nothing staged and no stash, 5,076 tracked files, 81 local branches and 4 tags. Between 18:53:36 and 18:53:44 the baseline was hashed (the 5,076 tracked files; the 91 tracked directories under `docs`, listed afresh from the repository, 4,481 tracked files, of which the 4,444 lines of the previous list are all present and the 37 new ones are the stage-7 residual-components evidence; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone). Seven Finder `.DS_Store` files, ignored by `.gitignore`, one in each of seven of those directories, are not tracked; they are in the on-disk list of those directories (4,488 lines) and in none of the tracked lists. At 18:53:50 (the reflog's time) the branch `lean/m6-stage9-residual-components-2026-11-18` was created from that baseline, alone in its command. The next command, also at 18:53:50, confirmed the branch and displayed the session's record-composing script of the previous milestone and the first twelve lines of the previous milestone's verbatim record `docs/m6_stage7_residual_components_instruction_verbatim.md`, for the format of this header. At 18:54:21 a command read the times quoted here, the repository root `/Users/liamwelsh/Claude/turmite-lean`, the repository instructions `AGENTS.md` (99 lines, sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`, the hash recorded in the previous milestone's header), found no tracked path whose name contains "stage8", "stage9" or "stage10" in either letter case, and read Lean 4.34.1 and Lake 5.0.0. At 18:55:26 a command listed the refs whose names contain one of those three strings (the new branch, alone among 169 refs) and confirmed that the two file names of this record, in the scratch folder and under `docs`, were unused. The session then wrote the script that composes this record. No command of the session failed before this record. Everything below the rule is the pasted block exactly as pasted.

---

Commission: investigate the all-odd, corner-free residual target at stage 9 in Lean.

Determine whether BlankResidualOccurrence 9 p holds for some half-edge p in the authentic blank history. Produce a kernel-checked occurrence or exclusion if possible. Do not assume an expected verdict.

1. Baseline and preservation

Repository:
 /Users/liamwelsh/Claude/turmite-lean

Expected baseline:
3faac026e20862a7eb5b15ef8b9a8aa6242296f4
lean/m6-stage7-residual-components-2026-11-18.

Confirm HEAD and the unfiltered working tree. If HEAD differs, identify the difference before implementation; do not reset or discard work.

Create a dedicated branch using the actual date. Record this commission verbatim with a clock reading before proof work.

Preserve:
- Every frozen M6 document, plan, tool, run output, transcript and hash list.
- All existing evidence archives, including the stage-7 archive.
- All existing definitions and theorem statements.
- The author’s tracked and untracked work.

Do not modify reference trees or synced project sources.

Authorised changes: additive Lean modules, necessary integration imports and verifier/statement integration, a fresh evidence directory, the verbatim commission, and:
docs/m6_stage9_residual_components_report.md.

Do not rewrite earlier reports. Add only the definitions and lemmas needed for this investigation.

2. Exact target

Use the existing, unchanged definitions:

σ₉ := lapIter 9 blank
V₉ := visitedIter 9 blank emptyVisited

Positive target:

    ∃ p : LatticeHalfEdge, BlankResidualOccurrence 9 p.

Negative target:

    ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 9 p.

The full target requires:
- StageAnchorFree σ₉ V₉ p;
- avoidance of the mirror line;
- every component half-edge above the line;
- odd symbol parity at every component cell;
- no component cell an IsCornerCell of V₉.

StageAnchorFree requires every component cell to be visited, off Γ₉, off Γ₁₀, and off the companions attached by lap 10.

Do not weaken or replace these predicates.

3. Precise evaluation authorisation

This commission expressly authorises:
- applying lap 7 to obtain stage 8;
- applying lap 8 to obtain stage 9;
- frozen geometry and visitedness calculations needed to investigate stage 9.

Reuse the reviewed stages 0–7. Derive each new field from its proved semantic predecessor. Do not extrapolate the earlier core/ring pattern or use undocumented calculations as evidence.

First complete every necessary check using stage-9 information alone.

Only if a candidate survives those checks, applying lap 9 to construct stage 10 is authorised, solely to check the remaining anchor clauses.

The hard ceiling is stage 10.

At stage 10, authorised frozen geometry consists of:
- the complete origin curve Γ₁₀;
- its visit counts;
- its attachment sites and attached companion components.

Determine attachment sites using the reviewed exchange criterion in terms of visit count and parity. Do not apply lap 10 or construct the stage-11 symbol field. Do not unfold the exchange predicate into a calculation of that next field.

Unreduced future terms inside existing predicate definitions are allowed. Their presence does not authorise evaluating a later stage.

No stage beyond 10 may be constructed, evaluated or searched. Do not extend the bound because a candidate fails or a proof becomes difficult.

Lean elaboration, kernel checking, proof-producing normalisation and bounded scratch evaluation of authorised explicit fields and frozen geometry are allowed. Scratch output is only a guide; every computational conclusion used in the result needs a kernel-checked proof.

Use explicit finite bounds for scratch traversal searches. Record them and prove complete closure and coverage for the traversals used. No unbounded search or partial trajectory runner.

Do not evaluate W, run, step or an actual-walk simulator. Use reviewed correspondence theorems for actual-history claims.

No empirical run, M6 validator rerun, CPU/GPU experiment, Golly run, benchmark or external solver.

No sorry, admit, new axioms or native_decide.

4. Establish the authentic stage-9 data

Prove that any explicit fields used equal lapIter 8 blank and lapIter 9 blank.

For every reconstructed lap, establish its complete first directed period, closure, minimality and visit counts. A path prefix or unchecked table is insufficient.

Derive V₉ through the reviewed visitedness updates. Do not substitute nonzero-symbol support for visitedness.

Give an exact finite presentation of the relevant odd cells. Every field representation must specify all cells, including those outside its finite presentation.

5. Seek a complete stage-9 exclusion first

Use the reviewed allOddCornerFreeResidual_own_cell theorem: any target representative must have an odd cell off Γ₉.

First test whether every odd cell lies on Γ₉, or whether another simple complete obstruction suffices. If so, prove the exclusion and stop the geometric investigation there.

Otherwise classify every component incident to a stage-9 odd cell off Γ₉:
- cover every side and both arcs of every relevant cell;
- deduplicate by proved component equality;
- certify complete half-edge and cell coverage;
- allow components to extend outside the visited region.

Prove that this finite population covers every possible stage-9 target.

For each candidate check:
- all component cells are odd;
- all component cells are visited;
- no component cell lies on Γ₉ through either arc;
- mirror-line avoidance and the upper-half-plane condition;
- corner-freeness under the exact IsCornerCell definition.

A non-origin component can share a cell with Γ₉ through the other arc. Component inequality does not establish cellwise exclusion.

For failed conditions give explicit offending cells or half-edges and kernel-checked failure statements. For a corner, identify the adjacent sides and prove both neighbours unvisited.

Do not construct stage 10 if these checks already exclude every candidate.

6. Conditional stage-10 work

If a candidate survives all stage-9 checks, prove the authorised transition to σ₁₀ = lapIter 10 blank.

For its fixed stage-9 cell set, prove:
- no cell lies on Γ₁₀;
- no cell lies on a companion attached by lap 10.

Use complete origin-curve and attachment coverage. Absence from a selected trace or selected companion list is insufficient.

Do not assume persistence through the transition. Prove persistence if used; otherwise check the required stage-10 predicates directly on the stage-9 cells.

Keep the timestamp exact: companions attached by lap 10 are components in the stage-10 tiling. Computing the stage-11 field is neither necessary nor authorised.

7. Verdicts

A. Occurrence at stage 9.
Give an explicit representative and prove BlankResidualOccurrence 9 p with every clause discharged.

You may combine this with blankResidualOccurrence_lower_bound_nine to establish minimality of return 9 for this exact odd-return target. Do not infer minimality for a different occurrence notion.

B. No occurrence at stage 9.
Prove exclusion for every half-edge, using complete candidate coverage or a stronger universal obstruction. Name the conditions responsible.

You may combine this with the reviewed lower bound to prove symbolically that any occurrence has 11 ≤ r. This arithmetic conclusion does not authorise evaluating stage 11.

C. Unresolved within scope.
State the exact outstanding obligation and the facts proved. Distinguish an unfinished proof from a mathematical obstruction. Do not present a conditional statement as a completed occurrence or exclusion.

Failure of one candidate does not exclude the stage. Failure at stage 9 does not exclude all later returns.

8. Verification and report

Follow the established verification procedure with a fresh destination and archive protection in place before writes. Derive baseline counts from the current repository.

Check preservation of prior signatures and kernel records, permitted axioms, absence of placeholders, and the evaluation boundary. Record failures and reruns accurately.

Scope claims must distinguish new modules, probes and scratch calculations from rechecking unchanged existing modules. Do not make an unqualified claim about everything the full verifier evaluates unless that has been checked.

Negative controls must not evaluate a forbidden stage; out-of-bound terms may be tested by text-only scope checks.

Keep the report concise, with detailed logs in the evidence directory. Include:
- the verdict and principal theorem statements;
- authentic field and visitedness correspondence;
- candidate completeness, if classification was needed;
- a compact condition table and explicit counter-witnesses;
- whether stage 10 was needed and exactly what was evaluated there;
- verification and preservation results;
- the precise remaining question.

Mark unused lookahead clauses “not checked—not needed for exclusion”. Do not undertake a larger classification after proving a complete exclusion.

These proofs may use full authentic stage fields. They do not establish recovery from M6’s permitted data alone.

9. Stop line

Do not begin:
- evaluation beyond stage 10 or a search at another return;
- empirical runs;
- certified-twin construction or reachability analysis;
- collision or determination proofs;
- extraction, transducer changes or Addendum 4.

Even a positive occurrence establishes neither an actual collision nor failure of determination on R.

Make one local commit by explicit authorised paths. Do not amend earlier commits, push, tag or change GitHub’s default branch under this commission.

Return the verdict, commit, report path, principal theorem names and the precise remaining question, then stop.
