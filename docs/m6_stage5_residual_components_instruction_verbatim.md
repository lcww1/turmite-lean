# Commission — investigate the all-odd, corner-free residual target at stage 5 in Lean (recorded verbatim)

Received 2026-11-18 09:54:15 GMT (the session transcript's stamp on the author's message: 09:54:15.513Z). The message consisted of one pasted block, with nothing typed outside it. The block has 189 lines: its first line is a sentence, its second line is empty, and its lines 3 and 189 are code-fence lines that enclose the commission proper (lines 4–188). The whole block is reproduced below the rule, exactly as pasted. Recorded 2026-11-18 09:58:29 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source, report or evidence file was opened for this milestone, before any scratch evaluation, and before any Lean code or text of the milestone was written. What preceded this record is disclosed here. (1) Thought. While ordering its protocol steps the session noted that laps 3 and 4 will need complete directed periods and began to wonder how long the laps are, guessing at how the walker time 28 of the stage-3 milestone splits over laps 0–2; it stopped there. Later, while wording this header, it recalled proved stage-3 facts (the even core cells, the odd ring cells, the all-left tiling) and stopped before deriving anything about stage 4. It formed no expectation about the verdict and did not reason about the stage-4, stage-5 or stage-6 fields, tilings or components. (2) Context. The session's summarised context records that in the milestone before last it took an inadmissible reasoning step about the field that the lap of the stage-3 field would produce (2026-11-17 21:18, disclosed in `docs/m6_stage3_oc_witness_report.md`); the summary retains the fact of that step and not its content, and the session has not re-read its notes on it. Stage 4 is inside this commission's boundary, but that step is not evidence: the session will not use it and will not give it to the subagent, and the stage-4 field will be established only by proof. (3) Commands. Every command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees. At 09:54:42 the first clock reading (`date -u`); at 09:55:06 the pasted block was extracted by script from the session transcript's record of the message into a new scratch file, whose name had been checked to be unused (189 lines, 9,356 bytes, sha256 `e716b6761b33f6b6fdfd1d6c2cf96e93162d0d4f84e2e7fa5d5f06572870472f`); at 09:55:20 the preflight read HEAD `113b9ac7a9615741b91ff11ad52f9f0f9e7f9213` on `lean/m6-stage3-residual-components-2026-11-17` (equal to the expected baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean`, an unfiltered working tree of 17 untracked entries (the author's `backups/` and sixteen `docs/postrelease_*` entries; 1,514 files) with no tracked change, nothing staged and no stash, 4,992 tracked files, 79 local branches and 4 tags, the repository instructions `AGENTS.md` unchanged since the session last read them (99 lines, sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), Lean 4.34.1 and Lake 5.0.0; between 09:56:18 and 09:56:51 the baseline was hashed (the 4,992 tracked files; the 89 tracked directories under `docs`, listed afresh from the repository, 4,405 tracked files, of which the 4,370 lines of the previous list are all present and the 35 new ones are the stage-3 residual-components evidence; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone). The hashing also found seven Finder `.DS_Store` files, ignored by `.gitignore` and dated 14–16 October 2026, one in each of seven of those directories; they are not tracked, were not in the earlier lists and are not in this one. At 09:57:02 (the reflog's time) the branch `lean/m6-stage5-residual-components-2026-11-18` was created from that baseline, alone in its command, after a check that no branch of that name existed locally or on the remote; the session then read the header of its own previous record, for the format. Earlier the same morning, on the author's note of 09:48:08, the session had pushed the baseline branch and moved GitHub's default branch to it (read back at 09:51:03 and 09:51:22); that changed nothing in the working tree. Everything below the rule is the pasted block exactly as pasted.

---

Stage 5’s full anchor condition refers to stage 6. Set that as the hard ceiling, constructing it only if a candidate survives the stage-5 checks.

```
Commission: investigate the all-odd, corner-free residual target at stage 5 in Lean.

Determine whether BlankResidualOccurrence 5 p holds for some half-edge p, using the existing definition and the authentic blank history. Produce a kernel-checked occurrence or exclusion if possible. Do not assume an expected verdict.

1. Baseline and preservation

Expected baseline:
113b9ac7a9615741b91ff11ad52f9f0f9e7f9213
lean/m6-stage3-residual-components-2026-11-17.

Confirm HEAD and the unfiltered working tree. If HEAD differs, identify the difference before implementation; do not reset or discard work.

Create a dedicated branch using the actual date. Record this commission verbatim with a clock reading before proof work.

Preserve:
- Every frozen M6 document, plan, tool, run output, transcript and hash list.
- All existing evidence archives, including both stage-3 archives.
- All existing definitions and theorem statements.
- The author’s tracked and untracked work.

Do not modify the reference trees or synced project sources.

Authorised changes: additive Lean modules, necessary integration imports and verifier/statement integration, a fresh evidence directory, the verbatim commission, and:
docs/m6_stage5_residual_components_report.md.

Do not rewrite earlier reports. Add only the definitions and lemmas needed for this investigation.

2. Exact target

Use the existing definitions in Stage3ResidualTarget.lean:

σ₅ := lapIter 5 blank
V₅ := visitedIter 5 blank emptyVisited

The positive target is:

    ∃ p : LatticeHalfEdge, BlankResidualOccurrence 5 p.

The negative target is:

    ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 5 p.

Do not replace AllOddCornerFreeResidual or BlankResidualOccurrence with a weaker predicate.

The full target requires:
- StageAnchorFree σ₅ V₅ p;
- avoidance of the mirror line;
- every half-edge of the component above the line;
- odd symbol parity at every component cell;
- no component cell an IsCornerCell of V₅.

StageAnchorFree requires every component cell to be visited, off Γ₅, off Γ₆, and off the companions attached by lap 6.

3. Precise evaluation authorisation

This commission extends the previous stage-0–3 boundary as follows:

A. Reuse the proved stages 0–3.
B. Authorised new transitions: laps 3 and 4, producing stages 4 and 5.
C. First complete the checks using stage-5 information alone.
D. Only if a candidate survives those checks, lap 5 may be applied to construct stage 6 and discharge the remaining anchor clauses.

The hard ceiling is stage 6.

At stage 6, frozen geometry is authorised:
- the complete origin curve Γ₆;
- its visit counts;
- its attachment sites and attached companion components.

Determine attachment sites through the reviewed exchange criterion in terms of visit count and parity. Do not apply lap 6 or construct σ₇. In particular, use the exchange criterion without unfolding it into a calculation of the next symbol field.

Unreduced future terms inside existing predicate definitions are allowed. They do not authorise evaluating a later stage.

No stage beyond 6 may be constructed, evaluated or searched. Do not extend the bound if stage 5 fails or a proof becomes difficult.

Lean elaboration, kernel checking, proof-producing normalisation and bounded scratch evaluation of the authorised explicit fields and frozen geometry are allowed. Every computational conclusion used in the result must have a kernel-checked proof.

Use explicit finite bounds for scratch traversal searches. Record them and prove closure and coverage for the traversals actually used. No unbounded search or partial trajectory runner.

Do not evaluate W, run, step or an actual-walk simulator. Actual-history correspondence must use the reviewed theorems.

No empirical run, M6 validator rerun, CPU/GPU experiment, Golly run, benchmark or external solver.

No sorry, admit, new axioms or native_decide.

4. Establish the authentic stage-5 data

Connect any explicit fields to lapIter 4 blank and lapIter 5 blank by proved equalities.

Where a lap is reconstructed, establish its complete first directed period, closure, minimality and visit counts. A path prefix or an unchecked table is insufficient.

Derive V₅ through the reviewed visitedness updates. Do not identify visitedness with nonzero-symbol support.

Obtain an exact finite presentation of the stage-5 odd cells relevant to the target. Do not reuse the stage-3 ring classification without proving its applicability.

The field representation must specify every cell, including the region outside its finite presentation.

5. Stage-5 checks before lookahead

Look first for a simple complete exclusion. For example, if all odd cells lie on Γ₅, or every component contains an even cell, prove that and stop the geometric investigation there.

Otherwise classify every component incident to a stage-5 odd cell off Γ₅:
- cover every side, hence both arcs, of every such cell;
- deduplicate by proved component equality;
- certify complete component membership and cell coverage;
- allow components to extend outside the visited region.

Prove that this finite population covers every possible stage-5 target.

For each candidate check:
- every component cell is odd;
- every component cell is visited;
- no component cell lies on Γ₅ through either arc;
- mirror-line avoidance and the upper-half-plane condition;
- corner-freeness under the exact IsCornerCell definition.

A non-origin component may share a cell with Γ₅ through its other arc. Component inequality does not establish cellwise exclusion.

For failed conditions give explicit offending cells or half-edges and kernel-checked failure statements. For corners identify the adjacent sides and prove both neighbours unvisited.

Do not construct stage 6 if these checks already exclude every candidate.

6. Conditional stage-6 work

If a candidate survives all stage-5 checks, establish σ₆ = lapIter 6 blank from the authorised lap-5 transition.

Prove the remaining clauses for its fixed stage-5 cell set:
- no such cell lies on Γ₆;
- no such cell lies on a companion attached by lap 6.

Use complete component and attachment coverage. Absence from a selected trace or selected companion list is insufficient.

Do not assume persistence of the candidate through the transition. If persistence is used, prove it. Alternatively, check the required stage-6 predicates directly on the stage-5 cells.

Keep the timestamp exact: companions attached by lap 6 are components in the stage-6 tiling. Computing the stage-7 symbol field is neither necessary nor authorised.

7. Verdicts

A. Occurrence at stage 5.
Give an explicit representative and prove BlankResidualOccurrence 5 p with every clause discharged.

B. No occurrence at stage 5.
Prove exclusion for every half-edge, using a complete population argument or a stronger general obstruction. State precisely which conditions exclude the candidates.

If useful, combine this with the reviewed exclusions at returns 1 and 3 to give a symbolic lower bound on any remaining occurrence. This does not authorise evaluating another stage.

C. Unresolved within scope.
Give the exact remaining obligation and the results already proved. Distinguish incomplete implementation from a mathematical obstruction. Do not present a conditional statement as a successful occurrence or exclusion.

A failed candidate is not a negative verdict for the whole stage. Failure at stage 5 is not exclusion at all later returns.

8. Verification and report

Use the established verification procedure with a fresh destination and archive protection in place before writes. Derive current baseline counts from the repository.

Check preservation of prior signatures and kernel records, permitted axioms, absence of placeholders, and adherence to the evaluation boundary. Record failures and reruns accurately.

The concise report should contain:
- the verdict and principal theorem statements;
- the authentic field and visitedness correspondence;
- the finite population’s completeness;
- a compact condition table where needed;
- explicit witnesses or counter-witnesses;
- whether stage 6 was needed and exactly what was evaluated there;
- verification and preservation results;
- the precise remaining question.

Mark unused lookahead clauses “not checked—not needed for exclusion”. Do not manufacture a longer classification once a complete exclusion has been proved.

These proofs may use the full authentic stage fields. They do not establish recovery from M6’s permitted data alone.

9. Stop line

Do not begin:
- evaluation beyond stage 6 or a search at another return;
- empirical runs;
- construction or reachability analysis of a certified twin;
- collision or determination proofs;
- extraction, transducer changes or Addendum 4.

Even a positive occurrence establishes neither an actual collision nor failure of determination on R.

Make one local commit by explicit authorised paths. Do not amend earlier commits, push, tag or change GitHub’s default branch under this commission.

Return the verdict, commit, report path, principal theorem names and the precise remaining question, then stop.
```
