# Commission — investigate the all-odd, corner-free residual target at stage 7 in Lean (recorded verbatim)

Received 2026-11-18 12:55:37 GMT (the session transcript's stamp on the author's message: 12:55:37.934Z). The message consisted of one pasted block, with nothing typed outside it. The block has 195 lines and no code-fence line; its first line is the commission's title line. The whole block is reproduced below the rule, exactly as pasted. Recorded 2026-11-18 12:58:23 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before any Lean source, report or evidence file was opened for this milestone, before any scratch evaluation, and before any Lean code or text of the milestone was written. What preceded this record is disclosed here. (1) Thought. On reading the commission the session noticed that stage 6, which this commission authorises, is the stage about which it had taken a thought-only step during the previous milestone (see (2)). It then recalled how a lap acts — the stage-6 field is the stage-5 field plus the increments of the stage-5 visit counts, which the reviewed theorems give as 2 on the core and 1 on the ring — wrote that relation down in its reasoning without evaluating the increments, and stopped. It formed no expectation about the verdict and did not reason about the values of the stage-6, stage-7 or stage-8 fields, or about their tilings, curves or components. (2) Context. In the previous milestone (stage 5) the session computed, in thought only and outside that commission's boundary, what the lap of the stage-5 field gives on the core and on the ring (2026-11-18 10:03:58, disclosed in `docs/m6_stage5_residual_components_report.md` and in the message of commit c0bfa7c5). The session's summarised context retains the fact of that step and not its content. Stage 6 is inside this commission's boundary, but that step is not evidence (the commission: "Earlier undocumented or unauthorised calculations are not evidence."): the session will not use it and will not give it to the subagent, and the stage-6 field will be established only by proof from the reviewed stage-5 data. (3) Commands. Every command of the session since the message begins with a `cd` into this repository and names other locations by absolute path; none ran in, read from or wrote to the protected `Turmites` or `vant-hunts` trees. At 12:56:02 the first clock reading (`date -u`); at 12:56:14 the pasted block was extracted by script from the session transcript's record of the message into a new scratch file, whose name had been checked to be unused (195 lines, 9,624 bytes, sha256 `c484c3baa752d7b780587f8426677958d95421dd1b22ff63afa315c8044cce72`); at 12:56:25 the preflight read HEAD `c0bfa7c5ecab80ef5fcd2dbebe4dc38cb487f946` on `lean/m6-stage5-residual-components-2026-11-18` (equal to the expected baseline named in the commission; that commit is local and has not been pushed), repository root `/Users/liamwelsh/Claude/turmite-lean`, an unfiltered working tree of 17 untracked entries (the author's `backups/` and sixteen `docs/postrelease_*` entries; 1,514 files) with no tracked change, nothing staged and no stash, 5,035 tracked files, 80 local branches and 4 tags, no ref and no `docs` or `TurmiteLean/Parity` name containing "stage7", the repository instructions `AGENTS.md` unchanged since the session last read them (99 lines, sha256 `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66`), Lean 4.34.1 and Lake 5.0.0; between 12:56:55 and 12:57:03 the baseline was hashed (the 5,035 tracked files; the 90 tracked directories under `docs`, listed afresh from the repository, 4,444 tracked files, of which the 4,405 lines of the previous list are all present and the 39 new ones are the stage-5 residual-components evidence; and the author's 1,514 untracked files, a list identical to the one taken before the previous milestone). Seven Finder `.DS_Store` files, ignored by `.gitignore`, one in each of seven of those directories, are not tracked and are in none of the lists. At 12:57:10 (the reflog's time) the branch `lean/m6-stage7-residual-components-2026-11-18` was created from that baseline, alone in its command. The session also read its own helper scripts of the previous milestone (paste extraction, baseline hashing, record composing), for reuse and for the format of this header. One part of one command failed: a search pattern over the session's own scratch log was rejected by the search tool as too complex; nothing depended on it. Everything below the rule is the pasted block exactly as pasted.

---

Commission: investigate the all-odd, corner-free residual target at stage 7 in Lean.

Determine whether BlankResidualOccurrence 7 p holds for some half-edge p in the authentic blank history. Produce a kernel-checked occurrence or exclusion if possible. Do not assume an expected verdict.

1. Baseline and preservation

Repository:
 /Users/liamwelsh/Claude/turmite-lean

Expected baseline:
c0bfa7c5ecab80ef5fcd2dbebe4dc38cb487f946
lean/m6-stage5-residual-components-2026-11-18.

Confirm HEAD and the unfiltered working tree. If HEAD differs, identify the difference before implementation; do not reset or discard work.

Create a dedicated branch using the actual date. Record this commission verbatim with a clock reading before proof work.

Preserve:
- Every frozen M6 document, plan, tool, run output, transcript and hash list.
- All existing evidence archives, including the stage-5 archive.
- All existing definitions and theorem statements.
- The author’s tracked and untracked work.

Do not modify the reference trees or synced project sources.

Authorised changes: additive Lean modules, necessary integration imports and verifier/statement integration, a fresh evidence directory, the verbatim commission, and:
docs/m6_stage7_residual_components_report.md.

Do not rewrite earlier reports. Add only the definitions and lemmas needed for this investigation.

2. Exact target

Use the existing, unchanged definitions:

σ₇ := lapIter 7 blank
V₇ := visitedIter 7 blank emptyVisited

Positive target:

    ∃ p : LatticeHalfEdge, BlankResidualOccurrence 7 p.

Negative target:

    ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 7 p.

AllOddCornerFreeResidual requires:
- StageAnchorFree σ₇ V₇ p;
- avoidance of the mirror line;
- every component half-edge above the line;
- odd symbol parity at every component cell;
- no component cell an IsCornerCell of V₇.

StageAnchorFree requires every component cell to be visited, off Γ₇, off Γ₈, and off the companions attached by lap 8.

Do not weaken or replace these predicates.

3. Precise evaluation authorisation

This commission expressly authorises:
- applying lap 5 to obtain stage 6;
- applying lap 6 to obtain stage 7;
- frozen geometry and visitedness calculations needed to investigate stage 7.

Reuse the reviewed stages 0–5. Reconstruct the new stages from their proved semantic predecessors. Earlier undocumented or unauthorised calculations are not evidence.

First complete the checks that use stage-7 information alone.

Only if a candidate survives those checks, applying lap 7 to construct stage 8 is authorised, for the sole purpose of checking the remaining anchor clauses.

The hard ceiling is stage 8.

At stage 8, frozen geometry is authorised:
- the complete origin curve Γ₈;
- its visit counts;
- its attachment sites and attached companion components.

Determine attachment sites through the reviewed exchange criterion using visit count and parity. Do not apply lap 8 or construct the stage-9 symbol field. Do not unfold the exchange predicate into a calculation of that next field.

Unreduced future terms inside existing predicate definitions are allowed; their presence does not authorise evaluating a later stage.

Do not construct or evaluate any stage beyond 8, search at another return, or extend the bound because a proof is difficult.

Lean elaboration, kernel checking, proof-producing normalisation and bounded scratch evaluation of authorised explicit fields and frozen geometry are allowed. Scratch output is only a guide: every computational conclusion used in the result must be justified by a kernel-checked theorem.

Use explicit finite bounds for scratch traversal searches. Record those bounds and prove closure and coverage for the traversals used. No unbounded search or partial trajectory runner.

Do not evaluate W, run, step or an actual-walk simulator. Use the reviewed correspondence theorems for actual-history claims.

No empirical run, M6 validator rerun, CPU/GPU experiment, Golly run, benchmark or external solver.

No sorry, admit, new axioms or native_decide.

4. Establish the authentic stage-7 data

Prove that any explicit fields used equal lapIter 6 blank and lapIter 7 blank.

Where a lap is reconstructed, establish its complete first directed period, closure, minimality and visit counts. A path prefix or unchecked table is insufficient.

Derive V₇ through the reviewed visitedness updates. Never substitute nonzero-symbol support for visitedness.

Produce an exact finite presentation of the stage-7 odd cells relevant to the target. Do not extrapolate the earlier core/ring pattern without proof.

Every field representation must specify all cells, including those outside its finite presentation.

5. Seek a complete stage-7 exclusion first

Before classifying components, test whether an established simple obstruction suffices. In particular, the reviewed allOddCornerFreeResidual_own_cell theorem shows that any target representative must have an odd cell off Γ₇.

If every odd cell lies on Γ₇, prove that and exclude the target immediately. Likewise, use any stronger simple obstruction that you can prove without lookahead.

Otherwise classify every component incident to a stage-7 odd cell off Γ₇:
- cover every side and both arcs of every relevant cell;
- deduplicate by proved component equality;
- certify complete half-edge and cell coverage;
- allow components to extend outside the visited region.

Prove that the finite population covers every possible stage-7 target.

For each candidate check:
- all component cells are odd;
- all component cells are visited;
- no component cell lies on Γ₇ through either arc;
- mirror-line avoidance and the upper-half-plane condition;
- corner-freeness under the exact IsCornerCell definition.

Component inequality does not imply cellwise exclusion: the other arc of a component cell may lie on Γ₇.

For every failed condition, give an explicit offending cell or half-edge and a kernel-checked failure statement. For corners identify the adjacent sides and prove both neighbours unvisited.

Do not construct stage 8 if these checks already exclude every candidate.

6. Conditional stage-8 work

If a candidate survives every stage-7 check, prove the authorised transition to σ₈ = lapIter 8 blank.

For its fixed stage-7 cell set, prove:
- no cell lies on Γ₈;
- no cell lies on a companion attached by lap 8.

Use complete origin-curve and attachment coverage. Absence from a selected trace or selected companion list is insufficient.

Do not assume that the component persists through the transition. Prove persistence if you use it; otherwise check the required stage-8 predicates directly on the stage-7 cells.

Keep the timestamp exact: companions attached by lap 8 are components in the stage-8 tiling. Computing the stage-9 field is neither necessary nor authorised.

7. Verdict and scope of conclusions

A. Occurrence at stage 7.
Give an explicit representative and prove BlankResidualOccurrence 7 p with every clause discharged.

You may combine this with blankResidualOccurrence_lower_bound to establish minimality of return 7 for this exact odd-return target. Do not infer minimality for different occurrence notions.

B. No occurrence at stage 7.
Prove exclusion for every half-edge, through complete candidate coverage or a stronger universal obstruction. Name the conditions responsible.

You may combine this with the reviewed lower bound to prove symbolically that any occurrence has 9 ≤ r. That arithmetic conclusion does not authorise evaluating stage 9.

C. Unresolved within scope.
State the exact outstanding obligation and the facts proved. Distinguish a proof not completed from a mathematical obstruction. Do not present a conditional result as an occurrence or exclusion.

A failed candidate does not exclude the entire stage. Failure at stage 7 does not exclude all later returns.

8. Verification and report

Follow the established verification procedure with a fresh destination and archive protection in place before writes. Derive baseline counts from the current repository.

Check preservation of prior signatures and kernel records, permitted axioms, absence of placeholders, and the evaluation boundary. Record failures and reruns accurately.

Keep the report concise, with detailed logs in the evidence directory. Include:
- the verdict and principal theorem statements;
- authentic field and visitedness correspondence;
- candidate completeness, if classification was needed;
- a compact condition table and explicit counter-witnesses;
- whether stage 8 was needed and exactly what was evaluated there;
- verification and preservation results;
- the precise remaining question.

Mark unused lookahead clauses “not checked—not needed for exclusion”. Do not undertake a larger classification after proving a complete exclusion.

These proofs may use full authentic stage fields. They do not establish recovery from M6’s permitted data alone.

9. Stop line

Do not begin:
- evaluation beyond stage 8 or a search at another return;
- empirical runs;
- certified-twin construction or reachability analysis;
- collision or determination proofs;
- extraction, transducer changes or Addendum 4.

Even a positive occurrence establishes neither an actual collision nor failure of determination on R.

Make one local commit by explicit authorised paths. Do not amend earlier commits, push, tag or change GitHub’s default branch under this commission.

Return the verdict, commit, report path, principal theorem names and the precise remaining question, then stop.
