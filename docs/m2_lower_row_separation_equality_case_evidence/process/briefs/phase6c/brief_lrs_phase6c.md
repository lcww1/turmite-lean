# Brief — M2: lower-row separation and the equality case — Phase 6c (your reading of the changed passages of two texts; nothing else)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules)
and the briefs of Phases 1b to 6b stay in force with the changes stated here. This brief is
`P6c/brief_lrs_phase6c.md`, `P6c` = `SP/lrs_inputs_phase6c` (read-only). The commission wins over every brief.
Nothing here authorises a push, a tag, an amend, a change of any file in the repository, staging in git, a commit,
any network use, or any Lean, Lake, verifier or driver process. **In this phase you again write NOTHING into the
repository**: every file you make lies under `A` (`SP/lrs`). ONE tool call per message; every Bash command starts
with `cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; scratch files by complete path.
Findings and decisions are TEXT in your hand-back and in no file, under any name. If the harness refuses a tool
call: stop, do not retry, do not rename, and hand back what you have.

## 1. What stands after Phase 6b

- Phase 6b is accepted. My script audit of your record, my state check and my check of `stage_4` are items H'''',
  G'''' and N''' of `P6c/session_figures_addendum_4.txt`; they agree with your hand-back (no message with more than
  one tool call, no error-flagged result).
- **The report's fourth version is final.** I have no finding on it (item S''). You do not change it.
- **`A/stage_4` is the final staging tree** (item T'). You make no fifth tree and change no file of the trees or of
  their maps.
- **Your four log files stay as you closed them** (`A/clock.txt`, `A/conduct.txt`, `A/failures.txt`,
  `A/steps_log.txt`): do not append to them, so that they stay byte-identical to their placed copies. The line you
  closed them with says that later entries stay in the scratch log; they do, in scratch, in new files: log this
  phase and the later ones under `A/after_stage_4/`, under the same four names. These later logs are not placed;
  what matters of them goes into your hand-backs.
- Your third reading had three findings, all minor; all three are accepted. My decisions, with the lines of the
  fourth versions, are `P6c/session_decisions_on_reading_v3.txt`. Its item 3 on the README is a change of my own.

## 2. The task — your reading of the changed passages

In `P6c`:

1. `evidence_README_v4.md`: three changed passages (lines 140 to 143; 236 to 243; 305 to 319);
2. `commit_message_v4.txt`: one changed passage (lines 21 to 24);
3. `session_decisions_on_reading_v3.txt`: does each fourth version do what the decision says, at the lines named?
4. `session_figures_addendum_4.txt`, where a sentence is about YOUR record or work.

First show, by `diff` against the third versions in `P6b` (one command for each text, its output into a file under
`A/after_stage_4/`), that nothing changed outside these passages. My own two differences are in `P6c`
(`diff_evidence_README_v3_to_v4.txt`, `diff_commit_message_v3_to_v4.txt`); say whether yours show the same hunks.

Then read the changed passages word by word against their sources:

- the README's first passage (item 5, the example at the boundary rows) and the commit message's passage against
  `P6c/conform_orch.lean.txt`, the example under the comment C4 (a byte copy of my conformance file, which is to
  be placed as `orchestrator_checks/conform_orch.lean.txt`), and against the module; and each against the other
  and against the commit message's bullet at lines 61 to 66;
- the README's second passage against the file names under `A/stage_4/place/`;
- the README's third passage against your files under `subagent/report/` of that tree (what does your comparison
  of sections 5 and 6 compare; what does your difference between the third and fourth versions show), against
  `P6b/session_review_of_main_text_v3.txt` and item S'' of addendum 4, and against the names in
  `P6c/session_staging_listing.txt` (the fourth version of my listing: it adds the files of `P6c` under
  `process/briefs/phase6c/` and the bodies of your hand-backs of Phases 6b and 6c). Is every reading that the
  paragraph still lists a reading of a paper step? Is anything listed as a mechanical check that is not one?

**This reading is meant as the last before the placement.** Return it in the hand-back, as text: for each of the
four texts either the line `<name>: no finding` or its findings, numbered, each with the line, the passage quoted,
what is wrong, MATERIAL or minor, and what a correct sentence would have to say. ANY finding is answered by a new
version and a new reading before anything is placed; so report a remark now and do not keep one for the commit.
A passage outside the four changed ones is not closed to you: if one of the changes has left another sentence of
either text inconsistent, as happened with the commit message in Phase 6b, report it.

Known to me already (do not report): as in section 3 of the Phase 6 brief. The README's counts of your breaches
still end with the hand-back of Phase 5 and say so. Line 96 of the commit message has 89 characters; it is line 95
of the third version, unchanged.

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the nine files of `P6c` against the digests in my message; HEAD,
   branch, unfiltered status (21 entries), nothing staged; the six frozen digests and the record's; the sha256 of
   your four closed log files against the lines of `A/stage_4/MANIFEST.txt` for their placed copies.
1. Read `P6c/session_decisions_on_reading_v3.txt` and `P6c/session_figures_addendum_4.txt`.
2. The two `diff` commands; then the reading.
3. State check, read-only: status (21 entries), nothing staged, `diff --stat` empty, the seven digests; the four
   closed log files again.

## Hand-back 6c (final message; short)

First line `PHASE 6c COMPLETE: changed passages read; no report change; no staging tree; nothing placed` (one
line) or `STOPPED: ...`. Then: your two diffs (hunks, and whether they equal mine); your reading as section 2 asks,
text by text; the state check; that the four closed logs are unchanged (how checked); every failure, breach and
harness display with its clock reading, with your three counts for this phase; whether your context was compacted;
what you did NOT do.

What follows if you have no finding: I place the files by script (your `stage_4` and my files), and Phase 7 is
your check of the placed tree and the path list for the commit.
