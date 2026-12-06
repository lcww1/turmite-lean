# Brief — M2: lower-row separation and the equality case — Phase 6b (the report's fourth version; your reading of the changed passages; your fourth staging tree)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules)
and the briefs of Phases 1b to 6 stay in force with the changes stated here. This brief is
`P6b/brief_lrs_phase6b.md`, `P6b` = `SP/lrs_inputs_phase6b` (read-only). The commission wins over every brief.
Nothing here authorises a push, a tag, an amend, a change of any file in the repository, staging in git, a commit,
any network use, or any Lean, Lake, verifier or driver process. **In this phase you again write NOTHING into the
repository**: every file you make lies under `A` (`SP/lrs`). ONE tool call per message; every Bash command starts
with `cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; scratch files by complete path.
Findings and decisions are TEXT in your hand-back and in no file, under any name. If the harness refuses a tool
call: stop, do not retry, do not rename, and hand back what you have.

## 1. What stands after Phase 6

- Phase 6 is accepted. My script audit of your record, my state check and my check of `stage_3` are items H''',
  G''' and N'' of `P6b/session_figures_addendum_3.txt`; they agree with your hand-back (no message with more than
  one tool call; one error-flagged result, the Edit that changed nothing, 15:54:43).
- Your second reading had four findings, all minor; all four are accepted. My decisions, with the lines of the
  third versions, are `P6b/session_decisions_on_reading_v2.txt`. The nanoda README stays at its second version,
  which you have read twice without a finding; it is not in `P6b`.
- The report's third version: checked by script; sections 5 and 6 and sections 2 to 8 are identical to the second
  version's by my own extraction; your `diff_v2_to_v3.txt` read in full. My review is
  `P6b/session_review_of_main_text_v3.txt`: two findings, I1 (a count in 9(d)) and I2 (a line wrap), both in one
  paragraph.

## 2. Task A — the report's fourth version (in scratch)

Write `A/final/main_text_v4.md`. It differs from the third version ONLY in the paragraph of 9(d) that I1 and I2
name. Decide I1: take it as stated, or, where your logs contradict my count, leave the sentence and say why. Rules:

- Show that nothing else changed: `A/final/diff_v3_to_v4.txt` with `diff -u` (one Bash command writing by
  redirection) has one hunk, inside 9(d).
- Lengths as in Phase 6 (3,500 and 4,300 prose words by the "prose" column of your `count_main_text_v2.py`); lines
  of at most 118 characters outside code blocks, tables and block quotations.
- Rerun your quotation check and your claims list on the fourth version (`A/final/claims_v4.txt`).

## 3. Task B — your reading of the changed passages of the session's texts

In `P6b`:

1. `evidence_README_v3.md`: three changed passages (lines 131 to 133; 235 to 241; 308 to 312);
2. `commit_message_v3.txt`: one changed bullet (lines 60 to 65); in it the clause on the boundary rows is a change
   of my own, not one you asked for (my decisions file says why);
3. `session_decisions_on_reading_v2.txt`: does each third version do what the decision says, at the lines named?
4. `session_figures_addendum_3.txt`, where a sentence is about YOUR record or work.

First show, by `diff` against the second versions in `P6` (one command for each text, its output into a file under
`A`), that nothing changed outside these passages. Then read the changed passages word by word against their
sources: the README's first passage against item F4 of my figures (`P4/session_figures.txt`) and my decisions
file, since the check's output lies in my scratch folder, which you do not open; its second against your own map
`A/stage_map_3.tsv` AND against what your fourth tree will hold; its third against the names in
`P6b/session_staging_listing.txt`; the commit message's bullet against the module, against your sections 3 and 7.2,
and against what my README's item 5 says of the eight examples. `P6b/session_staging_listing.txt` is the third
version of my listing (it now names the files of `P6` and `P6b` under `process/briefs/` and the body of your
Phase 6 hand-back).

**This reading is meant as the last before the placement.** Return it in the hand-back, as text: for each of the
four texts either the line `<name>: no finding` or its findings, numbered, each with the line, the passage quoted,
what is wrong, MATERIAL or minor, and what a correct sentence would have to say. ANY finding is answered by a new
version and a new reading before anything is placed; so report a remark now and do not keep one for the commit.

Known to me already (do not report): as in section 3 of the Phase 6 brief. The README's counts of your breaches
still end with the hand-back of Phase 5 and say so.

## 4. Task C — your fourth staging tree (in scratch; nothing placed)

Make `A/stage_4/place/`, `A/stage_map_4.tsv`, `A/stage_4/MANIFEST.txt` and `A/stage_4/left_out.txt` with the rules
of Task C of the Phase 6 brief (the earlier trees stay as they are). Changes against `stage_3`:

a. `EV/subagent/report/`: the files that show how the FOURTH version was built take the place of the third
   version's (template, outputs of the quotation check and of the counting script, claims script and
   `claims_v4.txt`); the two earlier diffs, `main_text_v1_r1.md`, `main_text_v2.md` and the three files of your
   comparison of sections 5 and 6 stay; `diff_v3_to_v4.txt` and `main_text_v3.md` are added (my third review cites
   the third version by line). NOT the fourth version's text. What is superseded goes into `left_out.txt`.
b. `EV/subagent/phase6b/`: the script that makes `stage_4`, the digests of this phase's state checks, the outputs
   of your two `diff` commands of Task B, and a name check with its output if you rerun one as a script.
c. `left_out.txt` names its own three lists as in `stage_3`, and `stage_1/`, `stage_2/` and `stage_3/` with their
   maps as superseded.
d. Your four log files are copied LAST, after step 4 below, each closed by one line that says that the placed copy
   ends there, with the clock reading.

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the eight files of `P6b` against the digests in my message; HEAD,
   branch, unfiltered status (21 entries), nothing staged; the six frozen digests and the record's.
1. Read `P6b/session_review_of_main_text_v3.txt` and `P6b/session_figures_addendum_3.txt`; then Task A.
2. Task B.
3. Your quotation check, word count and claims list on the fourth version.
4. State check, read-only: status (21 entries), nothing staged, `diff --stat` empty, the seven digests.
5. Task C, the logs last.

## Hand-back 6b (final message; short)

First line `PHASE 6b COMPLETE: fourth version written; changed passages read; fourth staging tree prepared; nothing
placed` (one line) or `STOPPED: ...`. Then: the fourth version's path, lines, bytes, sha256 and the two word counts;
the one hunk of the diff; I1 and I2, one line each; your reading as section 3 asks, text by text; the fourth staging
tree (files, bytes, the three digests of map, manifest and left-out list); the state check; every failure, breach
and harness display with its clock reading, with your three counts for this phase; whether your context was
compacted; what you did NOT do.

What follows if neither of us has a finding: I place the files by script, and Phase 7 is your check of the placed
tree and the path list for the commit.
