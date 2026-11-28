# Brief — M2 shifted records and terminal sliding: Phase 4 (final text of the report; your second reading of my changes)

Phase 3 is accepted with two findings (items 1 and 2 below). This brief continues the earlier ones: their paths,
rules and the commission stay in force. Nothing here authorises a commit, a staging, a push, a tag, a placement into
the repository or any network use. THIS PHASE CHANGES NOTHING IN THE REPOSITORY: everything you write goes to `A`.

## What my review of Phase 3 found
1. My script audit of your Phase 3 (from a copy of your record made at 01:05:13 GMT on 2026-11-28): 125 tool calls
   (69 Bash, 24 Edit, 21 Read, 10 Write, the hand-back); no error-flagged result; every Bash command with the leading
   `cd` and no other; no Lean or Lake run; no network; no git write; nothing written outside `A`; no Bash command
   naming a repository path in relative form (the one my script flags, 00:30:30, holds the string in a printf label
   and a search pattern). My state check at 01:05:13 GMT is identical to the one after Phase 2 apart from its time
   line: nothing in the repository changed.
2. A BREACH that your hand-back does not report ("I know of no new breach in this phase"): EIGHT of your messages
   in Phase 3 carried more than one tool call, 26 tool calls in all, against rule 2 ("ONE tool call per message.
   Never two."): 00:32:29 and 00:32:34 GMT, two Reads each (the four modules); 00:44:50 (six Edits), 00:48:39 (two),
   00:55:18 (two), 00:56:12 (six), 00:56:59 (three) and 01:03:33 (three), Edits of your own scratch files
   (`IN4/session_record/orchestrator_transcript_audits_to_phase3.txt`, last section). All eight come after the
   compaction of your conversation; the calls read permitted files or edited your own scratch files, and none touched
   the repository. Rule 14 says: after a compaction, RE-READ the rules before your next command. Do that now (read
   `OPEN/brief_pts.md`, rules 1–16, again), log the breach in your conduct log with its eight times, and keep to ONE
   tool call per message from here on — in the last phase you will write into the repository, where a second call in
   a message is the fault that matters most. The report must name this breach (R1).
3. I read your draft in full. My findings are in `IN4/session_review_of_main_text.txt`: TWO MATERIAL (R1, the breach
   above; R2, an error of MINE that your observation O2 found: my failure 5 as I gave it to you is wrong) and ten
   WORDING (R3–R12). My own citation check of the draft: 27 tagged quotations, 0 failures. The draft is otherwise
   accepted.
4. I read your first reading in full: three MATERIAL findings against my texts, all three right. My decisions on
   its 18 findings and three observations are in `IN4/session_decisions_on_pass1.txt`: 17 applied as proposed or in
   substance (two of them by changing the placement plan, as you proposed); finding 18 recorded for the author
   without a change.
5. The gaps in the placement plan that you list are closed by the plan of the last phase: under `EV/process/` you
   will place `subagent_phase1/` (your second conformance file, its output, the comparison of the printed types),
   `subagent_phase2/`, `subagent_phase3/` and `subagent_phase4/`, and under `report_versions/` the report's
   generator, template and tag checker with their outputs. Keep everything in `A` as it is.
6. My own failures are in `IN4/my_failures.txt` (nine items; it replaces the earlier lists).

## New paths
- `IN4` = `SP/pts_inputs_phase4` (read-only): this brief; `session_review_of_main_text.txt`;
  `session_decisions_on_pass1.txt`; `texts/` — the SECOND versions of my three texts; `changes_v1_to_v2.txt` — the
  diff of the first against the second versions; `my_failures.txt` (quote it as given); `session_record/` — my
  transcript audits to Phase 3, my third state check, my citation check of your draft.
- Rule 8 is widened in this phase, beside what Phase 3 opened, for the commission's record
  `docs/m2_plateau_terminal_sliding_instruction_verbatim.md` (your observation O3).

## Task 1 — the final text of the report, in scratch
Make `A/main_text_v2.md` from your generator with a new template version, changing the draft for R1 to R12 as
proposed or in substance, and changing nothing else. If you think a proposal is wrong, do not apply it: say why in
the hand-back. Then:
- `A/changes_main_v1_to_v2.txt`: the diff of `main_text_v1.md` against `main_text_v2.md` (`diff -u`), with one line
  above each hunk saying which of R1–R12 it answers.
- Your tag and fact check on the final text (`A/cite_check_main_v2_out.txt`) and the word count by your rule. The
  final text may have up to 3,000 words of prose.
- The text names files at the paths where they will stand after the last phase (R4, R5): decide the file names
  under `process/subagent_phase1/`, `process/subagent_phase2/` and `process/report_versions/` now, list them in the
  hand-back, and keep the files in `A` unchanged so that the last phase can place them as named.
- For R2: the text quotes `IN4/my_failures.txt` as given (nine items now; one sentence each, or by reference to
  `process/briefs/my_failures_to_phase5.txt`, where the last version of my list will stand — your choice, within
  the word limit).

## Task 2 — your second reading, limited to my changes
Read every changed passage of `IN4/changes_v1_to_v2.txt` in its second version (`IN4/texts/`), against the sources,
as in the first reading; and check for each of your 18 findings that `IN4/session_decisions_on_pass1.txt` describes
truly what the second version does. Passages that did not change are not re-read. Read the commit message's
paragraph "Who wrote what" once more as a whole in its second version: is each sentence true of the commit as it
will be? The two wrap defects that my decisions file names are known and need no finding.
Write `A/review_of_session_texts_pass2.txt`: findings numbered P2-1, P2-2, …, each MATERIAL (it stops the placement
until changed) or WORDING (recorded and reported to the author; I may leave it), with the text, the line, what is
wrong, the evidence and a proposed replacement; and the counts at the end. Do not edit my texts.

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: final text of the report in scratch; second reading done; nothing placed` or
`STOPPED: …`. Then: the final text (path, lines, bytes, sha256, word count); which of R1–R12 you applied as
proposed, which in substance (how), which not (why); your tag and fact check; the file names you fixed for the last
phase; the findings of the second reading as counts by text and class, each MATERIAL finding in one line; every
failure, rerun, breach and harness display with its clock reading — count your own messages with more than one tool
call before you write "none"; what you did not do. Do NOT start any other phase.
