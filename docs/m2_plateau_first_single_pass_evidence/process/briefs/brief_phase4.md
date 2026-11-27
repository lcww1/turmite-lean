# Brief — M2 plateau first single pass: Phase 4 (second version of the report; your second reading of my changes)

Phase 3 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force.
Nothing here authorises a commit, a staging, a push, a tag, a placement into the repository or any network use. THIS
PHASE CHANGES NOTHING IN THE REPOSITORY: everything you write goes to `A`.

## What my review of Phase 3 found
1. My script audit of your Phase 3 (from a copy of your record made at 17:06:12 GMT): 76 tool calls (39 Bash, 29
   Read, 7 Write, the hand-back); no message with more than one tool call; no error-flagged result; every Bash
   command with the leading `cd` and no other; no network; no git write; nothing written outside `A`. My script
   counted one Lean run and one deletion: both are your one command of 16:43:15, whose search pattern contains the
   words; I displayed it. It agrees with your hand-back. Your conversation was compacted once (16:28:31 GMT, your
   log); you re-read the rules, as rule 14 asks.
2. I read your draft in full. My findings are in `IN4/session_review_of_main_text.txt`: ONE MATERIAL (R1: the
   earlier Lean theorems stand under "not rerun" although this milestone compiled their modules again) and ten
   WORDING. The draft is otherwise accepted: the targets table, the two principal statements, sections 3, 4 and 7.
3. I read your first reading in full. My decisions on its 24 findings are in `IN4/session_decisions_on_pass1.txt`:
   23 applied as proposed or in substance; finding 23 not applied to the attribution line (the formula of the
   series' commits), with a paragraph "Who wrote what" added above it instead.
4. A fault of mine that your draft found, now in my list as item 7: my first brief's note (a) calls
   `first_single_pass_contact` unfolded.

## New paths
- `IN4` = `SP/fsp_inputs_phase4` (read-only): this brief; `session_review_of_main_text.txt`;
  `session_decisions_on_pass1.txt`; `texts/` — the SECOND versions of my three texts; `changes_v1_to_v2.txt` — the
  diff of the first against the second versions; `my_failures.txt` — my list as it now stands (it replaces the
  earlier ones; quote it as given); `orchestrator_clock_snapshot_entries_1_to_11.txt` — my record, with entry 11.

## Task 1 — the second version of the report, in scratch
Make `A/main_text_v2.md` from your generator with a new template version, changing the draft for R1 to R11 as
proposed or in substance, and changing nothing else. If you think a proposal is wrong, do not apply it: say why in
the hand-back. Then:
- `A/changes_main_v1_to_v2.txt`: the diff of `main_text_v1.md` against `main_text_v2.md` (`diff -u`), with one line
  above each hunk saying which of R1–R11 it answers.
- Your tag and fact check on the second version (`A/cite_check_main_v2_out.txt`) and the word count by your rule.
  The second version may have up to 3,000 words of prose.
- For R7: keep ready, for the last phase, the output of your baseline check and its script as they are in `A` (no
  rerun); the text cites them at the paths R7 names.
- For R10: the text quotes `IN4/my_failures.txt` as given, in place of the earlier list.

## Task 2 — your second reading, limited to my changes
Read every changed passage of `IN4/changes_v1_to_v2.txt` in its second version (`IN4/texts/`), against the sources,
as in the first reading; and check for each of your 24 findings that `IN4/session_decisions_on_pass1.txt` describes
truly what the second version does. Passages that did not change are not re-read. For finding 23, read the new
paragraph "Who wrote what" of the commit message: is each of its sentences true of the commit as it will be?
Write `A/review_of_session_texts_pass2.txt`: findings numbered P2-1, P2-2, …, each MATERIAL (it stops the placement
until changed) or WORDING (recorded and reported to the author; I may leave it), with the text, the line, what is
wrong, the evidence and a proposed replacement; and the counts at the end. Do not edit my texts.

## Hand-back 4 (concise)
First line `PHASE 4 COMPLETE: second version of the report in scratch; second reading done; nothing placed` or
`STOPPED: …`. Then: the second version (path, lines, bytes, sha256, word count); which of R1–R11 you applied as
proposed, which in substance (how), which not (why); your tag and fact check; the findings of the second reading as
counts by text and class, each MATERIAL finding in one line; every failure, rerun, breach and harness display with
its clock reading; what you did not do. Do NOT start any other phase.
