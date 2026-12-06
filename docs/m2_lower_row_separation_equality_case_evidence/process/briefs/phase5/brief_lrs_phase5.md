# Brief — M2: lower-row separation and the equality case — Phase 5 (the report's second version; your reading of the session's texts; your second staging tree)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules)
and the briefs of Phases 1b to 4b stay in force with the changes stated here. This brief is
`P5/brief_lrs_phase5.md`, `P5` = `SP/lrs_inputs_phase5` (read-only). The commission wins over every brief. Nothing
here authorises a push, a tag, an amend, a change of any file in the repository, staging in git, a commit, any
network use, or any Lean, Lake, verifier or driver process. **In this phase you again write NOTHING into the
repository**: every file you make lies under `A` (`SP/lrs`). ONE tool call per message; every Bash command starts
with `cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; scratch files by complete path.

**Findings and decisions are TEXT.** As since Phase 4b: your findings on my texts and your decisions on my findings
come back in your hand-back and in no file, under any name. I take the body of each hand-back from my own record by
script and place it under `EV/process/`. If the harness refuses a tool call again: stop, do not retry, do not
rename, and hand back what you have, with the refused content between `=====BEGIN <path>=====` and
`=====END <path>=====` lines.

## 1. What stands after Phase 4b

- Phase 4b is accepted as a first version. My script audit of your record and my state checks are items G' and H'
  of `P5/session_figures_addendum_1.txt`; they agree with your hand-back (one message with two Edit calls; one
  error-flagged Bash result at 14:26:51).
- I read `A/final/main_text_v1_r1.md` in full, against the sources, and checked it by script. My review is
  `P5/session_review_of_main_text_v1.txt`: what I checked and found as the text says, then the findings G1 to G12.
  G1 is an error of MINE that your text took over. In the mathematics of sections 5 and 6 I found no step that
  does not follow; G7, G8 and G12 are about wording and citations there.
- Your staging tree `stage_1`: checked by script (item N). It stands as a first version; Task C replaces it.
- My failures list has 24 items now (`P5/my_failures.txt`; item J').

## 2. Task A — the report's second version (in scratch)

Write `A/final/main_text_v2.md` (`main_text_v1.md` and `main_text_v1_r1.md` stay as they are). Decide each of G1 to
G12: take it as stated, or, where your logs or a source contradict it, leave the passage and say why from the
source. G12 is a suggestion and yours to decide. Rules for the second version:

- The ten sections and their headings stay. Sections 5 and 6 change only where G7, G8 and G12 ask, or where you
  find an error yourself (then say so in the hand-back; make no silent change).
- Lengths, by your own counting script (prose words: code blocks, tables and block quotations are not counted):
  sections 1 to 4 and 7 to 10 together at most 3,400; sections 5 and 6 together at most 4,300. Lines of at most
  118 characters outside code blocks, tables and block quotations.
- Quoted clauses stay generated or checked by script from their sources; rerun your quotation check and your
  claims list on the second version (`A/final/claims_v2.txt` by your script).
- Sentences about the session rest on `P4/session_figures.txt` as corrected and continued by
  `P5/session_figures_addendum_1.txt` (items C4', G', H', J', L to R); sentences about you rest on your logs.
  Where you cannot check a sentence, write "by the session's figures" or leave it out.
- Make `A/final/diff_v1_r1_to_v2.txt` with `diff -u` (one Bash command writing by redirection): the mechanical
  record of every change. Your decision on each finding goes into the hand-back.

## 3. Task B — your adversarial reading of the session's texts

Four texts of mine, all in `P5`:

1. `evidence_README_v1.md`, the README of the evidence folder, which is also the evidence manifest in words;
2. `nanoda_README.md`, the README of the `nanoda/` folder;
3. `commit_message_v1.txt`, the commit message (you will be the one who commits with it: a fact error or a wording
   remark of yours stops the commit, so make them now);
4. `session_figures_addendum_1.txt`, where a sentence is about YOUR record or work.

`P5/session_staging_listing.txt` is a snapshot of my staging map (destination, source file name; "not written yet"
= generated just before the placement) followed by the names of my staged `nanoda/` folder. Read the texts as an
adversary: you are looking for what is false, unsupported, exhaustive without a check, stronger than its source,
misattributed (who did what), missing where the commission's section 4 asks for it, or naming a file that neither
my listing nor your staging map provides. Check every sentence about YOUR work against your logs, every number
against a file (yours, the figures, the evidence folder, the repository's sources you may read), and every file name
between backticks against the two maps (a small script for the names). Read the commit message's statement of the
two theorems and of the paper corollary against the module and against your section 5, word by word. Sentences
about the session's own conduct you cannot check: list those you would want a source for. Do NOT rewrite the
texts.

Return the reading in the hand-back, as text: one numbered finding per item, with the text's name, the line, the
passage quoted, what is wrong, MATERIAL or minor, and what a correct sentence would have to say. Then, in a few
lines, what you checked and found right and what you could not check.

Known to me already (do not report these again; they change in the second versions): the README's counts of your
breaches and the commit message's bullets cover the phases up to Phase 4b only; the listing is a snapshot, and
these names of the README are provided later and are not in it: `orchestrator_checks/check_after_phase*_output.txt`
(copies of my state-check outputs), `main_text_check_output_v*.txt`, `check_subagent_stage_*_output.txt`,
`process/subagent_handback_*.txt` other than the one of the Phase 4 stop, the briefs and inputs of this and later
phases under `process/briefs/`, and `subagent/report/`, which is your Task C; the README's last section will name
what your `left_out.txt` of Task C lists; the commit message carries no file counts on purpose.

## 4. Task C — your second staging tree (in scratch; nothing placed)

Make `A/stage_2/place/`, `A/stage_map_2.tsv`, `A/stage_2/MANIFEST.txt` and `A/stage_2/left_out.txt` with the rules
of Task B of the Phase 4 brief (`stage_1` stays as it is). Changes against `stage_1`:

a. The three full listings of your `shasum -c` runs over the tracked list (`subagent/phase1/shasum_tracked_check.txt`,
   `subagent/driver_development/shasum_tracked_check_p2.txt`, `subagent/runs_of_record/shasum_tracked_check_p3.txt`)
   are NOT placed. Place instead, at the same places, one summary file for each (the same names with `_summary`
   before `.txt`), written by one script: the command as run, its start and end from your clock, the number of
   lines, the number of lines ending in `: OK`, the number of other lines, and the sha256 and size of the full
   listing. Count from the listings now; list the three listings in `left_out.txt` with this reason.
b. Add `EV/subagent/report/` with the files that show how the report was built: the assembler, the ONE template
   that produced the second version, your quotation check and your counting script with their outputs on the second
   version, your claims script and `claims_v2.txt`, `diff_v1_r1_to_v2.txt`, and `main_text_v1_r1.md` itself (my
   review cites it by line). NOT the second version's text (I place the report from your final version), not the
   first assembly `main_text_v1.md`, no dry run, no superseded template: list those in `left_out.txt`.
c. `EV/subagent/phase4/` keeps `make_stage_1.py` and gains the script that makes `stage_2`. Classify the output file
   of each staging command in `left_out.txt` instead of leaving it unclassified.
d. Your four log files are copied LAST, after step 4 below, each closed by one line that says that the placed copy
   ends there, with the clock reading. What you log after that stays in scratch and goes into your hand-backs.

Everything else as in `stage_1`: no link, mode 644, names in `[A-Za-z0-9_.-]`, no file ending in `.lean`, `.olean`,
`.ilean` or `.ndjson`, nothing from `private/`, digests of every staged file against its source after copying.

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the eight files of `P5` against the digests in my message; HEAD,
   branch, unfiltered status (21 entries), nothing staged; the six frozen digests and the record's.
1. Read `P5/session_review_of_main_text_v1.txt` and `P5/session_figures_addendum_1.txt`; then Task A.
2. Task B.
3. Your quotation check, word count and claims list on the second version.
4. State check, read-only: status (21 entries), nothing staged, `diff --stat` empty, the seven digests.
5. Task C, the logs last.

## Hand-back 5 (final message)

First line `PHASE 5 COMPLETE: second version written; session texts read; second staging tree prepared; nothing
placed` (one line) or `STOPPED: ...`. Then: the second version's path, lines, bytes, sha256 and the two word counts;
for each of G1 to G12 one line (done as stated / done differently, why / not done, why); other changes; your
reading of my four texts in full as section 3 asks, with the counts (MATERIAL, minor) per text; the second staging
tree (files, bytes, folders, the three digests of map, manifest and left-out list); the state check; every failure,
breach and harness display with its clock reading, with your three counts (messages with more than one tool call,
commands with a relative repository path, commands with a second `cd`); whether your context was compacted; what
you did NOT do.
