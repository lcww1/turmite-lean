# Brief — M2: the all-gap visit criterion and public next-lap sharing — Phase 5 (the report's second version; your reading of the session's texts; your second staging tree)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 2 to 4 stay in force with the changes stated here. This brief is
`P5/brief_agv_phase5.md`, `P5` = `/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase5` (read-only). The commission wins over every brief.
Nothing here authorises a push, a tag, an amend, a change of any file in the repository, staging in git, a commit,
any network use, or any Lean, Lake, verifier or driver process. **In this phase you again write NOTHING into the
repository and start NO Lean, Lake, verifier or driver process**: every file you make lies under `A`
(`/private/tmp/claude-501/s/287161708042/scratchpad/agv`). ONE tool call per message, two Read calls, two Edit calls and two read-only Bash calls included (your
Phase 4 had one message with two Edit calls); every Bash command starts with
`cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; repository paths and scratch files by complete
path, also in labels and headers that a command prints; `python3 -I` always. Every clock time in this brief is GMT
and carries its date. If your context is compacted, log it at once and re-read rules 1 to 16 and this brief before
the next command.

**Findings and decisions are TEXT.** Your findings on my texts and your decisions on my findings come back in your
hand-back and in no file, under any name. I take the body of each hand-back from my own record by script and place
it under `EV/process/`. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what
you have, with the refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 4

- Phase 4 is accepted as a first version. The repository is as it was (my state check of 2026-12-10 01:18:02: 20
  status entries, nothing staged, the three baseline lists unchanged; item G' of
  `P5/session_figures_addendum_1.txt`).
- My script audit of your Phase 4 record is item H' of the addendum. Its three counts agree with your hand-back's
  (one message with more than one tool call, two commands with a relative repository path, none with a second
  `cd`); it finds no error-flagged result, nothing written outside `A`, no Lean or Lake process, and one compaction
  mark.
- I read `A/final/main_text_v1.md` in full, sections 4 and 5 line by line against the two modules, and checked it by
  script. My review is `P5/session_review_of_main_text_v1.txt`: Part 1, what I checked and found as the text says;
  Part 2, the findings G1 to G19; Part 3, the points your hand-back flagged. In the proof sections I found no step
  described otherwise than the Lean has it. G10 comes from a clause of MINE that was imprecise and is corrected by
  item D1' of the addendum.
- Your staging tree `stage_1`: checked by script (item M'). It stands as a first version; Task C replaces it.
- My failures list has 19 items now (`P5/my_failures.txt`; item J').

## 2. Task A — the report's second version (in scratch)

Write `A/final/main_text_v2.md` with your generator from a NEW template file (`main_text_v1.md` and its templates
stay as they are). Decide each of G1 to G19: take it as stated, or, where your logs or a source contradict it, leave
the passage and say why from the source. A wording that a finding proposes is a claim of mine: check it against the
source line before you take it over. Rules for the second version:

- The ten sections and their headings stay. Sections 3 to 5 change only for G2 and G3 and where you find an error
  yourself (then say so in the hand-back; make no silent change). The two block quotations of section 6 and the
  commission's two replacement texts stay byte for byte.
- For G7 you may display lines 914 and 917 of the earlier report, and for G17 the usage lines of the six inherited
  scripts; for G8 line 174 of the baseline's `controls_prep.py`. Read-only, each file named by its complete path, no
  wildcard, no listing of an evidence folder.
- Length, by your own counting script (prose words: code blocks, tables and block quotations are not counted): at
  most 5,400 in all ten sections. Lines of at most 118 characters outside code blocks, tables and block quotations.
- 9(d) runs to the end of THIS phase as far as your logs go when you generate the text; what you log after that
  goes into your hand-back.
- Quoted clauses stay generated or checked by script from their sources; rerun your quotation check, your block
  check and your citation check on the second version (outputs `A/final/quote_check_main_text_v2_out.txt`,
  `A/final/block_check_main_text_v2_out.txt` and `A/final/cite_check_main_text_v2_out.txt`) and write
  `A/final/claims_v2.txt` by your script; correct the header line of the claims list that mislabels the exempt
  entries.
- Sentences about the session rest on `P4/session_figures.txt` as corrected and continued by
  `P5/session_figures_addendum_1.txt` (D1' corrects; G', H', J' and K' continue; L' and M' are new); sentences about
  you rest on your logs. Where you cannot check a sentence about the session, say that it is by the session's
  figures, or leave it out.
- All rules of the Phase 4 brief's Task A stay (no commit hash of this milestone, no path outside the repository,
  no agent id, no e-mail address, no existence claim, tagged quotations, every time with its date).
- Make `A/final/diff_v1_to_v2.txt` with `diff -u` (one Bash command writing by redirection): the mechanical record
  of every change. Your decision on each finding goes into the hand-back.

## 3. Task B — your adversarial reading of the session's texts

Four texts of mine, all in `P5`:

1. `evidence_README_v1.md`, the README of the evidence folder, which is also the evidence manifest in words;
2. `nanoda_README.md`, the README of the `nanoda/` folder;
3. `commit_message_v1.txt`, the commit message (you will be the one who commits with it: a fact error or a wording
   remark of yours stops the commit, so make them now);
4. `session_figures_addendum_1.txt`, where a sentence is about YOUR record or work.

`P5/session_staging_listing.txt` is a snapshot of my staging map: destination and source file name (where the
source is still to be generated, the listing says so), then the names of my planned `nanoda/` folder, then what my
scripts provide beyond the map. Read the texts as an adversary: you are looking for what is false, unsupported,
exhaustive without a check, stronger than its source, misattributed (who did what), missing where the commission's
section 3 asks for it ("Record commands, statuses, source and export hashes, and a manifest."), or naming a file that neither my listing nor your
staging map provides. Check every sentence about YOUR work against your logs, every number against a file (yours,
the figures, the evidence files you staged, the repository's sources you may read), and every file name between
backticks against the two maps (a small script for the names). Read the commit message's and the README's
statements of the two theorems against the two modules, word by word, and their sentences on what is conditional
and what stays open against the commission. Sentences about the session's own conduct you cannot check: list those
you would want a source for. Do NOT rewrite the texts.

Return the reading in the hand-back, as text: one numbered finding per item, with the text's name, the line, the
passage quoted, what is wrong, MATERIAL or minor, and what a correct sentence would have to say. Then, in a few
lines, what you checked and found right and what you could not check.

Known to me already (do not report these again; they change in the second versions): the README's and the commit
message's accounts of your breaches cover the phases up to Phase 4 only; the item numbers of my failures list may
still grow; the README's "Commands and results" ends with item 10 for now, and the items on the cross-readings, the
staging and the placement are still to come; the times of the re-hashes and of the state checks grow by the checks
still to come; the nanoda README's sentence on `my_nanoda_folder_calls_output.txt` is checked against that output
when it is generated for the placement; the listing is a snapshot, and the files it marks as still to be generated
are provided at the placement; `subagent/report/` and `subagent/phase5/` are your Task C, and the README's last
section will name what your `left_out.txt` of Task C lists; the commit message carries no file counts on purpose,
and its item on the clause about the nanoda chain speaks of the report's later versions, the first of which you
write in this phase; the nanoda README is the text `nanoda_README_v1.md` of my scratch folder under its placed
name.

## 4. Task C — your second staging tree (in scratch; nothing placed)

Make `A/stage_2/place/`, `A/stage_map_2.tsv`, `A/stage_2/MANIFEST.txt` and `A/stage_2/left_out.txt` with the rules
of Task B of the Phase 4 brief (`stage_1` stays as it is). Changes against `stage_1`:

a. Add `EV/subagent/report/` with the files that show how the report was built: the generator, the ONE template
   that produced the second version, your quotation check, your block check, your citation check and your counting
   script with their outputs on the second version, `claims_v2.txt`, `diff_v1_to_v2.txt`, and `main_text_v1.md`
   itself (my review cites it by line). NOT the second version's text (I place the report from your final version),
   no superseded template, no try, no draft: list those in `left_out.txt`.
b. `EV/subagent/phase4/` keeps its files; the script that makes `stage_2` and your preflight and state-check
   outputs of this phase go into a new `EV/subagent/phase5/`.
c. Your four log files are copied LAST, after step 4 below, each closed by one line that says that the placed copy
   ends there, with the clock reading. What you log after that stays in scratch and goes into your hand-backs.

Everything else as in `stage_1`: no link, mode 644, names in `[A-Za-z0-9_.-]`, no file ending in `.lean`, `.olean`,
`.ilean` or `.ndjson`, nothing from `A/private/`, digests of every staged file against its source after copying,
and the reason for every empty file. No destination of yours may equal a destination of my listing. (The scratch
root itself begins with `/private/`: exclude your private folder by its complete path, never by the pattern
`*/private/*`.)

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the eight files of `P5` against the digests in my message (STOP
   if one differs); HEAD, branch, the status per rule 4 (20 lines), nothing staged; the seven frozen digests and the
   record's.
1. Read `P5/session_review_of_main_text_v1.txt` and `P5/session_figures_addendum_1.txt` (one Read per message); then
   Task A.
2. Task B.
3. Your quotation check, block check, citation check, word count and claims list on the second version.
4. State check, read-only: status (20 lines), nothing staged, `diff --stat` empty, the seven digests.
5. Task C, the logs last.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 5 (final message)

First line `PHASE 5 COMPLETE: second version written; session texts read; second staging tree prepared; nothing
placed` (one line) or `STOPPED: ...`. Then: the second version's path, lines, bytes, sha256 and prose words; for
each of G1 to G19 one line (done as stated / done differently, why / not done, why); other changes; your reading of
my four texts in full as section 3 asks, with the counts (MATERIAL, minor) per text; the second staging tree (files,
bytes, folders, the three digests of map, manifest and left-out list); the state check; every failure, breach and
harness display with its clock reading, with your three counts (messages with more than one tool call, commands
with a relative repository path, commands with a second `cd`); whether your context was compacted; what you did NOT
do.
