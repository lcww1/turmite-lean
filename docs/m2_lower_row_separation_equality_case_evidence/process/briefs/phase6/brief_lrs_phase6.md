# Brief — M2: lower-row separation and the equality case — Phase 6 (the report's third version; your second reading of the session's texts; your third staging tree)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules)
and the briefs of Phases 1b to 5 stay in force with the changes stated here. This brief is
`P6/brief_lrs_phase6.md`, `P6` = `SP/lrs_inputs_phase6` (read-only). The commission wins over every brief. Nothing
here authorises a push, a tag, an amend, a change of any file in the repository, staging in git, a commit, any
network use, or any Lean, Lake, verifier or driver process. **In this phase you again write NOTHING into the
repository**: every file you make lies under `A` (`SP/lrs`). ONE tool call per message; every Bash command starts
with `cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; scratch files by complete path.

**Findings and decisions are TEXT**, as since Phase 4b: they come back in your hand-back and in no file, under any
name. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what you have, with the
refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 5

- Phase 5 is accepted. My script audit of your record, my state check and my check of `stage_2` are items H'', G''
  and N' of `P6/session_figures_addendum_2.txt`; they agree with your hand-back (one message with two Edit calls;
  one error-flagged Bash result at 15:21:20).
- Your reading of my texts: 17 findings, all accepted. My decision on each, with the line of the second version
  that carries it, is `P6/session_decisions_on_reading_v1.txt`: twelve change the text they were raised on, one is
  corrected in addendum 2, three change my listing and one (the attribution formula) is noted. Two faults of mine
  that your reading showed are items 25 and 26 of `P6/my_failures.txt`: the word limit stated in two ways (you were
  right on G11), and the names that my listing of Phase 5 left out.
- The report's second version: I checked it by script, read your `diff_v1_r1_to_v2.txt` in full and the new
  sentence of 6.2 against the parent's lines 73 and 75. My review is `P6/session_review_of_main_text_v2.txt`: four
  findings, H1 to H4, all in sections 1, 9 and 10. The lengths of the second version are accepted by the worded
  measure (item O').

## 2. Task A — the report's third version (in scratch)

Write `A/final/main_text_v3.md` (the earlier versions stay as they are). Decide each of H1 to H4: take it as stated,
or, where your logs or a source contradict it, leave the passage and say why from the source. Rules:

- Sections 2 to 8 do not change, unless you find an error yourself (then say so in the hand-back; no silent
  change). Sections 5 and 6 of the third version are byte-identical to those of the second: show it by a
  comparison in your quotation or counting script, or by a `diff` of the two extracted parts.
- Lengths by the "prose" column of your `count_main_text_v2.py` (use it unchanged, or a copy under a new name that
  differs only in the file it reads): sections 1 to 4 and 7 to 10 together at most 3,500; sections 5 and 6 together
  at most 4,300. Lines of at most 118 characters outside code blocks, tables and block quotations.
- Rerun your quotation check and your claims list on the third version (`A/final/claims_v3.txt`).
- Sentences about the session rest on my figures as corrected and continued by the two addenda; sentences about
  you rest on your logs. Where you cannot check a sentence, write "by the session's figures" or leave it out.
- Make `A/final/diff_v2_to_v3.txt` with `diff -u` (one Bash command writing by redirection).

## 3. Task B — your second adversarial reading of the session's texts

The second versions, all in `P6`:

1. `evidence_README_v2.md`;
2. `nanoda_README_v2.md`;
3. `commit_message_v2.txt` (you will be the one who commits with it: a fact error or a wording remark of yours
   stops the commit, so make them now);
4. `session_figures_addendum_2.txt`, where a sentence is about YOUR record or work;
5. `session_decisions_on_reading_v1.txt`: for each of your 17 findings, does the second version do what my decision
   says, at the line it names? Where I decided differently from your proposed fix (README 5; commit message 5), is
   the decision's reason right?

`P6/session_staging_listing.txt` is the second version of my listing. It now has a part for what my staging script
provides beyond my own map: the report, the evidence manifest `MANIFEST.sha256`, the four destinations under
`process/subagent_staging/` (your left-out list, manifest and map, and your notes if you write any), the bodies of
your hand-backs, the files of `P5` and `P6` under `process/briefs/`, and the names it takes by pattern at the
placement. Rerun your name check against this listing and your own map.

Read as in Phase 5: you are looking for what is false, unsupported, exhaustive without a check, stronger than its
source, misattributed, missing where the commission's section 4 asks for it, or naming a file that neither map
provides. Read the CHANGED passages word by word (the decisions file names them), then each text once as a whole
for a sentence that a change has left inconsistent with another. Do NOT rewrite the texts.

**This reading is meant as the last before the placement.** Return it in the hand-back, as text: for each of the
five texts either the line `<name>: no finding` or its findings, numbered, each with the line, the passage quoted,
what is wrong, MATERIAL or minor, and what a correct sentence would have to say. ANY finding, material or minor, is
answered by a new version and a new reading of the changed passages before anything is placed; so report a remark
now and do not keep one for the commit.

Known to me already (do not report): the README's counts of your breaches end with the hand-back of Phase 5 and
say so, and `process/orchestrator_transcript_audits.txt` continues them; these files are written just before the
placement and are "not written yet" in the listing: the README itself (from the last version you have read), the
final commit message, the final failures list, my clock, the joined audits, messages and decisions, and the outputs
of my last checks; the commit message carries no file counts on purpose.

## 4. Task C — your third staging tree (in scratch; nothing placed)

Make `A/stage_3/place/`, `A/stage_map_3.tsv`, `A/stage_3/MANIFEST.txt` and `A/stage_3/left_out.txt` with the rules
of Task C of the Phase 5 brief (`stage_1` and `stage_2` stay as they are). Changes against `stage_2`:

a. `EV/subagent/report/`: the files that show how the THIRD version was built take the place of the second
   version's (the template that produced it, the quotation check and the counting script with their outputs on the
   third version, your claims script and `claims_v3.txt`); `diff_v1_r1_to_v2.txt` and `main_text_v1_r1.md` stay;
   `diff_v2_to_v3.txt` and `main_text_v2.md` are added (my second review cites the second version by line). NOT the
   third version's text (I place the report from it). What is superseded goes into `left_out.txt` with that reason.
b. `EV/subagent/phase6/`: the script that makes `stage_3`, the digests of this phase's state checks, and your name
   check with its output if you rerun it as a script.
c. `left_out.txt` also names, each on its own line with the reason "the staging tree's own list, written after the
   classification": `A/stage_map_3.tsv`, `A/stage_3/MANIFEST.txt` and `A/stage_3/left_out.txt`; and the earlier
   trees `stage_1/` and `stage_2/` with their maps as superseded. My staging script copies the three lists of
   `stage_3` to `process/subagent_staging/` as `stage_map.tsv`, `MANIFEST.txt` and `left_out.txt`.
d. The three `_summary.txt` files stay as staged in `stage_2`. Your four log files are copied LAST, after step 4
   below, each closed by one line that says that the placed copy ends there, with the clock reading. What you log
   after that stays in scratch and goes into your hand-backs.

Everything else as in `stage_2`: no link, mode 644, names in `[A-Za-z0-9_.-]`, no file ending in `.lean`, `.olean`,
`.ilean` or `.ndjson`, nothing from `private/`, digests of every staged file against its source after copying, the
privacy check against the author's untracked names.

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the nine files of `P6` against the digests in my message; HEAD,
   branch, unfiltered status (21 entries), nothing staged; the six frozen digests and the record's.
1. Read `P6/session_review_of_main_text_v2.txt` and `P6/session_figures_addendum_2.txt`; then Task A.
2. Task B.
3. Your quotation check, word count and claims list on the third version.
4. State check, read-only: status (21 entries), nothing staged, `diff --stat` empty, the seven digests.
5. Task C, the logs last.

## Hand-back 6 (final message)

First line `PHASE 6 COMPLETE: third version written; session texts read a second time; third staging tree prepared;
nothing placed` (one line) or `STOPPED: ...`. Then: the third version's path, lines, bytes, sha256 and the two word
counts; that sections 5 and 6 are unchanged, with how you showed it; for each of H1 to H4 one line (done as stated /
done differently, why / not done, why); other changes; your second reading as section 3 asks, text by text; the
third staging tree (files, bytes, folders, the three digests of map, manifest and left-out list); the state check;
every failure, breach and harness display with its clock reading, with your three counts for this phase (messages
with more than one tool call, commands with a relative repository path, commands with a second `cd`); whether your
context was compacted; what you did NOT do.
