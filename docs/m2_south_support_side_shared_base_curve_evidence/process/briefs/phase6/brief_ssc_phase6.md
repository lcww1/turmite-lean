# Brief — M2: the south support side and a shared base curve — Phase 6 (the report's third version; your second reading of the session's texts; your third staging tree)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules 1
to 16) and the briefs of Phases 1b to 5 stay in force with the changes stated here. This brief is
`P6/brief_ssc_phase6.md`, `P6` = `/private/tmp/claude-501/s/287161708042/scratchpad/ssc_inputs_phase6` (read-only).
The commission wins over every brief. Nothing here authorises a push, a tag, an amend, a change of any file in the
repository, staging in git, a commit, any network use, or any Lean, Lake, verifier or driver process. **In this
phase you again write NOTHING into the repository and start NO Lean, Lake, verifier or driver process**: every file
you make lies under `A` (`/private/tmp/claude-501/s/287161708042/scratchpad/ssc`). ONE tool call per message: an
Edit of a script and the Bash command that runs it are two messages, and so are two Read calls. Every Bash command
starts with `cd /Users/liamwelsh/Claude/turmite-lean && ` and holds no other `cd`; scratch files by complete path.

**Findings and decisions are TEXT**, as in Phase 5: they come back in your hand-back and in no file, under any
name. If the harness refuses a tool call: stop, do not retry, do not rename, and hand back what you have, with the
refused content between `=====BEGIN <path>=====` and `=====END <path>=====` lines.

## 1. What stands after Phase 5

- Phase 5 is accepted. My script audit of your record, my state check and my check of `stage_2` are items A'', B''
  and M'' of `P6/session_figures_addendum_2.txt`. They agree with your hand-back: one message with more than one
  tool call (record stamp 02:50:43; your log has it at 02:50:55), no error-flagged result, no compaction in Phase 5.
  My audit counts one `lake` command word in your Phase 5: it is the pattern of your grep of 02:43:13 and starts
  nothing (a limit of my audit's rule, my failures item 27).
- Your reading of my texts: 18 findings, twelve on the README and six on the commit message. I verified each
  against a source and accepted all 18. `P6/session_decisions_on_reading_v1.txt` gives, for each, what I displayed,
  the decision and the lines of the second version that carry it; it also lists six changes of my own (S1 to S6).
  The four false sentences that your reading showed are item 28 of `P6/my_failures.txt`.
- The report's second version: I checked it by script and read your `diff_v1_to_v2.txt` in full. G1 to G7 are
  carried out. My review is `P6/session_review_of_main_text_v2.txt`: four findings, H1 to H4, each from what
  happened after the second version was generated or from a count that a later phase has overtaken. None concerns
  sections 3 to 7.
- `subagent/phase4/` with five files (the state check added) is accepted. Two claims lists in `subagent/report/`
  were right for `stage_2`; the third version gets one.

## 2. Task A — the report's third version (in scratch)

Write `A/final/main_text_v3.md` with your generator from a NEW template file (the earlier versions and their
templates stay as they are). Decide each of H1 to H4: take it as stated, or, where your logs or a source contradict
it, leave the passage and say why from the source. Rules:

- Sections 3 to 7 do not change, unless you find an error yourself (then say so in the hand-back; no silent
  change). Show that sections 3 to 7 of the third version are byte-identical to those of the second: a `diff` of
  the two extracted parts, or a comparison in a script, with its output in a file under `A/final/`.
- Length, by your own counting script: at most 5,600 prose words in all ten sections. Lines of at most 118
  characters outside code blocks, tables and block quotations.
- 9(d) runs to the moment you generate the text; H1 (iv) asks for the one sentence that says where later events are
  recorded. What you log after that goes into your hand-back.
- Rerun your quotation check, your citation check, your word count and your claims list on the third version
  (outputs `A/final/quote_check_main_text_v3_out.txt`, `A/final/cite_check_main_text_v3_out.txt` and
  `A/final/claims_v3.txt`).
- Sentences about the session rest on `P4/session_figures.txt` as corrected and continued by the two addenda;
  sentences about you rest on your logs. Where you cannot check a sentence, write "by the session's figures" or
  leave it out.
- All rules of the Phase 4 brief's Task A stay (no commit hash of this milestone, no path outside the repository,
  no agent id, no e-mail address, no existence claim, tagged quotations).
- Make `A/final/diff_v2_to_v3.txt` with `diff -u` (one Bash command writing by redirection).

## 3. Task B — your second adversarial reading of the session's texts

The texts, all in `P6`:

1. `evidence_README_v2.md`;
2. `commit_message_v2.txt` (you will be the one who commits with it: a fact error or a wording remark of yours
   stops the commit, so make them now);
3. `session_decisions_on_reading_v1.txt`: for each of your 18 findings, does the second version do what my decision
   says, at the lines it names, and is the source I name for it right? The changes S1 to S6 are new text of mine:
   read them as you read the first versions;
4. `session_figures_addendum_2.txt`, where a sentence is about YOUR record or work;
5. `session_review_of_main_text_v2.txt`, where its part "what I checked" says something you can check.

`P6/nanoda_README.md` is the file you read in Phase 5 (compare the two digests yourself); it needs no second
reading unless they differ. `P6/session_staging_listing.txt` is the second snapshot of my staging map; it has a
third part for what my staging script provides beyond the map. Rerun your name check on the README and the commit
message against this listing and your own map of `stage_2`.

Read as in Phase 5: you are looking for what is false, unsupported, exhaustive without a check, stronger than its
source, misattributed, missing where the commission's section 4 asks for it, or naming a file that neither map
provides. Read the CHANGED passages word by word (the decisions file names their lines), then each text once as a
whole for a sentence that a change has left inconsistent with another. Do NOT rewrite the texts.

**This reading is meant as the last before the placement.** Return it in the hand-back, as text: for each of the
five texts either the line `<name>: no finding` or its findings, numbered, each with the line, the passage quoted,
what is wrong, MATERIAL or minor, and what a correct sentence would have to say. ANY finding, material or minor, is
answered by a new version and a new reading of the changed passages before anything is placed; so report a remark
now and do not keep one for the commit.

Known to me already (do not report): the README's and the commit message's counts of your breaches end with the
hand-back of Phase 5 and say so, and `process/orchestrator_transcript_audits.txt` continues them; the README names
`subagent/phase6/` and "the template of the placed version" in advance, for what Task C below asks; these files are
written just before the placement and are "not written yet" in the listing: the README itself (from the last
version you have read), the final commit message, the final failures list, my clock, the joined audits, messages
and decisions, and the outputs of my last checks; the commit message carries no file counts on purpose.

## 4. Task C — your third staging tree (in scratch; nothing placed)

Make `A/stage_3/place/`, `A/stage_map_3.tsv`, `A/stage_3/MANIFEST.txt` and `A/stage_3/left_out.txt` with the rules
of Task C of the Phase 5 brief (`stage_1` and `stage_2` stay as they are). Changes against `stage_2`:

a. `EV/subagent/report/`: the files that show how the THIRD version was built take the place of the second
   version's: the generator, the template that produced the third version, your quotation check, your citation
   check and your counting script with their outputs on the third version, your claims script with ONE claims list
   (`claims_v3.txt`), and the output that shows sections 3 to 7 unchanged. `diff_v1_to_v2.txt` and
   `main_text_v1.md` stay; `diff_v2_to_v3.txt` and `main_text_v2.md` are added (my second review cites the second
   version by line). NOT the third version's text (I place the report from it). What is superseded goes into
   `left_out.txt` with that reason.
b. `EV/subagent/phase6/`: the script that makes `stage_3`, your preflight and state-check outputs of this phase,
   and your name check with its output if you rerun it as a script.
c. `left_out.txt` also names, each on its own line with the reason "the staging tree's own list, written after the
   classification": `A/stage_map_3.tsv`, `A/stage_3/MANIFEST.txt` and `A/stage_3/left_out.txt`; and the earlier
   trees `stage_1/` and `stage_2/` with their maps, as superseded. My staging script copies the three lists of
   `stage_3` to `process/subagent_staging/` as `stage_map.tsv`, `MANIFEST.txt` and `left_out.txt`.
d. Your four log files are copied LAST, after step 4 below, each closed by one line that says that the placed copy
   ends there, with the clock reading. What you log after that stays in scratch and goes into your hand-backs.

Everything else as in `stage_2`: no link, mode 644, names in `[A-Za-z0-9_.-]`, no file ending in `.lean`, `.olean`,
`.ilean` or `.ndjson`, nothing from `private/`, digests of every staged file against its source after copying, the
reason for every empty file, the privacy check against the author's untracked names.

## Steps

0. Preflight, read-only: `date -u`; the sha256 of the nine files of `P6` against the digests in my message (STOP
   if one differs); HEAD, branch, the status per rule 4 (21 lines), nothing staged; the seven frozen digests and the
   record's.
1. Read `P6/session_review_of_main_text_v2.txt` and `P6/session_figures_addendum_2.txt` (one Read per message); then
   Task A.
2. Task B.
3. Your quotation check, citation check, word count and claims list on the third version.
4. State check, read-only: status (21 lines), nothing staged, `diff --stat` empty, the seven digests.
5. Task C, the logs last.

### STOP conditions
Rule 12 (a harness refusal: stop at once, no retry in any form). A digest of step 0 differs. The status shows an
entry that this brief does not expect.

## Hand-back 6 (final message)

First line `PHASE 6 COMPLETE: third version written; session texts read a second time; third staging tree prepared;
nothing placed` (one line) or `STOPPED: ...`. Then: the third version's path, lines, bytes, sha256 and prose words;
that sections 3 to 7 are unchanged, with how you showed it; for each of H1 to H4 one line (done as stated / done
differently, why / not done, why); other changes; your second reading as section 3 asks, text by text; the third
staging tree (files, bytes, folders, the three digests of map, manifest and left-out list); the state check; every
failure, breach and harness display with its clock reading, with your three counts for this phase and in all
(messages with more than one tool call, commands with a relative repository path, commands with a second `cd`);
whether your context was compacted; what you did NOT do.
