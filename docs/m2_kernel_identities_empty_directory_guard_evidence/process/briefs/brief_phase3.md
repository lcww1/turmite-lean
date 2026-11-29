# Brief — M2: kernel declaration identities and the empty-directory guard: Phase 3 (the second version of the report; your reading of my two texts; your final map)

Phase 2 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. No Lean, Lake or verifier run in this phase (the one production run is made). THE REPOSITORY IS NOT
CHANGED IN THIS PHASE: no command of yours creates, changes, moves or deletes anything under `REPO`.

## What my review of Phase 2 found
1. My script audits (from a copy of your record made at 01:14:23 GMT on 2026-11-29; submitted tool inputs and record
   stamps only; `IN3/session_checks/audits_P2.txt`): 273 tool calls (56 Bash, 75 Edit, 123 Read, 18 Write, the
   hand-back); no error-flagged result; no git write; no second `cd`; no Write or Edit outside `A`. Two messages
   with more than one tool call, as you reported: 00:07:05 (three Edit calls, your B-2) and 00:42:00 (two Edit calls,
   your B-5: the record stamps them 00:42:00 and 00:42:03 UTC, during the production run; the compaction's record
   carries 00:47:03 UTC, after the run's end at 00:45:12). Exactly THREE repository-changing commands: 00:40:53 and
   00:41:00 (the two placements, each alone) and 00:41:36 (the run: the brief's command line character for
   character). One Bash command between a background launch and its notice (00:26:29, your B-3: an `echo` to
   /dev/null); none between 00:41:36 and 00:49:02.
2. My own checks after the run (all in `IN3/session_checks/`): the state check (21 status entries; 7,330 of 7,332
   tracked files as at the baseline, the two others the placed scripts; all 6,653 archive files and all 1,514 of the
   author's untracked files unchanged); the thirteen outputs identical to the blobs at `06fc1f00` and to the working
   tree, 13 of 13; the stream by my own decoder: 96 records, 96 distinct identities, the trailer true, the
   transcript the records' texts; 36 signature blocks; the placed files equal your final versions; the captured
   output equal to the previous milestone's; by modification time the run wrote the fourteen files of `EV` and
   rewrote the six statement files, nothing else outside `.git` and `.lake`, and nothing under `.lake`.
3. Your v1 -> v2 diffs: by my own `diff -u` one hunk per file, comment lines only, the two wordings as I gave them.
   My `git diff` of `06fc1f00` against the placed files has the same hunks as your diffs (266 and 62 lines).
4. My guard sample again, on the PLACED verifier (40 runs on my own two images, 01:19:50 GMT): 0 mismatches;
   `pathconf(docs, 11)` gave 1 on the case-sensitive image and 0 on the other.
5. My reading of `A/main_text_v1.md` (in full): `IN3/session_review_of_main_text_v1.txt` — 16 findings: 0 MATERIAL,
   10 WORDING, 6 UPDATE. Most of the UPDATE findings are things my Phase 2 brief did not give you (my figures) or
   squeezed out (its word limit): see item 6 of `IN3/my_failures.txt`.
6. My failure list is `IN3/my_failures.txt` (it replaces the earlier one).

## New paths
- `IN3` = `SP/kie_inputs_phase3` (read-only): this brief; `session_review_of_main_text_v1.txt`; `my_failures.txt`;
  `session_checks/` (my check outputs as they stand: `audits_P2.txt`, `bash_timeline_P2.txt`, `baseline_out.txt`,
  `check_after_phase2_output.txt`, `thirteen_outputs_check_output.txt`, `my_stream_check_output.txt`,
  `production_run_writes_check_output.txt`, `my_guard_spot_output_v2.txt`, `pathconf_key_check_output.txt`,
  `no_eval_check_output.txt`, `untracked_list_digest.txt`); `session_tree_plan.txt` (the plan of MY staging tree);
  `texts/evidence_README.md` and `texts/commit_message.txt` (the FIRST versions of my two texts).

## Rule changes for Phase 3
- Rule 11 becomes: NO repository-changing command in this phase (see above). Rule 2 stays as it is: ONE tool call
  per message, Edits of your own scratch files included — count before you send; B-2 and B-5 were this.
- Nothing in this phase needs a background run. If you start one all the same: no Bash command until its notice.
- Your frozen files of Phases 1 and 2 stay as they are (`main_text_v1.md`, the logs' snapshots, the map draft); new
  work goes into new files.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged; `shasum -a 256` of the two placed files; the number of files in `EV` (14).
1. `A/main_text_v2.md`: the second version of this milestone's report, from a copy of the first. Apply my findings
   S-1 to S-16; where one asks you to check something first, check it and write what your logs and results show
   (cite your own evidence where you have it, mine where only I have it, each with its path as placed). If you
   disagree with a finding, say so and leave the passage. Bring every other sentence that is no longer true up to
   date. Limits: at most 2,400 words by your counting script, the Summary at most 140. Keep
   `A/changes_main_v1_to_v2.txt` (per finding: applied or not, where, and what you checked), the count and character
   outputs and the sha256; the file is frozen when you hand back. If `A/regression/README_regression.md` needs a
   change in consequence, make a second version of it the same way; otherwise leave it.
2. YOUR ADVERSARIAL READING of my two texts (scratch; they are NOT yet placed): `IN3/texts/evidence_README.md` (it
   will be `EV/README.md`) and `IN3/texts/commit_message.txt` (the message of the one commit), against your logs, the
   files in `A`, the repository state, the commission, your map and `IN3/session_tree_plan.txt`. Look for: a
   sentence that credits the wrong party, or that gives one party's act without saying whose it was; a count, a time
   or a name that no output supports; a claim of completeness ("every", "all", "only", "none", "no ... ran") that is
   not true; a file or folder that the README names and that will not exist under that name, or that will exist and
   is described wrongly, or a kind of file that will exist and that the README does not cover; anything in the
   commit message that says more than was done, or that the report says differently; anything the commission asks
   the hand-back to report that neither text nor the report carries. Both texts speak of the placement and of the
   commit as done: read them as they will stand in the commit, and say where that is not yet certain. Read the last
   three lines of the message as they are: the attribution line is the author's standing formula and stays
   verbatim; say, as a finding for the author, whether it fits this commit. Write
   `A/review_of_session_texts_pass1.txt`: findings P1-1, ... each MATERIAL or WORDING, each with the text, what is
   wrong and a proposed replacement; counts per text.
3. YOUR FINAL MAP (scratch; no tree is built): `A/last_map.tsv`, your draft brought up to date — the report file is
   the second version; both versions with their records under `EV/process/text_versions/`; your reading of my texts
   in `EV/process/`; anything of this phase that belongs in `EV/process/subagent/` — with `A/last_map_pending.txt`
   for what exists only at the placement (the log snapshots, `failures_and_reruns.txt` regenerated, later readings,
   `EV/process/inventory.txt` LAST). Checked by your script as before, and against `IN3/session_tree_plan.txt`: no
   path of yours equals a path of mine.
4. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## Hand-back 3 (concise; I re-check everything myself)
First line `PHASE 3 COMPLETE: second version of the report; first reading of the session's texts done; map final;
nothing placed` or `STOPPED: ...`. Then: the second version (sha256, words, Summary words; each of S-1 to S-16
applied / not, and why, in one line each); the reading (counts per text; each finding in one line with its class);
the map (files, bytes, by folder; what is pending; the collision check); every failure, rerun, breach and harness
display with its clock reading — count your messages with more than one tool call, your commands with a relative
repository path and your commands with a second `cd` before you write "none"; what you did not do.
