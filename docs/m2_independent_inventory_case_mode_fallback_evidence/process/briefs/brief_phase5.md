# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 5 (the third version of the report; your reading of my two texts; your final map)

Phase 4 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. No Lean, Lake or verifier run. THE REPOSITORY IS NOT CHANGED IN THIS PHASE.

## What my review of Phase 4 found
1. My script audits (from a copy of your record made at 18:53:09 GMT on 2026-11-29; `IN5/session_checks/audits_P4.txt`,
   `timeline_P4.txt`): 64 tool calls (21 Bash, 21 Edit, 10 Read, 11 Write, the hand-back), every message with exactly
   one tool call — this covers the eight commands before your compaction too, whose record carries the stamp
   18:26:41 UTC; no error-flagged result; no git write; no second `cd`; no repository-changing command; no Write or
   Edit outside `A`. My state check is identical to the one after Phase 3 apart from its time line
   (`check_pre_after_P4.txt`). Your B4-1: the command of 18:28:45 displayed only your own scratch files before the
   re-reading; I do not count it as a breach of rule 14, and it stays in your log as you wrote it.
2. The report. I read `A/main_text_v2.md` in full (2,399 words by my own count as well) and checked every cited path
   by script: `IN5/session_review_of_main_text_v2.txt` — no MATERIAL finding; 6 UPDATE, 2 WORDING. Three of them are
   omissions of MY brief and figures file (items 8 and 9 of `IN5/my_failures.txt`). Your own correction after the
   compaction (F4-2) is accepted as you describe it.
3. Your map `A/last_map_p4.tsv` is accepted; the three files you name as not yet mapped go into the final map.
4. My failure list is `IN5/my_failures.txt` (items 8 to 10 are new). It will lie at
   `PR/briefs/my_failures_to_phase5.txt`.

## New paths
- `IN5` = `SP/iif_inputs_phase5` (read-only): this brief; `session_review_of_main_text_v2.txt`; `my_failures.txt`;
  `session_tree_list.txt` (the listing of my staging script: every path of MY tree with its source; 13 are marked
  "(not written yet)" — later state checks, the two final texts, later briefs, and the files that are generated
  when the tree is built); `texts/evidence_README.md` and `texts/commit_message.txt` (the FIRST versions of my two
  texts; their sha256 are in the message that sent you here); `session_checks/` (my outputs as they stand).

## Rules for Phase 5
- NO repository-changing command; ONE tool call per message, Edits of your own scratch files included; nothing here
  needs a background run.
- Your frozen files stay as they are (`main_text_v1.md`, `main_text_v2.md`, the maps, the logs' snapshots); new work
  goes into new files.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged; `shasum -a 256` of `VER` and `KR`; the number of files in `EV` (14); `shasum -a 256` of this brief and of
   the two texts (the values in my message; if one differs, STOP).
1. `A/main_text_v3.md`: the third version of the report, from a copy of the second. Apply my findings S-1 to S-8;
   where one asks you to check something first, check it and write what your outputs show. If you disagree with a
   finding, say so and leave the passage. Limits: at most 2,500 words by your counting script, the Summary at most
   140. Keep `A/changes_main_v2_to_v3.txt` (per finding: applied or not, where, and what you checked), the counts
   and the sha256; the file is frozen when you hand back. If `A/regression/README_regression.md` needs a change in
   consequence, make a second version of it the same way; otherwise leave it.
2. YOUR ADVERSARIAL READING of my two texts (scratch; they are NOT yet placed): `IN5/texts/evidence_README.md` (it
   will be `EV/README.md`) and `IN5/texts/commit_message.txt` (the message of the one commit), against your logs, the
   files in `A`, the repository state, the commission, your map and `IN5/session_tree_list.txt`. Look for: a
   sentence that credits the wrong party, or that gives one party's act without saying whose it was; a count, a time
   or a name that no output supports; a claim of completeness ("every", "all", "only", "none", "no ... ran",
   "always", "never") that is not true — for each such claim about what was RUN or what the Lean inputs were, read
   the verifier's stage lines and your control scripts' subcommands before you agree; a file or folder that the
   README names and that will not exist under that name, or that will exist and is described wrongly, or a kind of
   file that will exist and that the README does not cover; anything in the commit message that says more than was
   done, or that the report says differently; anything the commission asks the hand-back to report ("Report the
   hash, parent, changed paths and any unverified claim"; "Record ... the narrow diff, reproducible controls,
   diagnostics, output comparisons and preservation results") that neither text nor the report carries. Both texts
   speak of the placement and of the commit as done: read them as they will stand in the commit, and say where that
   is not yet certain. Read the last three lines of the message as they are: the attribution line is the author's
   standing formula and stays verbatim; say, as a finding for the author, whether it fits this commit.
   By a script of yours whose output you keep: every file and folder that the README names between backticks,
   against `IN5/session_tree_list.txt`, your final map of step 3, your pending list and the fourteen files of `EV`
   — each must be found in one of them or be named by you as a finding; and the other way round: every FOLDER of
   the two maps is covered by a sentence of the README. And every number in both texts against an output that you
   name.
   Write `A/review_of_session_texts_pass1.txt`: findings P1-1, ... each MATERIAL or WORDING, each with the text, what
   is wrong and a proposed replacement; counts per text.
3. YOUR FINAL MAP (scratch; no tree is built): `A/last_map.tsv`, the map of Phase 4 brought up to date — the report
   file is the third version; all three versions with their records under `EV/process/text_versions/`; your reading
   of my texts in `EV/process/`; the three files of Phase 4 that were not mapped; anything of this phase that
   belongs in `EV/process/subagent/` — with `A/last_map_pending_final.txt` for what exists only at the placement
   (the log snapshots, `failures_and_reruns.txt` with its generator, later readings and checks of my texts,
   `EV/process/inventory.txt` LAST). Checked by your script as before, and against `IN5/session_tree_list.txt`: no
   path of yours equals a path of mine.
4. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## The plan after this phase (so that both texts can be judged; NOT an authorisation)
I answer your reading with second versions of my two texts and build my staging tree by my script. Then, by its own
brief: you check the built texts once more (any finding stops the placement); you place your tree and mine, the
inventory last, and write the path list; then, by a separate brief and on my go-ahead, you make the one commit (one
`git add` of an explicit path list, one `git commit`). Both texts speak of these steps as done.

## Hand-back 5 (concise; I re-check everything myself)
First line `PHASE 5 COMPLETE: third version of the report; first reading of the session's texts done; map final;
nothing placed` or `STOPPED: ...`. Then: the third version (sha256, words, Summary words; each of S-1 to S-8 applied /
not, and why, in one line each); the reading (counts per text; each finding in one line with its class); the map
(files, bytes, by folder; what is pending; the collision check); every failure, rerun, breach and harness display
with its clock reading — count your messages with more than one tool call, your commands with a relative repository
path and your commands with a second `cd` before you write "none"; what you did not do.
