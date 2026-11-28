# Brief — M2: audit names, guard identity, anchor E: Phase 3 (the report edit; the second version of this milestone's report; your reading of my two texts; your final map)

Phase 2 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. No Lean, Lake or verifier run in this phase (the one production run is made).

## What my review of Phase 2 found
1. My script audits (from a copy of your record made at 18:55:58 GMT on 2026-11-28): 82 tool calls (50 Bash, 15
   Write, 12 Edit, 4 Read, the hand-back); every message with exactly one tool call; no error-flagged result; no git
   write; no second `cd`; exactly TWO repository-writing commands, each alone (18:45:49 the placement, 18:46:14 the
   one run). My own checks: the placed verifier is your second version (sha256 `0a28529b…55f9`, 478 lines; it differs
   from the first by line 439 alone); the thirteen outputs are byte-identical to the previous milestone's, 13 of 13;
   96 records, none private; 36 signature blocks; the run's output ends `verify_parity: PASS`, has 258 `Compiled`
   lines and equals the previous run's captured output; status 20 entries, nothing staged; 7,113 of the 7,114
   baseline hashes hold (the verifier alone differs); the 6,437 archive files and the author's 1,514 files are
   unchanged.
2. You were right about my brief's line 15: as stored it held the two guillemet characters, not the escapes (my
   failure 4; the same transport effect as yours). You did what the prose asked.
3. Your second reading: F-1 and F-2 are adopted as you proposed them. The text to apply is now
   `IN3/final_B5_B7_v2.md` (pairs 1 and 2 unchanged; pair 3 with "so no anchor result is shown to decide K" and the
   party note; pair 4 with the party note). My own application in scratch: lines 129, 137 and 139 change, 171 lines
   kept, 37,105 bytes, sha256 `f446b2934d7d6e56cdec6765204ee7a3d725f8a71062b54a635139dcf05d7a3c`; my citation check of
   that result: 70 tagged quotations, 0 failures.
4. Your first version of this milestone's report: read by me in full; my reading is
   `IN3/session_review_of_main_text_v1.txt` (6 findings: 0 MATERIAL, 3 WORDING, 3 UPDATE).
5. My failure list is `IN3/my_failures.txt` (it replaces the earlier one).

## New paths
- `IN3` = `SP/nfa_inputs_phase3` (read-only): this brief; `final_B5_B7_v2.md`; `session_review_of_main_text_v1.txt`;
  `my_failures.txt`; `texts/evidence_README.md` and `texts/commit_message.txt` (the FIRST versions of my two texts).
- `REP` = `REPO/docs/m2_verifier_repair_terminal_contact_report.md` (sha256 `9a06366d…4c86` now).

## Rule changes for Phase 3
- The repository is changed in this phase by ONE command of yours (step 2), alone in its command apart from the
  leading `cd`, the only tool call of its message, every path absolute. Nothing else is created, changed or staged.
- No polling: if you start anything in the background, wait for its notice.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 20 lines of your last state); nothing
   staged; `shasum -a 256` of `REP` and of `REPO/scripts/verify_parity.sh`.
1. CHECK of the second version of the final text (scratch): are F-1 and F-2 answered in `IN3/final_B5_B7_v2.md` as
   you proposed; is anything else changed against `IN2/final_B5_B7.md` (a diff of the two files). Write
   `A/review_of_final_B5_B7_v2.txt`. A NEW finding of either class: STOP before step 2 and hand back.
2. THE REPORT EDIT. A script of yours applies the four pairs of `IN3/final_B5_B7_v2.md` to a COPY of `REP` in `A`
   (`A/rep_after_edit.md`): each OLD exactly once; the result has the sha256 of point 3 above and 171 lines and
   differs from `REP` in exactly lines 129, 137 and 139; your citation checker passes on the WHOLE result (say the
   count); keep the script's output and a unified diff of `REP` against the result. If any of this fails: STOP. Then
   ONE command, alone:
   `cp <A>/rep_after_edit.md /Users/liamwelsh/Claude/turmite-lean/docs/m2_verifier_repair_terminal_contact_report.md`
   (write `<A>` out in full). Then read-only: sha256; mode 644; `git -C … diff --numstat` for that path (expected
   `3 3`); the status (one more ` M` line: 21 lines).
3. `A/main_text_v2.md`: the second version of this milestone's report. Apply my findings S-1 to S-6 (if you disagree
   with one, say so and leave the passage); bring every sentence that Phase 3 makes untrue up to date (the Summary's
   last sentence, section 3, section 5, section 6: your later failures and mine from `IN3/my_failures.txt`). Limits:
   at most 2,000 words by your counting script, Summary at most 140. Keep `A/changes_main_v1_to_v2.txt`, the check
   output and the hash; frozen when you hand back.
4. YOUR ADVERSARIAL READING of my two texts (scratch; they are NOT yet placed): `IN3/texts/evidence_README.md` (it
   will be `EV/README.md`) and `IN3/texts/commit_message.txt` (the message of the one commit), against your logs, the
   files in `A`, the repository state, the commission and the placement plan (your map; the Phase 2 brief's plan;
   point 6 below). Look for: a sentence that credits the wrong party; a count, a time or a name that no output
   supports; a claim of completeness ("every", "all", "only", "none", "no … ran") that is not true; a file or folder
   that the README names and that will not exist, or that will exist and is described wrongly; anything in the
   commit message that says more than was done. Read the last three lines of the message as they are: the
   attribution line is the author's standing formula and stays verbatim; say, as a finding for the author, whether
   it fits this commit. Write `A/review_of_session_texts_pass1.txt`: findings P1-1, … each MATERIAL or WORDING, each
   with the text, what is wrong and a proposed replacement; counts per text.
5. YOUR FINAL MAP (scratch; no tree is built): `A/last_map.tsv`, your draft brought up to date — the report-edit
   files of step 2 under `EV/report_edit/`; the second version of this milestone's report with its records under
   `EV/process/text_versions/`, and as the report file itself; your readings of my texts in `EV/process/` — with
   `A/last_map_pending.txt` for what exists only at the placement (the log snapshots, `failures_and_reruns.txt`,
   later readings, the inventory). Checked by your script as before.
6. Changes to the plan, for steps 4 and 5: your three readings of my B5/B7 text stay in `EV/report_edit/` only (as
   you mapped them); my three versions of that text are in `EV/process/` (`proposed_B5_B7.md`, `final_B5_B7.md`,
   `final_B5_B7_v2.md`); the inventory is `EV/evidence_inventory.txt`; my staging tree will hold `EV/README.md`,
   `EV/orchestrator_checks/`, and my files of `EV/process/` with `process/briefs/` and
   `process/session_text_versions/`.
7. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## Hand-back 3 (concise)
First line `PHASE 3 COMPLETE: report edited; second version of the milestone text; first reading done; map final;
nothing else placed` or `STOPPED: …`. Then: the check of the second version of the text; the report edit (the one
command with its clock readings; sha256; numstat; citation count); the second version of your text (sha256, words;
each of S-1 to S-6 applied / not, and why); the reading (counts per text; each finding in one line with its class);
the map (files, bytes, by folder; what is pending); every failure, rerun, breach and harness display with its clock
reading — count your messages with more than one tool call, your commands with a relative repository path and your
commands with a second `cd` before you write "none"; what you did not do.
