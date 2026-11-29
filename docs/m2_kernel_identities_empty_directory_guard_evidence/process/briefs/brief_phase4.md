# Brief — M2: kernel declaration identities and the empty-directory guard: Phase 4 (your second reading of my two texts; nothing is placed)

Phase 3 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY. No Lean, Lake or verifier run. THE REPOSITORY IS NOT CHANGED IN THIS PHASE.

## What my review of Phase 3 found
1. My script audits (from a copy of your record made at 02:06:48 GMT on 2026-11-29; `IN4/session_checks/
   audits_P3.txt`): 104 tool calls (32 Bash, 39 Edit, 24 Read, 8 Write, the hand-back), every message with exactly
   one tool call; no error-flagged result; no git write; no second `cd`; no repository-changing command; no command
   naming a repository path in relative form. My state check at 02:06:56 GMT is identical to the one after Phase 2
   apart from its time line (`IN4/session_checks/check_after_phase3_output.txt`).
2. The report. I read `A/main_text_v2.md` in full and checked its new statements against files:
   `IN4/session_review_of_main_text_v2.txt` — NO FINDING. The second version is the FINAL version of the report; no
   third version is asked for. It stays the report file of your map.
3. Your two discrepancies: the miscount in my S-16 is mine (item 8 of `IN4/my_failures.txt`); the final pending list
   under the name `A/last_map_pending_final.txt` is accepted.
4. Your reading of my two texts (21 findings): every finding is adopted or answered, none rejected:
   `IN4/session_decisions_on_readings.txt`. The SECOND versions of the two texts are `IN4/texts/evidence_README.md`
   (169 lines) and `IN4/texts/commit_message.txt` (90 lines); `IN4/changes_v1_to_v2.txt` holds the two unified diffs.
5. My tree is now defined by a script, not by a plan: `IN4/stage_kie.py`; its listing is
   `IN4/session_tree_list.txt` (68 paths; 12 marked "(not written yet)": the two final texts, the two state checks
   still to come, four files that are generated when the tree is built — the messages, the clock snapshot, the
   audits, the decisions — two outputs regenerated then (`session_commands_check_output.txt`,
   `copied_scripts_check_output.txt`), and the brief and the failure list of Phase 5). The tree itself is built
   only after this reading.
6. New evidence of mine that the second versions cite (`IN4/session_checks/`): `pathconf_probe_record.txt` (my
   probe before the first brief: the command and its output as my record holds them),
   `session_commands_check.py` with `session_commands_check_output_so_far.txt` (my own Bash commands by kind) and
   `copied_scripts_check.py` with `copied_scripts_check_output_so_far.txt`.
7. My failure list is `IN4/my_failures.txt` (it replaces the earlier one; items 8 to 11 are new).

## The plan after this phase (so that both texts can be judged; NOT an authorisation)
If this reading ends without a finding, the placement phase follows by its own brief: I build my tree with
`stage_kie.py`; you check the built README against both trees (any finding stops the placement); you place your
files and mine, each tree by your script, the inventory last; then, by a separate brief and on my go-ahead, you make
the one commit (one `git add` of an explicit path list, one `git commit`). Both texts speak of these steps as done:
read them as they will stand in the commit, on this plan.

## New paths
- `IN4` = `SP/kie_inputs_phase4` (read-only): this brief; `session_review_of_main_text_v2.txt`;
  `session_decisions_on_readings.txt`; `my_failures.txt`; `changes_v1_to_v2.txt`; `stage_kie.py`;
  `session_tree_list.txt`; `session_checks/` (`audits_P3.txt`, `check_after_phase3_output.txt`,
  `pathconf_probe_record.txt`, `session_commands_check.py`, `session_commands_check_output_so_far.txt`,
  `copied_scripts_check.py`, `copied_scripts_check_output_so_far.txt`); `texts/evidence_README.md` and
  `texts/commit_message.txt` (the SECOND versions).

## Rules for Phase 4
- NO repository-changing command; ONE tool call per message, Edits included; no background run.
- Your frozen files stay as they are; new work goes into new files.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the 21 lines of your last state); nothing
   staged; `shasum -a 256` of the two placed files; the number of files in `EV` (14).
1. YOUR SECOND ADVERSARIAL READING (pass 2) of the second versions, each IN FULL, not only the changed passages —
   a changed sentence can be wrong in a new way. The lens of pass 1 applies again (the wrong party; a count, a time
   or a name without an output; a claim of completeness that is not true; a file or folder named and absent, or
   present and described wrongly, or a kind of file present and not covered; the commit message saying more than
   was done or other than the report). In addition:
   (a) each of your 21 findings: is it answered in the texts as `IN4/session_decisions_on_readings.txt` says;
   (b) by a script of yours whose output you keep (`A/readme_names_pass2.py`, `A/readme_names_pass2_output.txt`):
       every file and folder that the README names between backticks, against `IN4/session_tree_list.txt`, your
       `A/last_map.tsv`, your `A/last_map_pending_final.txt` and the fourteen files of `EV` — each must be found in
       one of them, or be named by you as a finding; and the other way round: every FOLDER of the two maps is
       covered by a sentence of the README;
   (c) every number in both texts (151/50, 38/6, 7,332, 6,653, 106, 1,514, 40, 669, 665, 42, 36, 96, four, seven,
       three, two 40 MB images, ...) against an output that you name.
   Write `A/review_of_session_texts_pass2.txt`: findings P2-1, ... each MATERIAL or WORDING, each with the text,
   what is wrong and a proposed replacement; counts per text; if there is none, the words NO FINDING for that text.
   One name is expected to match nothing yet and is not a finding: `check_of_session_texts_….txt` — it is the output
   of your check in the placement phase (`A/check_of_session_texts_final.txt`, to be placed in `EV/process/`).
2. Your map: bring `A/last_map_pending_final.txt` up to date under a NEW name if this phase changes what is pending
   (the second reading now exists; the placement check's output is to come). `A/last_map.tsv` stays unless a file of
   yours must be added; if so, a new file name and your check again.
3. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged.

## Hand-back 4 (concise; I re-check everything myself)
First line `PHASE 4 COMPLETE: second reading of the session's texts done; nothing placed` or `STOPPED: ...`. Then:
the reading (counts per text; each finding in one line with its class, or NO FINDING); the outcome of (a), (b) and
(c) in one line each; the map (what changed, what is pending); every failure, rerun, breach and harness display with
its clock reading — count your messages with more than one tool call, your commands with a relative repository path
and your commands with a second `cd` before you write "none"; what you did not do.
