# Brief — M2: focused archive guard; component K and anchor E — Phase P4 (the report's third version; the final staged tree; your reading of my second versions — STILL NOTHING PLACED)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. Phase P3 is accepted. All
earlier briefs stay in force with the changes stated here. This brief is `SP/gka_inputs_p4/brief_gka_p4.md`
(read-only). The commission wins over every brief. Nothing here authorises a staging in git, a commit, a push, a
tag, an amend or any network use. Git stays READ-ONLY. THE REPOSITORY IS NOT CHANGED IN THIS PHASE. No Lean, no
Lake, no verifier, no control run, no evaluation.

New read-only inputs, `IN4` = `SP/gka_inputs_p4`: this brief; `01_after_p3.txt` (my decisions); `audits_phaseP3.txt`;
`session_sample_more/` (two result files of my sample that you had not seen); `texts/` (my second versions of the
README and of the commit message, and their differences from the first).

## 1. What my review of Phase P3 found
1. My script audit of your record (window from my send stamp 02:54:39 UTC): 28 tool calls (17 Bash, 4 Read, 6
   Write, the hand-back); every message with one tool call; no error-flagged result; no `cd` fault; no `lean` or
   `lake` command word; no network; no git mutation; no relative repository path. I read all 17 submitted commands.
   State check at 03:10:16 UTC: 19 entries, nothing staged, the lists unchanged except the one script, the
   untracked digest unchanged.
2. v2: I read every added or changed line; my citation check gives 48 tagged quotations and 0 failures. Accepted
   as the basis; R-1 is as it should be.
3. Your reading of my texts: all twelve findings applied (`IN4/01_after_p3.txt`, item 2; M-1 and M-12 with a
   change each).
4. Your staged tree: my own check (my script, on the 165 staged files, v2 and my two texts) finds 0 status-marker
   lines, 0 paths and 0 entry names of the author's untracked files, and no pasted-content tag id. Your map has
   the digest you report.
5. DECISIONS. (a) Size: your first proposal — leave out `results.jsonl` and `guard_log.txt` of the twelve earlier
   run folders; keep their summaries, scripts and diskutil outputs; keep both r7 run folders complete. (b) WHO
   PLACES: I place both trees, the report and the manifest myself, by script, after this phase; you then check the
   placed tree independently and make the one commit (the next brief). So this phase leaves the repository
   untouched once more.

## Step 1 — the report's third version: `A/text/main_text_v3.md` (from a copy of v2; v2 stays frozen)
V-1  A4: add my two further records (`IN4/session_sample_more/`; take the numbers from the files): a dry run of
     my first 39 cases on the BASE script (34 accepted, 5 refused), and my later 54 cases against candidate v1 on
     the scratch volume (r3: 43 met; the 11 not met are the two planted probes and nine of the twelve cases added
     for G3b). They will be at `guard/session_sample/sample_base_dryrun2_results_scratch_volume.json` and
     `guard/session_sample/sample_v1_r3_v2cases_results_scratch_volume.json`.
V-2  Part C: add Phase P3 — your F8; my audit figures for P3 (28, 0, 0, 0); and replace the bare pattern counts by
     what my look at each match found (`IN4/01_after_p3.txt`, item 5): Phase 1, one true relative path (your B4)
     and one status line inside a grep pattern; Phase 2, two status lines inside grep patterns; P1, four list-file
     patterns; P2 and P3, none.
V-3  A3: say what `guard/controls/earlier_runs/` holds after decision (a) (consoles, result tables, summaries,
     scripts; the per-case logs of the earlier runs are not placed).
V-4  Part C, "What was run": one sentence that this text was frozen before the placement; the placement (by the
     session, by script, from the two staged trees), the subagent's check of the placed tree and the commit are
     recorded in the commit message and in the session's hand-back, not here.
V-5  Part C: my failure list has items 0 to 6 as before; say that later items, if any, are in
     `process/session/my_failures.txt`.
Write `A/text/changes_v2_to_v3.txt` (V-1 to V-5, each APPLIED or NOT APPLIED; every other change listed). Limits:
Summary 230; Part A 1,990; Part B 3,800; Part C 880; the whole 6,700. Tag check into
`A/text/cite_check_main_v3_out.txt`. v3 is frozen when you hand back.

## Step 2 — your reading of my second versions: `A/text/reading_of_session_texts_v2.txt`
Read `IN4/texts/evidence_README_v2.md` and `IN4/texts/commit_message_v2.txt` (the two `.diff` files show what
changed). Per finding M-1 to M-12: APPLIED AS PROPOSED, APPLIED WITH A CHANGE (is the change right?) or NOT
APPLIED. Check my additions against the files and the plan: the README's sentences on the placement and on the
snapshots; its `session_sample/` counts against `IN4/session_sample_more/` and `IN2/session_sample/`; the commit
message's "Who made what" (the session places; you check the placed tree and make the commit — both still ahead:
is each sentence true IF the next phase goes as planned, and is any of them false if it does not?). New findings
N2-1, … with exact replacements; counts at the end.

## Step 3 — the final staged tree: `A/stage_final/` (new; `A/stage/` stays as it is)
As Step 3 of the P3 brief, with: decision (a) applied; your controls README saying what is left out; the log
snapshot retaken at the END of this phase (after v3 is frozen and the reading is written), its `README.txt` with
the time; `process/subagent/text/` now holding `main_text_v1.md`, `main_text_v2.md`, both change lists, both
readings of my texts, `controls_README` sources if they differ from the placed copy, your checker and every
word-count and tag-check output. `A/stage_final/last_map.tsv`: one line per staged file plus the report line, whose
source is the absolute path of `A/text/main_text_v3.md`. Privacy check on every staged file and on v3: both counts
0, or STOP. Report files and bytes in total and per top-level folder, the five largest files, the empty files
(expect none), whether any path contains a space (expect none), and the digest of the map.

## STOP conditions
Rule 12 (a harness refusal). The privacy check is not 0 and 0. A MATERIAL finding on my second versions: finish
the phase's other steps, and say so in the first lines of the hand-back.

## Hand-back P4 (final message; concise)
First line `PHASE P4 COMPLETE: third version of the report, reading of the session's second versions and the final
staged tree in scratch; nothing placed` or `STOPPED: ...`. Then: v3 (path, sha256, lines, words in all and per
part, tag check; V-1 to V-5 in one line each); the reading (M-1 to M-12 in one line each; new findings with their
replacements; counts); the final tree (files, bytes, per folder, the five largest, privacy counts, the map's digest
and line count); every failure, rerun, breach and harness display with its clock reading — count your messages
with more than one tool call, your commands with a relative repository path and your commands with a second `cd`
before you write "none"; whether your context was compacted; what you did NOT do.
