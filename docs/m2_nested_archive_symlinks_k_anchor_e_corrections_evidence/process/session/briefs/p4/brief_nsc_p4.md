# Brief — M2: nested archive symlinks; K and anchor E corrections — Phase P4 (the report's third version, your second reading of my two texts, the tree staged again; nothing placed in the repository)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief (paths, rules
1 to 16), the changes of the paper brief (rules 7, 8, 9) and the P3 brief's list of MY paths stay in force. This
brief is `SP/nsc_inputs_p4/brief_nsc_p4.md` (read-only); `IN4` = `SP/nsc_inputs_p4`. The commission wins over every
brief. Nothing here authorises a push, a tag, an amend, a change or deletion of an existing repository file,
`git add`, a commit, or any network use. Git stays READ-ONLY. No `lean`, no `lake`, no control run, no rerun of the
driver. You write only under `A/text/`, `A/stage_p4/` and the log files of `A`. One tool call per message (rule 2):
after a compaction too — re-read the briefs one Read per message.

## What I checked of Phase P3 (so you know what stands)
1. Your record, by script, from my send stamp taken from the record (20:37:05 UTC): `IN4/audits_p3.txt`. 205 tool
   calls (73 Bash, 61 Edit, 62 Read, 8 Write, the hand-back); 236 + 205 = the 441 of the whole record; three messages
   with two tool calls (record stamps 21:23:01, 21:48:21, 21:58:00 — your B9, B10, B11); two error-flagged results
   (21:23:02, a Read of a path that does not exist — your F10; 22:01:35 — your F14). I looked at every pattern
   match: the two "lean or lake" matches (20:58:31, 21:31:07) are grep commands whose search pattern holds the word;
   the two "python without -I" matches (22:00:33, 22:00:46) are your log texts "python3 on PATH", the interpreter
   itself called with -I; the two "protected location" matches (20:41:41, 20:52:25) are a log line that mentions a
   path as text and a read of the control run's own results.jsonl. One read-only git status (22:01:35). No breach
   beyond the three you logged.
2. `A/text/main_text_v2.md` (sha256 e5b5278f…d898), read in full; my citation check: 104 tagged quotations, 0
   failures (`IN4/cite_check_main_text_v2.txt`). P3-1 to P3-10 are made as asked. Your entries 11 to 23 accepted; I
   read the harness lines for entry 11 (run_case, run_lifecycle) and they say what you say.
3. Your reading of my texts: ACCEPTED in full. I recounted T-6 (386 of 390; 390 of 394; the four others) and T-12
   (6 of 56 on each volume) from both r10 result files. The five FACT findings are item 7 of `IN4/my_failures.txt`.
   The third versions of my texts are in IN4. The coverage items C-a to C-d changed the plan: the commit message is
   now COMPLETED AFTER the placement, from the outputs of my checks, and is no longer copied into the evidence
   folder (so no sentence about those checks is written before its evidence exists).
4. `A/stage_final/place/`: 118 files, 14,176,223 bytes, no link, none of my paths; my names check of it: 0 on every
   line. State of the repository after P3 (22:05:44 GMT, my script): unchanged — 19 status entries, nothing staged.
5. Four things in the report need correcting: P4-1, P4-2, P4-3 and P4-6(b) below. My part in each is in items 6,
   9 and 8 of `IN4/my_failures.txt` and in point 3 above. That is why there is a third version.

## Step 1 — the report's third version: `A/text/main_text_v3.md`, and `A/text/changes_v2_v3.txt`
Copy v2 to v3 and change v3 only; v2 stays frozen. One numbered entry per change, as before. Part B and the
Summary must stay byte-identical to v2's (check it by script and say so) unless you find an error there; a change
of your own is welcome where you find an error, a rewording for taste is not.

Required changes:
- **P4-1 (Part C, "Starting point and preservation", first bullet).** "and again at 20:34 GMT" is attached to
  "HEAD … on" the PREVIOUS milestone's branch; that holds for 18:25:32 only (my figures file was wrong: item 6).
  The facts: displayed at 18:25:32 GMT on 2026-12-02: HEAD c03ea00f… on
  lean/m2-focused-archive-guard-component-k-anchor-e-2026-12-01, sole parent b6363a65…, toolchain
  leanprover/lean4:v4.34.1. The session created this milestone's branch at c03ea00f at 18:25:59 GMT (reflog). At
  20:34:03 GMT it displayed the commit with its sole parent again (git rev-list --parents) and that reflog entry;
  HEAD was then on this milestone's branch (its state check of 20:33:44 GMT).
- **P4-2 (A1, second paragraph).** "the base (the placed script)" is ambiguous now that v4 is the placed script
  (A2: "v4, placed"). Say: the base (the script as committed at c03ea00f, the placed one when r10 ran).
- **P4-3 (Part C, the audits).** Replace "The P2 audit also lists one command naming a protected location
  (20:16:59), not called a breach by the session." by the facts (item 8): the audit's line "naming a protected
  location" comes from a pattern that also matches the strings .jsonl and .claude; its three matches in P2 and P3
  (20:16:59, 20:41:41, 20:52:25) are two reads of the first lines of the control run's own results.jsonl in the
  subagent's scratch folder and one log line that mentions a path as text; the session looked at each; none names a
  protected location as a path to open. (You know your own three commands: say so if a fact here is wrong.)
- **P4-4 (Part C, the audits).** Add the P3 figures of item 1 above, with what the pattern matches were, and: in
  the whole record up to the P3 hand-back, by the session's script (`IN4/subagent_tool_starts_output_p4.txt`), 177
  Bash commands, of which the two grep commands are the only matches for lean or lake as a command word, one
  command starts the driver (19:19:00, the production run) and none starts the full verifier; 441 tool calls in
  all. Last sentence: Phase P4 and the commit phase are audited after this text is frozen; those figures are in
  the session's hand-back.
- **P4-5 (Part C, the session's failures).** Items 5 to 9 of `IN4/my_failures.txt` added, one clause each with
  its written time.
- **P4-6 (Part C, "Starting point and preservation", the last two bullets).** (a) The state checks: add the one
  after P3 (22:05:44 GMT), same result as the four before it. (b) Replace the last bullet by the order that will
  hold: after this text is frozen follow the placement (the session's, by script); the session's comparison of the
  placed tree with the parent by path, mode and blob, its archive check and its recomputation of the untracked
  count and digest; the subagent's check of the placed tree; the commit. The session records the placement and
  those checks in the commit message, whose paragraph on them it completes after them (so the evidence folder
  holds no copy of the message), and the comparison of the finished commit with its parent in its hand-back.
- **P4-7 (Part C, "Who did what").** Bring it up to date with this phase (your two readings of my two texts; the
  third version); nothing else.
- **P4-8 (Part C, your own list).** Your failures, breaches, harness displays and compactions as logged when v3 is
  frozen: F14 and Phase P4's among them.

Limits, by your counting script: Summary at most 220 words; Part A at most 1,860; Part B at most 2,950; Part C at
most 1,650; the whole at most 6,450. Every tagged quotation verified by your checker (`check_text_v3.py` if it must
change; keep its outputs). Every number from an output or a file you name; no blanket conduct sentence; no
untracked file name of the author anywhere. `A/text/main_text_v3.md` is frozen when you hand back.

## Step 2 — your second reading of my two texts: `A/text/review_of_session_texts_v3.txt`
`IN4/evidence_README_v3.md` and `IN4/commit_message_v3.txt`, against `IN3`'s second versions (make the two line
diffs yourself and keep them in `A/text/`), the evidence you hold, the report v3 and the commission.
1. For each of T-1 to T-17 and C-a to C-e: RESOLVED, NOT RESOLVED or RESOLVED WITH A NEW PROBLEM, with the new
   sentence quoted and the file and line that supports or contradicts it.
2. Every sentence that is new or changed against the second versions: read it adversarially; findings U-1, …,
   each FACT or WORDING as before. For the message's paragraph 4, the outputs its counts rest on are in IN4:
   `session_commands_check_output_p4.txt` (my own commands), `subagent_tool_starts_output_p4.txt` and
   `audits_p3.txt` (your record), `no_eval_check_output_p4.txt`, `sim_words_check_output_p4.txt`. They are reruns
   of today 22:16 GMT; I rerun them after this phase, before the placement.
3. The message's paragraph 5 is a TEMPLATE, marked as such, with <...> for values not known yet. Read its wording
   and its plan: say whether each sentence can be true if the procedure is followed, and what in it you will be
   able to check yourself in the commit phase (you will compare your own results with the completed paragraph
   before you commit; a disagreement stops the commit). List it under "not checkable now".
4. The list of sentences not checkable now, updated. Counts at the end as in the first reading.
The paths of MINE that will exist in the placed folder but not in your tree: those of the P3 brief's list, and
`E/process/session/**` in general. The commit message is not among the placed files.

## Step 3 — the tree staged again: `A/stage_p4/` (LAST step)
A fresh build by a copy of your staging script (`A/stage_p4/stage_p4_tree.py`); `A/stage/` and `A/stage_final/`
stay as they are. Same layout and rules as Step 3 of the P3 brief, with these differences:
- the map `A/stage_p4/last_map.tsv`: its report line's source is the absolute path of `A/text/main_text_v3.md`;
- `E/process/subagent/text/`: everything it held, and `main_text_v3.md`, `changes_v2_v3.txt`, the v3 checks and
  their outputs, `review_of_session_texts_v3.txt` with its diffs, check scripts and outputs;
- `E/process/subagent/`: the log snapshot retaken now, as the last act before the privacy check, with the
  `README.txt` giving the new time and saying that the logs go on;
- none of my paths;
- the PRIVACY CHECK rerun on every file of `A/stage_p4/place/` and on `main_text_v3.md`: 0 and 0, or STOP.
Compare the tree with `A/stage_final/place/` and report new, changed and byte-identical files (counts), and files
and bytes in total and per top-level folder. If the controls README must change, say why in the change file.

## STOP conditions
Rule 12 (a harness refusal: stop, retry nothing, hand back). The privacy check is not 0 and 0. A FACT finding on my
third versions that touches a claim of the report: finish the other steps and say so in the first lines of the
hand-back. A required change that you find wrong against a source or against your own record: do not make it; say
why.

## What follows this phase (for your planning; nothing of it now)
My staging and the placement by script; then the commit phase, yours: an independent check of the placed tree,
the comparison of your results with the message's completed paragraph 5, `git add` by path list, the staged
comparison with the parent, the commit, read-only verification. Its brief comes with it.

## Hand-back P4 (final message; concise)
First line `PHASE P4 COMPLETE: third version frozen; second reading of the session's texts done; tree staged again;
nothing placed` or `STOPPED: ...`. Then: the text v3 (path, sha256, lines, words in all and per part, tag check
result, whether Summary and Part B are byte-identical to v2's); the change file (count of entries, mine and yours;
each of yours in one line); the second reading (the status of each T and C item in one line each; each new finding
in one line; the sentences not checkable now); the tree (files, bytes, per folder, new / changed / identical
against `A/stage_final/`, privacy counts, the map's sha256 and line count); every failure, breach and harness
display of this phase with its clock reading taken from a display of your log — count your messages with more than
one tool call, your commands with a relative repository path and your commands with a second `cd` before you write
"none"; whether your context was compacted; what you did NOT do.
