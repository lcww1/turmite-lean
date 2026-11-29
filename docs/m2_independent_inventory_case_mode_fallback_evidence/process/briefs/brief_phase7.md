# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 7 (your check of my third README; PLACEMENT; inventory; path list)

Phase 6 is accepted: your second reading stopped the placement, as the brief prescribes. This brief continues the
earlier ones: their paths, rules and the commission stay in force, with the changes below. Nothing here authorises a
staging, a commit, a push, a tag or any network use. Git stays READ-ONLY in this phase. The commit is a later,
separate go-ahead; it will be yours to make, by ONE `git add` of an explicit path list and ONE `git commit`. No
Lean, Lake or verifier run.

## What my review of Phase 6 found
1. My script audits (from a copy of your record made at 19:59:14 GMT on 2026-11-29): 32 tool calls (11 Bash, 6 Edit,
   9 Read, 5 Write, the hand-back), every message with exactly one tool call; no error-flagged result; no git write;
   no second `cd`; no repository-changing command; nothing written outside `A`. My state check is identical to the
   one after Phase 3 apart from its time line.
2. The report: my own `diff` of your third and fourth versions shows T-1 and T-2 in my words and nothing else. The
   FOURTH version (`A/main_text_v4.md`, sha256 `a3fe1e3e…e1db`) is the final report: the report file of your tree.
   There is no fifth version.
3. Your second reading: all four findings are adopted or answered: `IN7/session_decisions_on_second_reading.txt`.
   The THIRD version of the README is `IN7/texts/evidence_README.md` (209 lines; `IN7/changes_v2_to_v3.txt` is the
   diff). P2-1: the sentence now names the list that the report quotes (items 0 to 10 of
   `process/briefs/my_failures_to_phase5.txt`) and the last list before the commit, which is now
   `process/briefs/my_failures_to_phase7.txt`. P2-2 and P2-4: in your words. P2-3 is answered by YOUR tree: place
   the check of the report's fourth version (`main_text_v4_check…`) in `process/subagent/scripts_and_checks/`,
   beside the third version's, not in `process/text_versions/`. One more change of mine: "after each of Phases 1 to
   6" for my state checks (my tree now carries the one after Phase 6). The commit message has no third version:
   `IN7/texts/commit_message.txt` is its second version, byte for byte.
4. My staging tree is built anew (`ST` below) with the third README, the audits and the message of Phase 6, my
   decisions on both readings, this brief and my failure list (`IN7/my_failures.txt`, item 15 is new; it is my LAST
   list before the commit). The first build (`SP/iif_stage_1`) is superseded: do not use it.

## New paths
- `IN7` = `SP/iif_inputs_phase7` (read-only): this brief; `session_decisions_on_second_reading.txt`;
  `my_failures.txt`; `changes_v2_to_v3.txt`; `texts/evidence_README.md` (the THIRD version) and
  `texts/commit_message.txt` (the second version, unchanged).
- `ST` = `SP/iif_stage_2` (read-only; it exists when you read this): my staging tree. `ST/place/` holds, at
  repository-relative paths, my files of the evidence folder (`README.md`, `orchestrator_checks/`, `process/` with
  `process/briefs/` and `process/session_text_versions/`). `ST/MANIFEST.txt` lists each with sha256, size, path and
  source; its own sha256 is in the message that sent you here. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_independent_inventory_case_mode_fallback_evidence` (fourteen files now).
- `RPT` = `REPO/docs/m2_independent_inventory_case_mode_fallback_report.md` (it does not exist yet).

## Rule changes for Phase 7
- You CREATE files in the repository only as this brief says. Each command that writes into `REPO` is ALONE in its
  command apart from the leading `cd`, is the only tool call of its message, and names every path in absolute form.
  Nothing existing is overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination
  exists, STOP and tell me. You change no other file: the placed verifier and driver, the fourteen outputs of the
  run and the commission's record stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place once frozen, moved or deleted. No
  polling, no background run.
- After a compaction: log it, re-read the rules, and before you write who observed or decided something, check it
  against your logs.
- What you log after you take the snapshots of your logs for the placement does not enter the commit; I report it to
  the author in my hand-back, from your hand-back and your logs.

## Step 0 — preflight
`date -u`; HEAD; branch; the status of rule 4 (expected: the 21 lines of your last state); nothing staged;
`shasum -a 256` of this brief, of the two texts and of `ST/MANIFEST.txt` (compare them with the values in my message;
if one differs, STOP).

## Step 1 — your check of the third README (scratch; BEFORE any placement)
Every changed passage of `IN7/changes_v2_to_v3.txt`, read in the third version against the same sources as before.
Say for each of P2-1 to P2-4 whether it is answered. By your script (a new one or the one of pass 2, output kept):
every file and folder that the third README names between backticks is in `ST/MANIFEST.txt`, in your final map as
step 4 will build it, among the fourteen files of `EV`, or in the repository; and every number in it has its source.
Confirm that `IN7/texts/commit_message.txt` equals the second version that you read in Phase 6.
Write `A/check_of_session_texts_final.txt` (findings P3-1, ... each MATERIAL or WORDING, with the text, what is wrong
and a proposed replacement; if there is none, the words NO FINDING). ANY finding of either class: STOP here, place
nothing, hand back — I decide before anything of my texts is placed. (A clause that becomes true only by an act of
this phase or by the commit is not a finding if the act is planned in this brief; list such clauses.)

## Step 2 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path begins `docs/m2_independent_inventory_case_mode_fallback_evidence/`; no file ends in `.lean`,
`.olean`, `.ilean` or `.ndjson`; no link; every file has mode 644 and every directory 755; no destination exists in
`REPO` yet; no path of mine equals a path of your tree; the staged `README.md` and `process/commit_message.txt`
equal the two files of `IN7/texts/` byte for byte. If anything fails: STOP.

## Step 3 — placement of my tree (ONE command, alone, full paths written out)
`cp -R -n ST/place/docs/m2_independent_inventory_case_mode_fallback_evidence/. REPO/docs/m2_independent_inventory_case_mode_fallback_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the fourteen outputs of the run
are unchanged; `EV` holds exactly the fourteen and the manifest's files.

## Step 4 — your files, through a staging tree of your own (TWO placement commands)
Build `A/last_stage/place/docs/...` (files copied from `A`, mode 644, directories 755; nothing in `A` changed) with
a manifest `A/last_stage/MANIFEST.txt` (sha256, size, repository-relative path, source) and a NEW final map
`A/last_map_final.tsv` (`<repository-relative path><TAB><source path relative to SP>`; the earlier maps stay as
they are); a file that you generate for the tree is first written to a path in `A` outside the tree, and that path
is its source. The tree holds:
- `docs/m2_independent_inventory_case_mode_fallback_report.md` — `A/main_text_v4.md`, byte for byte;
- under `EV`: everything of your map `A/last_map.tsv` (the report row excepted, which is the line above), with what
  was pending: the fourth version of the report with its count of record, its diff and the record of its changes
  under `process/text_versions/`, and its check in `process/subagent/scripts_and_checks/`; your logs of Phases 5, 6
  and 7 as snapshots taken when you build the tree (your logs go on afterwards, which is expected);
  `process/failures_and_reruns.txt`, generated by your script from the logs and snapshots, with that script; the
  state captures and hand-backs up to the snapshot; `process/review_of_session_texts_pass2.txt` and
  `process/check_of_session_texts_final.txt`, each with the script and output of its checks; the final map with its
  check script and output.
  The names that my README gives for your files must be the names in your tree: check them by script against the
  README's text.
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside the report file and `EV`; no path that my manifest also holds; none
of the fourteen outputs; not `process/inventory.txt`). Then the two commands, each alone:
1. `cp -n A/last_stage/place/docs/m2_independent_inventory_case_mode_fallback_report.md REPO/docs/m2_independent_inventory_case_mode_fallback_report.md`
2. `cp -R -n A/last_stage/place/docs/m2_independent_inventory_case_mode_fallback_evidence/. REPO/docs/m2_independent_inventory_case_mode_fallback_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 5 — LAST: the inventory (one placement command)
Generate `A/inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/process/inventory.txt` (alone), and check it against the files once written. (Its generator
stays in `A`; it is not placed.)

## Step 6 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the one modified tracked file
(`scripts/verify_parity.sh`) and every untracked file that is not the author's (the author's are `backups/` and
`docs/postrelease_*`), taken from `git -C ... ls-files --others --exclude-standard` and `git -C ... diff --name-only`.
Report its count by top directory; `scripts/plateau_terminal_sliding/KernelReference.lean` and the commission's
record must be in it. Do NOT run `git add`.

## Step 7 — state check and hand-back
The status of rule 4; nothing staged; `EV`: number of files, no forbidden suffix, no link, no executable bit.
Hand-back 7 (concise): first line `PHASE 7 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: ...`; then the check of my third README (each of P2-1 to P2-4 answered / not; findings, if any; the
clauses that become true later); the manifest check of my tree; the
placements with their clock readings (three `cp` commands and one `install`); your tree (number of files by folder;
manifest sha256); the inventory (lines, sha256); the path list (count, by top directory, its sha256); every failure,
rerun, breach and harness display with its clock reading — count your messages with more than one tool call, your
commands with a relative repository path and your commands with a second `cd` before you write "none"; what you did
not do. Do NOT run `git add` or `git commit`.
