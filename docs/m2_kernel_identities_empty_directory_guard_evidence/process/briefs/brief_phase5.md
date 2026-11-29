# Brief — M2: kernel declaration identities and the empty-directory guard: Phase 5 (check of my third README; PLACEMENT; inventory; path list)

Phase 4 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE `git add` of an
explicit path list and ONE `git commit`. No Lean, Lake or verifier run.

## What my review of Phase 4 found
1. My script audits (from a copy of your record made at 02:28:32 GMT on 2026-11-29): 36 tool calls (9 Bash, 6 Edit,
   15 Read, 5 Write, the hand-back), every message with exactly one tool call; no error-flagged result; no git
   write; no second `cd`; no repository-changing command; nothing written outside `A`. My state check at 02:28:33
   GMT is identical to the one after Phase 3 apart from its time line (21 entries; nothing staged; 7,330 of the
   7,332 baseline hashes; the 6,653 archive files and the author's 1,514 files unchanged).
2. Your second reading: all seven findings on the README are adopted in its THIRD version
   (`IN5/texts/evidence_README.md`; the diff is `IN5/changes_v2_to_v3.txt`; my decisions are
   `IN5/session_decisions_on_second_reading.txt`). On P2-1 I read the verifier's stage lines and the logs myself:
   the sentence now names the generated statement-check files, with the figure from the logs (37 prepared signatures
   in the fixture states that hold the public fixture theorem, 36 in the others), says that my search does not
   cover them, and cites the verifier's own scan (lines 457 to 465 of the placed script). Beyond your findings I
   changed three passages after re-reading the whole text myself (the end of the decisions file lists them: my
   stream reader, my guard sample, two files added to my tree) and re-wrapped two paragraphs. The commit message has
   no third version: `IN5/texts/commit_message.txt` is its second version, byte for byte.
3. Two additions to my own tree since Phase 4, both named in the third README: `process/make_stage_inputs.sh.txt`
   (the script that generated the files of my tree that are made at build time) and `process/readme_names_check.py`
   (my own check of the names in the README). `stage_kie.py` changed accordingly, and it no longer repeats the
   commit message among the earlier versions (its second version is its last).
4. Your map `A/last_map_p4.tsv` and your pending list `A/last_map_pending_p4.txt` are accepted.
5. My failure list is `IN5/my_failures.txt` (items 0 to 14: my LAST list before the commit). Item 14: my count of
   my own commands now searches only the shell code of a command line (`session_commands_check.py` in my tree is
   that form; its output there is from it).

## New paths
- `IN5` = `SP/kie_inputs_phase5` (read-only): this brief; `texts/evidence_README.md` (the THIRD version) and
  `texts/commit_message.txt` (the second version, unchanged); `changes_v2_to_v3.txt`;
  `session_decisions_on_second_reading.txt`; `my_failures.txt`.
- `ST` = `SP/kie_stage_1` (read-only; it exists when you read this): my staging tree. `ST/place/` holds, at
  repository-relative paths, my files of the evidence folder (`README.md`, `orchestrator_checks/`, `process/` with
  `process/briefs/` and `process/session_text_versions/`). `ST/MANIFEST.txt` lists each with sha256, size, path and
  source; its own sha256 is in the message that sent you here. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_kernel_identities_empty_directory_guard_evidence` (fourteen files now).
- `RPT` = `REPO/docs/m2_kernel_identities_empty_directory_guard_report.md` (it does not exist yet).

## Rule changes for Phase 5
- You CREATE files in the repository only as this brief says. Each command that writes into `REPO` is ALONE in its
  command apart from the leading `cd`, is the only tool call of its message, and names every path in absolute form.
  Nothing existing is overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination
  exists, STOP and tell me. You change no other file: the two placed scripts, the fourteen outputs of the run and
  the commission's record stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place once frozen, moved or deleted. No
  polling, no background run.
- After a compaction: log it, re-read the rules, and before you write who observed or decided something, check it
  against your logs.

## Step 0 — preflight
`date -u`; HEAD; branch; the status of rule 4 (expected: the 21 lines of your last state); nothing staged;
`shasum -a 256` of `ST/MANIFEST.txt` (compare it with the value in my message; if it differs, STOP).

## Step 1 — your check of the third README (scratch; BEFORE any placement)
Every changed passage of `IN5/changes_v2_to_v3.txt`, read in the third version against the same sources as before
(for P2-1: the verifier's stage lines and lines 457 to 465, your logs' "Prepared signatures" lines, the statement
files of your isolated copies as they are now). Say for each of P2-1 to P2-7 whether it is answered. By your script
(a new one or the one of pass 2, output kept): every file and folder that the third README names between backticks
is in `ST/MANIFEST.txt`, in your final map of step 4 as planned, among the fourteen files of `EV`, or in the
repository. Confirm that `IN5/texts/commit_message.txt` equals the second version that you read in Phase 4.
Write `A/check_of_session_texts_final.txt` (findings P3-1, ... each MATERIAL or WORDING, with the text, what is wrong
and a proposed replacement; if there is none, the words NO FINDING). ANY finding of either class: STOP here, place
nothing, hand back — I decide before anything of my texts is placed. (A clause that becomes true only by an act of
this phase or by the commit is not a finding if the act is planned in this brief; list such clauses.)

## Step 2 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path begins `docs/m2_kernel_identities_empty_directory_guard_evidence/`; no file ends in `.lean`,
`.olean`, `.ilean` or `.ndjson`; no link; every file has mode 644 and every directory 755; no destination exists in
`REPO` yet; no path of mine equals a path of your tree; the staged `README.md` and `process/commit_message.txt`
equal the two files of `IN5/texts/` byte for byte. If anything fails: STOP.

## Step 3 — placement of my tree (ONE command, alone, full paths written out)
`cp -R -n ST/place/docs/m2_kernel_identities_empty_directory_guard_evidence/. REPO/docs/m2_kernel_identities_empty_directory_guard_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the fourteen outputs of the run
are unchanged; `EV` holds exactly the fourteen and the manifest's files.

## Step 4 — your files, through a staging tree of your own (TWO placement commands)
Build `A/last_stage/place/docs/...` (files copied from `A`, mode 644, directories 755; nothing in `A` changed) with
a manifest `A/last_stage/MANIFEST.txt` (sha256, size, repository-relative path, source) and a NEW final map
`A/last_map_final.tsv` (`<repository-relative path><TAB><source path relative to SP>`; the earlier maps stay as
they are); a file that you generate for the tree is first written to a path in `A` outside the tree, and that path
is its source. The tree holds:
- `docs/m2_kernel_identities_empty_directory_guard_report.md` — `A/main_text_v2.md`, byte for byte;
- under `EV`: everything of your map `A/last_map_p4.tsv`, with what was pending: `process/subagent/clock.txt`,
  `conduct.txt`, `failures.txt`, `steps_log.txt` (snapshots taken when you build the tree; your logs go on
  afterwards, which is expected); `process/failures_and_reruns.txt`, regenerated by your script from those
  snapshots; the state captures of Phases 4 and 5 so far; `process/check_of_session_texts_final.txt` with the script
  and output of its names check; the final map with its check script and output.
  The names that my README gives for your files must be the names in your tree: check them by script against the
  README's text (`regression/...` with its folders and scripts as named, `process/readings_of_session_texts.txt`,
  `process/review_of_session_texts_pass1.txt`, `process/review_of_session_texts_pass2.txt`,
  `process/check_of_session_texts_final.txt`, `process/failures_and_reruns.txt`,
  `process/make_failures_and_reruns.py`, `process/subagent/`, `process/text_versions/`, `verify_parity_output.txt`,
  `verifier_diff.txt`, `kernelaudit_diff.txt`, `after_run_checks.py`, `after_run_checks_output.txt`).
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside the report file and `EV`; no path that my manifest also holds; none
of the fourteen outputs; not `process/inventory.txt`). Then the two commands, each alone:
1. `cp -n A/last_stage/place/docs/m2_kernel_identities_empty_directory_guard_report.md REPO/docs/m2_kernel_identities_empty_directory_guard_report.md`
2. `cp -R -n A/last_stage/place/docs/m2_kernel_identities_empty_directory_guard_evidence/. REPO/docs/m2_kernel_identities_empty_directory_guard_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 5 — LAST: the inventory (one placement command)
Generate `A/inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/process/inventory.txt` (alone), and check it against the files once written. (Its generator
stays in `A`; it is not placed.)

## Step 6 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the two modified tracked files
(`scripts/verify_parity.sh`, `scripts/plateau_terminal_sliding/KernelAudit.lean`) and every untracked file that is
not the author's (the author's are `backups/` and `docs/postrelease_*`), taken from
`git -C ... ls-files --others --exclude-standard` and `git -C ... diff --name-only`. Report its count by top
directory. Do NOT run `git add`.

## Step 7 — state check and hand-back
The status of rule 4; nothing staged; `EV`: number of files, no forbidden suffix, no link, no executable bit.
Hand-back 5 (concise): first line `PHASE 5 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: ...`; then the check of my third README (each of P2-1 to P2-7 answered / not; findings, if any; the
clauses that become true later); the manifest check of my tree; the placements with their clock readings (three
`cp` commands and one `install`); your tree (number of files by folder; manifest sha256); the inventory (lines,
sha256); the path list (count, by top directory); every failure, rerun, breach and harness display with its clock
reading — count your messages with more than one tool call, your commands with a relative repository path and your
commands with a second `cd` before you write "none"; what you did not do. Do NOT run `git add` or `git commit`.
