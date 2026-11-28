# Brief — M2: audit names, guard identity, anchor E: Phase 5 (check of my third versions; PLACEMENT; inventory; path list)

Phase 4 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force,
with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE `git add` of an
explicit path list and ONE `git commit`. No Lean, Lake or verifier run.

## What my review of Phase 4 found
1. My script audits (from a copy of your record made at 19:58:01 GMT on 2026-11-28): 42 tool calls in the whole
   phase (19 Bash, 13 Read, 6 Write, 3 Edit, the hand-back); every message with exactly one tool call — this
   covers the messages before your second compaction, which you could not recount; no error-flagged result; no git
   write; no second `cd`; no command that writes into the repository; nothing written outside `A`. State check
   identical to the one after Phase 3 (21 entries, nothing staged, 7,112 of 7,114 baseline hashes, the 6,437 archive
   files and the author's 1,514 files unchanged).
   A correction of my own figure: for Phase 3 the Phase 4 brief said 33 tool calls with 4 Reads; the audit of
   record counts 34 with 5 Reads (your Read of the brief at 18:59:17 GMT lay before the start time I had given my
   script): my failure 11.
2. The third version of your report (sha256 `769c0421…3a06`): I read its complete diff against the second. S2-1 to
   S2-3 are applied. Accepted: it is the report's final text.
3. Your second reading: all eight findings are adopted in the THIRD versions of my two texts (`IN5/texts/`; the diff
   is `IN5/changes_v2_to_v3.txt`; my decisions are `IN5/session_decisions_on_readings.txt`). On P2-2 I looked myself
   (19:59 GMT; the output is in my staging tree as `orchestrator_checks/production_run_writes_check_output.txt`):
   the run created the evidence folder with the thirteen outputs and rewrote the six tracked statement files with
   unchanged content, as you found; but NO file under `.lake/` has a modification time inside the run's window or
   since the commission (the newest is of 2026-11-27 23:37:42 GMT). My Phase 2 brief's "Lake's build products" was
   my own unchecked sentence (my failure 9); the README now says what I saw.
4. Beyond your reading I brought the README's description of MY OWN files up to date (my two readings of your
   report; my decisions file; the scripts that built the later versions of my texts; some copied scripts still carry
   the previous milestone's name; the messages "up to Phase 4"; the briefs "of Phases 1 to 5"; the production-run
   check) and named your files of `process/` (your two readings and `check_of_session_texts_v3.txt`, step 1).
5. The second version of your generator: accepted.

## New paths
- `IN5` = `SP/nfa_inputs_phase5` (read-only): this brief; `texts/evidence_README.md` and `texts/commit_message.txt`
  (the THIRD versions of my two texts); `changes_v2_to_v3.txt`; `session_decisions_on_readings.txt`;
  `my_failures.txt` (items 0 to 11: my LAST list before the commit; it is the generator's input; use it as given).
- `ST` = `SP/nfa_stage_1` (read-only; it exists when you read this): my staging tree. `ST/place/` holds, at
  repository-relative paths, my files of the evidence folder (`README.md`, `orchestrator_checks/`, `process/` with
  `process/briefs/` and `process/session_text_versions/`). `ST/MANIFEST.txt` lists each with sha256, size, path and
  source. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence` (thirteen files now).
- `RPT` = `REPO/docs/m2_audit_names_guard_identity_anchor_e_report.md` (it does not exist yet).

## Rule changes for Phase 5
- You CREATE files in the repository only as this brief says. Each command that writes into `REPO` is ALONE in its
  command apart from the leading `cd`, is the only tool call of its message, and names every path in absolute form.
  Nothing existing is overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination
  exists, STOP and tell me. You change no other file: the verifier, the previous report, the thirteen outputs and
  the commission's record stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place once frozen, moved or deleted. No
  polling.
- After a compaction: log it, re-read the rules, and before you write who observed or decided something, check it
  against your logs.

## Step 0 — preflight
`date -u`; HEAD; branch; the status of rule 4 (expected: the 21 lines of your last state); nothing staged.

## Step 1 — your check of the third versions (scratch; BEFORE any placement)
Every changed passage of `IN5/changes_v2_to_v3.txt`, read in the third versions (`IN5/texts/`) against the same
sources as before, and against `ST/MANIFEST.txt` and your own plan for the names of files and folders (does every
file or folder that the README names exist in my manifest or will it exist from your tree?). Say for each of P2-1
to P2-8 whether it is answered. Write `A/check_of_session_texts_v3.txt` (findings P3-1, … each MATERIAL or WORDING,
with the text, what is wrong and a proposed replacement; if there is none, say so). ANY finding of either class:
STOP here, place nothing, hand back — I decide before anything of my texts is placed. (A clause that becomes true
only by an act of this phase or by the commit is not a finding if the act is planned in this brief; list such
clauses.)

## Step 2 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path begins `docs/m2_audit_names_guard_identity_anchor_e_evidence/`; no file ends in `.lean`, `.olean`,
`.ilean` or `.ndjson`; no link; every file has mode 644 and every directory 755; no destination exists in `REPO`
yet; the staged `README.md` and `process/commit_message.txt` equal the two files of `IN5/texts/` byte for byte. If
anything fails: STOP.

## Step 3 — placement of my tree (ONE command, alone, full paths written out)
`cp -R -n ST/place/docs/m2_audit_names_guard_identity_anchor_e_evidence/. REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the thirteen outputs are
unchanged; `EV` holds exactly the thirteen and the manifest's files.

## Step 4 — your files, through a staging tree of your own (TWO placement commands)
Build `A/last_stage/place/docs/…` (files copied from `A`, mode 644, directories 755; nothing in `A` changed) with a
manifest `A/last_stage/MANIFEST.txt` (sha256, size, repository-relative path, source) and a NEW final map
`A/last_map_final.tsv` (`<repository-relative path><TAB><source path relative to SP>`; the map of Phase 3 stays as
it is); a file that you generate for the tree is first written to a path in `A` outside the tree, and that path is
its source. The tree holds:
- `docs/m2_audit_names_guard_identity_anchor_e_report.md` — `A/main_text_v3.md`, byte for byte;
- under `EV`: everything of your Phase 3 map, with what is new or was pending: the third version of the report and
  its records in `process/text_versions/`; `process/review_of_session_texts_pass2.txt`;
  `process/check_of_session_texts_v3.txt`; both versions of the generator in `process/` (with the diff and the
  test's check where you see fit, e.g. in `process/subagent/`); the later state captures;
  `process/failures_and_reruns.txt` — generated by the SECOND version of the generator from your final log
  snapshots and from `IN5/my_failures.txt`, checked as in Phase 4 (my part byte for byte);
  `process/subagent/clock.txt`, `conduct.txt`, `failures.txt`, `steps_log.txt` — snapshots taken when you build the
  tree (your logs go on afterwards; that is expected); the final map with its check script and output.
  The names that my README gives for your files must be the names in your tree (`regression/…`, `report_edit/…`,
  `process/review_of_session_texts_pass1.txt`, `process/review_of_session_texts_pass2.txt`,
  `process/check_of_session_texts_v3.txt`, `process/failures_and_reruns.txt`, `process/subagent/`,
  `process/text_versions/`, `verify_parity_output.txt`, `verifier_diff.txt`, `after_run_checks.py`,
  `after_run_checks_output.txt`): check them by script against the README's text.
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside the report file and `EV`; no path that my manifest also holds; none
of the thirteen outputs). Then the two commands, each alone:
1. `cp -n A/last_stage/place/docs/m2_audit_names_guard_identity_anchor_e_report.md REPO/docs/m2_audit_names_guard_identity_anchor_e_report.md`
2. `cp -R -n A/last_stage/place/docs/m2_audit_names_guard_identity_anchor_e_evidence/. REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 5 — LAST: the inventory (one placement command)
Generate `A/evidence_inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/evidence_inventory.txt` (alone), and check it against the files once written. (Its
generator stays in `A`; it is not placed.)

## Step 6 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the two modified tracked files
(`scripts/verify_parity.sh`, `docs/m2_verifier_repair_terminal_contact_report.md`) and every untracked file that is
not the author's (the author's are `backups/` and `docs/postrelease_*`), taken from
`git -C … ls-files --others --exclude-standard` and `git -C … diff --name-only`. Report its count by top directory.
Do NOT run `git add`.

## Step 7 — state check and hand-back
The status of rule 4; nothing staged; `EV`: number of files, no forbidden suffix, no link, no executable bit.
Hand-back 5 (concise): first line `PHASE 5 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: …`; then the check of my third versions (each of P2-1 to P2-8 answered / not; findings, if any; the
clauses that become true later); the manifest check of my tree; the placements with their clock readings (three
`cp` commands and one `install`); your tree (number of files by folder; manifest sha256); the inventory (lines,
sha256); the path list (count, by top directory); every failure, rerun, breach and harness display with its clock
reading — count your messages with more than one tool call, your commands with a relative repository path and your
commands with a second `cd` before you write "none"; what you did not do. Do NOT run `git add` or `git commit`.
