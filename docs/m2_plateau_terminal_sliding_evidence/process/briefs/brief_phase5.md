# Brief — M2 shifted records and terminal sliding: Phase 5 (third reading; placement from my staging tree; your last files; the inventory; the path list)

Phase 4 is accepted in both its parts. This brief continues the earlier ones: their paths, rules and the commission
stay in force, with the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network
use. Git stays READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE
`git add` of an explicit path list and ONE `git commit`.

## What my review of Phase 4 found
1. My script audits (from copies of your record made at 01:26:10 and 01:31:27 GMT on 2026-11-28): the first part 27
   tool calls (12 Bash, 10 Read, 4 Write, the hand-back), the second part 10 (6 Bash, 1 Read, 2 Write, the
   hand-back); every message with exactly one tool call; no error-flagged result; no Lean run, no network, no git
   write; nothing written outside `A`; no relative repository path. They agree with your hand-backs. My state check
   at 01:32:41 GMT is identical to the one after Phase 2 apart from its time line.
2. The third version of the report is accepted as THE FINAL TEXT: `A/main_text_v3.md`, sha256
   `5af7c9d915384caaabe0299f26d16c17c0ffeda119025aca73e1cae597127765`. Its diff against the second version is exactly
   the three changes F1–F3; my own citation check of it (01:32:51 GMT): 28 tagged quotations, 0 failures; 2,975 words
   by your rule.
3. Your second reading: my decisions are in `IN5/session_decisions_on_pass2.txt`. All four findings are applied in
   the third versions; five further changes of the third versions follow from the placement plan and are listed
   there. One of them corrects a fault of mine: my second version of the README named a folder
   `process/subagent_phase4/`, and your fourth phase left no file for it (my failure 12).
4. My own failures are in `IN5/my_failures.txt` (thirteen items; it replaces the earlier lists).

## New paths
- `IN5` = `SP/pts_inputs_phase5` (read-only): this brief; `session_decisions_on_pass2.txt`; `texts/` — the THIRD
  versions of my three texts; `changes_v2_to_v3.txt` (the diff of the second against the third versions; it also
  shows the re-wrapped lines); `my_failures.txt` (quote it as given); `ev_files_after_phase2.sha256` (my hash list of
  the 39 evidence files present after your second phase).
- `ST` = `SP/pts_stage_1` (read-only): my staging tree. `ST/place/` holds, at repository-relative paths, the files
  that I place through you: the report (your final text, byte for byte) and my files of the evidence folder
  (`README.md`, `orchestrator_checks/`, `nanoda/`, `process/`). `ST/MANIFEST.txt` lists each with sha256, size, path
  and source. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_plateau_terminal_sliding_evidence` as before.

## Rule changes for Phase 5
- You CREATE files in the repository only as this brief says: the report at
  `docs/m2_plateau_terminal_sliding_report.md`, my staged files under `EV`, your last files under `EV`, and the
  inventory. Each command that writes into `REPO` is ALONE in its command apart from the leading `cd`, is the only
  tool call of its message, and names every path in absolute form. Nothing existing is overwritten (`cp -n`;
  `install -m 644` to a path that does not exist); if a destination exists, STOP and tell me.
- You change no other file. The four modules, the three scripts, the verifier and the 39 evidence files of your
  second phase stay as they are.
- ONE tool call per message, in every message. Nothing in `A` is edited in place, moved or deleted.

## Step 0 — preflight, and your third reading (scratch only; BEFORE any placement)
(a) HEAD, branch, `git -C … --no-optional-locks status --porcelain` (expected: the 22 lines of your Phase 4 state),
nothing staged. Clock line.
(b) Third reading, limited to the changes from the second to the third versions: every changed passage of
`IN5/changes_v2_to_v3.txt` whose words changed, read in the third version (`IN5/texts/`) against the sources, as
before; whether `IN5/session_decisions_on_pass2.txt` describes truly what the third versions do; the README's
paragraph "Added by the subagent after that placement" read as a whole against Step 3 of this brief (will each
clause be true once you have done Step 3?); and the commit message's paragraph "Who wrote what" once more as a
whole: is each sentence true of the commit as it will be after this phase? Write
`A/review_of_session_texts_pass3.txt` (findings P3-1, …, each MATERIAL or WORDING, with the counts at the end; if
there is none, say so). If there is a MATERIAL finding: STOP here, place nothing, and hand back. WORDING findings
are recorded and reported to the author; you go on.

## Step 1 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path is `docs/m2_plateau_terminal_sliding_report.md` or begins
`docs/m2_plateau_terminal_sliding_evidence/`; no file ends in `.lean`, `.olean`, `.ilean` or `.ndjson`; no link;
every file has mode 644 and every directory 755; no destination exists in `REPO` yet; the staged report equals
`A/main_text_v3.md` byte for byte; the staged `EV/README.md`, `EV/nanoda/README.md` and
`EV/process/commit_message.txt` equal the three files of `IN5/texts/` byte for byte. If anything fails: STOP.

## Step 2 — placement of my tree (two commands, each alone, full paths written out)
1. `cp -n ST/place/docs/m2_plateau_terminal_sliding_report.md REPO/docs/m2_plateau_terminal_sliding_report.md`
2. `cp -R -n ST/place/docs/m2_plateau_terminal_sliding_evidence/. REPO/docs/m2_plateau_terminal_sliding_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the 39 files of
`IN5/ev_files_after_phase2.sha256` are unchanged; `EV` holds exactly those 39 and the manifest's evidence files.

## Step 3 — your last files, through a staging tree of your own (ONE placement command)
Build `A/last_stage/place/docs/m2_plateau_terminal_sliding_evidence/process/…` (files copied from `A`, mode 644,
directories 755; nothing in `A` changed) with a manifest `A/last_stage/MANIFEST.txt` (sha256, size,
repository-relative path, source) and a map `A/last_map.tsv` with one line per file,
`<repository-relative path><TAB><source path relative to SP>` (for example
`docs/m2_plateau_terminal_sliding_evidence/process/subagent_phase1/conform_ctx_out.txt<TAB>pts/conform_ctx_out.txt`);
a file that you generate for the tree (the addendum, an inert `.txt` copy of a Lean file, a log snapshot) is first
written to a path in `A` outside the tree, and that path is its source. The tree holds, under `process/`:
- `review_of_session_texts_pass1.txt`, `review_of_session_texts_pass2.txt`, `review_of_session_texts_pass3.txt` —
  your three readings, as they stand in `A`.
- `subagent_phase1/` — `conform_ctx.lean.txt` (from `A/conform_ctx.lean`), `conform_ctx_out.txt`,
  `compare_types_out.txt`.
- `subagent_phase2/` — the files that your fourth hand-back names for it (how the three script files were made and
  pre-tested; the dry-run analysis in both versions; `make_verifier_runs.py`; the step-0a record; the step-8 check
  with its output), under the names fixed there.
- `report_versions/` — the three versions of the report with their generators, templates and tag checkers, the
  outputs of these and the lists of changes, under the names fixed in your fourth hand-back and its second part; and
  `report_versions/superseded/` with the files of `A/superseded/` under their names (the superseded runs of the
  draft).
- `subagent_phase3/` — `phase3_state.txt`, `phase3_e3_check.py` with its output, `phase3_corr_probe.py` with its
  output, `phase3_print_lines.py`.
- `failures_and_reruns_addendum.txt` and `make_failures_and_reruns_addendum.py` — generated by the script: what
  `failures_and_reruns.txt` lacks and everything after it, BY PARTY. Yours from your logs: the correction of that
  file's first sentence (generated during step 6 of the second phase, not "up to and including Phase 2"); the
  step-8 disclosure of the second phase; the relative paths of the first two phases (5 of 26; 54 of 78, 32 writing),
  found by the session; the compaction of the third phase and the rule not re-read after it; the eight messages with
  more than one tool call (26 calls), found by the session and not by your third hand-back; the scratch files edited
  in place and the outputs moved in the third phase; the six runs of the draft's generator; the slip in your
  second-reading file; whatever this phase adds; and the counts of your three readings by class. Mine from
  `IN5/my_failures.txt`, quoted as given and marked as stated by the session.
- `subagent_clock.txt`, `subagent_conduct.txt`, `subagent_failures.txt` — snapshots of your three logs, taken when
  you build the tree (your logs go on afterwards; that is expected).
Check the tree by script (every file against its manifest line and its source; modes; no forbidden suffix; no link;
no destination exists in `REPO`; no path outside `EV/process/`). Then ONE command, alone:
`cp -R -n A/last_stage/place/docs/m2_plateau_terminal_sliding_evidence/. REPO/docs/m2_plateau_terminal_sliding_evidence/`
and, read-only, every file of your manifest in place with its sha256, size and mode 644.

## Step 4 — LAST: the inventory (one placement command)
Generate `A/evidence_inventory.txt` by a script: one line per file of `EV` (the inventory itself excepted),
`<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order). Place it by ONE
`install -m 644` as `EV/evidence_inventory.txt` (alone), and check it against the files once written.

## Step 5 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the one modified tracked file
(`scripts/verify_parity.sh`) and every untracked file that is not the author's (the author's are `backups/` and
`docs/postrelease_*`), taken from `git -C … ls-files --others --exclude-standard` and
`git -C … diff --name-only`. Report its count by top directory. Do NOT run `git add`.

## Step 6 — state check and hand-back
`git -C … --no-optional-locks status --porcelain`; nothing staged; `EV`: number of files, no forbidden suffix, no
link, no executable bit.
Hand-back 5 (concise): first line `PHASE 5 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: …`; then the third reading (counts; each finding in one line); the manifest check of my tree; the
placements with their times (three `cp` commands and one `install`); your tree (number of files by folder; manifest
sha256); the inventory (lines, sha256); the path list (count, by top directory); every failure, rerun, breach and
harness display with its clock reading — count your messages with more than one tool call before you write "none";
what you did not do. Do NOT run `git add` or `git commit`.
