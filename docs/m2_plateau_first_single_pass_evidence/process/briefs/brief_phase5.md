# Brief — M2 plateau first single pass: Phase 5 (third reading; placement from my staging tree; your last files; the inventory; the path list)

Phase 4 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY in this phase. The commit is a later, separate go-ahead; it will be yours to make, by ONE `git add` of an
explicit path list and ONE `git commit`.

## What my review of Phase 4 found
1. My script audit of your Phase 4 (from a copy of your record made at 17:24:07 GMT): 23 tool calls (8 Bash, 10
   Read, 4 Write, the hand-back); no message with more than one tool call; no error-flagged result; every Bash
   command with the leading `cd` and no other; no Lean or Lake run, no network, no git write; nothing written
   outside `A`; no read of a closed module. It agrees with your hand-back.
2. The second version of the report is accepted as THE FINAL TEXT: `A/main_text_v2.md`, sha256
   `f9b0e62029959aeb37d889a13c02f5cb8592a73d0dd44fe52afa55758d91551d`. I read your list of changes and the three long
   changed passages in full; my own citation check gives 36 tagged quotations and no failure. Your departures from my
   proposals (R1: "not rerun, except that this run of record reproduced byte for byte the nine outputs"; R5: 15:39:51,
   since no file you may read gives 15:39:52) are right and stand.
3. Your second reading: my decisions are in `IN5/session_decisions_on_pass2.txt`. P2-8 is applied (the paragraph "Who
   wrote what" is replaced, on the lines of your proposal). P2-1, P2-2, P2-3 and P2-6 are applied; P2-4 and P2-7 are
   rewrapped by a script that checks that no word changes. P2-5 needs no change of a text: my staging script takes
   `nanoda/README.md` from the reviewed text, never from the scratch folder `SP/fsp_orch_evidence/nanoda`; my Phase 3
   brief told you that the two were the same text, which stopped being true when I revised the text — my fault, and
   in my list. Step 1 below makes you compare the staged README with the third version.

## New paths
- `IN5` = `SP/fsp_inputs_phase5` (read-only): this brief; `session_decisions_on_pass2.txt`; `texts/` — the THIRD
  versions of my three texts; `changes_v2_to_v3.txt` (the diff of the second against the third versions; it also
  shows the rewrapped lines); `edits_v2_to_v3/` — the three edit files that hold the changes of substance, each as
  old text and new text; `my_failures.txt` (my list as it now stands; quote it as given);
  `ev_files_after_phase2.sha256` (my hash list of the 52 evidence files present after your second phase).
- `ST` = `SP/fsp_stage_1` (read-only): my staging tree. `ST/place/` holds, at repository-relative paths, the files
  that I place through you: the report (your final text, byte for byte) and my files of the evidence folder
  (`README.md`, `orchestrator_checks/`, `nanoda/`, `process/`). `ST/MANIFEST.txt` lists each with sha256, size, path
  and source. Change nothing under `ST`, not a mode either.
- `EV` = `REPO/docs/m2_plateau_first_single_pass_evidence` as before.

## Rule changes for Phase 5
- You CREATE files in the repository only as this brief says: the report at
  `docs/m2_plateau_first_single_pass_report.md`, my staged files under `EV`, and your last files under `EV`. Each
  command that writes into `REPO` is ALONE in its command apart from the leading `cd`. Nothing existing is
  overwritten (`cp -n`; `install -m 644` to a path that does not exist); if a destination exists, STOP and tell me.
- You change no other file. The four modules, the three scripts, the verifier and the 52 evidence files of your
  second phase stay as they are.
- One tool call per message.

## Step 0 — preflight, and your third reading (scratch only; BEFORE any placement)
(a) HEAD, branch, `git -C … --no-optional-locks status --porcelain` (expected: the 22 lines of your Phase 4 state),
nothing staged. Clock line.
(b) Third reading, limited to the changes of substance from the second to the third versions: each new text of the
three edit files in `IN5/edits_v2_to_v3/`, read in the third version (`IN5/texts/`) against the sources, as before;
and whether `IN5/session_decisions_on_pass2.txt` describes truly what the third versions do. The paragraph "Who wrote
what" is read once more as a whole: is each sentence true of the commit as it will be after this phase? Write
`A/review_of_session_texts_pass3.txt` (findings P3-1, …, each MATERIAL or WORDING, with the counts at the end; if
there is none, say so). If there is a MATERIAL finding: STOP here, place nothing, and hand back. WORDING findings
are recorded and reported to the author; you go on.

## Step 1 — check my staging tree against its manifest (a script of yours, read-only)
Every file under `ST/place` has the sha256 and the size of its manifest line; the manifest lists exactly those
files; every path is `docs/m2_plateau_first_single_pass_report.md` or begins
`docs/m2_plateau_first_single_pass_evidence/`; no file ends in `.lean`, `.olean`, `.ilean` or `.ndjson`; no link;
every file has mode 644 and every directory 755; no destination exists in `REPO` yet; the staged report equals
`A/main_text_v2.md` byte for byte; the staged `EV/README.md`, `EV/nanoda/README.md` and
`EV/process/commit_message.txt` equal the three files of `IN5/texts/` byte for byte. If anything fails: STOP.

## Step 2 — placement (two commands, each alone, full paths written out)
1. `cp -n ST/place/docs/m2_plateau_first_single_pass_report.md REPO/docs/m2_plateau_first_single_pass_report.md`
2. `cp -R -n ST/place/docs/m2_plateau_first_single_pass_evidence/. REPO/docs/m2_plateau_first_single_pass_evidence/`
Then, read-only: every manifest file is in place with its sha256, size and mode 644; the 52 files of
`IN5/ev_files_after_phase2.sha256` are unchanged; `EV` holds exactly those 52 and the manifest's evidence files.

## Step 3 — your last files (each placed once, alone, as a new file, mode 644; then verified by hash)
- `EV/process/review_of_session_texts_pass1.txt`, `EV/process/review_of_session_texts_pass2.txt` and
  `EV/process/review_of_session_texts_pass3.txt` — your three readings, as they stand in `A`.
- `EV/process/subagent_baseline_check_out.txt` and `EV/process/subagent_baseline_check.py` — the check of 16:10:40
  GMT that the report cites, as they stand in `A` (no rerun).
- `EV/process/failures_and_reruns_addendum.txt` and `EV/process/make_failures_and_reruns_addendum.py` — generated by
  the script: the third, fourth and fifth phases BY PARTY, continuing `failures_and_reruns.txt`. Yours from your
  logs (the compaction of 16:28:31 GMT; the late logging of the reruns in the third phase; whatever this phase
  adds), with the counts of your three readings by class; mine from `IN5/my_failures.txt`, quoted as given and marked
  as stated by the session. It also carries the correction of the one cell of `theorem_correspondence.md` (the
  `SinglePass` row: only `first_single_pass_shadow` is stated in unfolded form), saying that the placed table is not
  replaced and that the fault originates in my first brief's note (a).
- `EV/process/subagent_clock.txt`, `EV/process/subagent_conduct.txt`, `EV/process/subagent_failures.txt` —
  snapshots of your three logs, taken when you place them (your logs go on afterwards; that is expected).
- LAST: `EV/evidence_inventory.txt` — one line per file of `EV` other than the inventory itself:
  `<sha256>  <size in bytes>  <path relative to EV>`, sorted by path (plain byte order), generated by a script after
  every other placement; check it against the files once written.

## Step 4 — the path list (scratch only)
`A/paths_to_stage.txt`: the paths that the commit will hold, one per line, sorted: the one modified tracked file
(`scripts/verify_parity.sh`) and every untracked file that is not the author's (the author's are `backups/` and
`docs/postrelease_*`), taken from `git -C … ls-files --others --exclude-standard` and
`git -C … diff --name-only`. Report its count by top directory. Do NOT run `git add`.

## Step 5 — state check and hand-back
`git -C … --no-optional-locks status --porcelain`; nothing staged; `EV`: number of files, no forbidden suffix, no
link, no executable bit.
Hand-back 5 (concise): first line `PHASE 5 COMPLETE: files placed; inventory written; nothing staged` or
`STOPPED: …`; then the third reading (counts; each finding in one line); the manifest check; the two placements with
their times; your last files (path, bytes, sha256); the inventory (lines, sha256); the path list (count, by top
directory); every failure, rerun, breach and harness display with its clock reading; what you did not do. Do NOT run
`git add` or `git commit`.
