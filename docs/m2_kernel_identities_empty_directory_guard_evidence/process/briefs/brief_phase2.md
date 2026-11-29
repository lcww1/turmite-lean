# Brief — M2: kernel identities, empty-directory guard: Phase 2 (second versions; the controls again; placement; THE ONE production run; drafts)

Phase 1 is accepted. This brief continues the first one: its paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY.

## What my review of Phase 1 found
1. My script audits (from a copy of your record made at 23:50:34 GMT on 2026-11-28): 96 tool calls (54 Bash, 19
   Edit, 15 Read, 7 Write, the hand-back); every message with exactly one tool call; one error-flagged result
   (22:50:15, your F-1); no git write; no second `cd`; no Write or Edit outside `A`; nothing created in the
   repository. My state check at 23:51:23 GMT is identical to the one at the launch (HEAD, branch, 18 status
   entries, 7,332 / 6,653 / 1,514 hashes all OK, both scripts unchanged).
2. I read both diffs in full; my own `diff -u` of your two files against the parent reproduces yours line for line
   (verifier 150 added / 50 removed in 6 hunks; inventory script 37 / 6 in 2 hunks); `sh -n` passes; the hashes are
   the ones you gave.
3. My own reader of the stream (written without your code or the verifier's): R-all — N = 112, 112 distinct
   identities, trailer `end 112 238 13561` true, transcript = the texts each + LF, the 96 production records in
   OLD's order, 16 fixture records, 3 display names carried by two identities each; R-prod-stage — N = 96, 96
   distinct, trailer `end 96 232 11663`, transcript byte-identical to OLD's.
4. My own guard sample on my own two images (40 runs: parent and repaired, empty and digit-only `docs/`, five
   destinations, both modes): no mismatch with the commission's table; the parent's false refusal and the repaired
   acceptance on the case-sensitive image are reproduced.
5. Your findings: S-1 adopted (no check inside the traversal; I shall say so to the author as a design decision with
   your three reasons). S-2, S-3, S-8, S-10, S-11 and S-12 go into the report's limits, each named exactly. S-4 to
   S-7 and S-9 and your choices C-1 to C-8 are accepted as implemented. B-1 is noted (your own check caught it).
6. TWO WORDING CHANGES make the second versions (step 1). Nothing else in either file changes.
   (a) Verifier, the comment paragraph that begins `# The same traversal of that audit writes` (v1 lines 112-117):
       its last sentence becomes — "The stage's audit checks take every name from these identities, never from
       display text: the stream complete and well framed, the declarations distinct, every dependency one of
       propext, Classical.choice and Quot.sound, the 28 required targets present, the transcript byte for byte the
       records' texts, and each text's status the one that its dependency identities determine." (v1 said "read
       identities, never display text", but V5 and V6 do read the texts; and V6 was missing from the list.) Wrap it
       like the neighbouring comment lines; no new line longer than 120 characters.
   (b) Inventory script, the comment before `run_cmd`: the parenthesis "(the declaration, its d dependencies in the
       order Name.lt as collectAxioms found them, and the hexadecimal of the record's text)" becomes "(the
       declaration, the d dependencies that collectAxioms returned, sorted by Name.lt, and the lower-case
       hexadecimal of the UTF-8 bytes of the record's text)". Wrap as the neighbouring lines.
7. ONE TIGHTENING of the controls (my brief's looseness, item 2 of `IN2/my_failures.txt`): the commission says
   "reproduce each rejection at 06fc1f00". Add three FULL runs of the PARENT entry point (the parent verifier and
   the parent inventory script in the isolated copy), one per state P-lf, P-ls, P-gen: each must end without
   `verify_parity: PASS`, with the parent's reason and a non-zero exit status. Keep the stage-level form as well.
8. My own failures so far are in `IN2/my_failures.txt`.

## New paths
- `IN2` = `SP/kie_inputs_phase2` (read-only): this brief; `my_failures.txt`.
- `EV` = `REPO/docs/m2_kernel_identities_empty_directory_guard_evidence` — it does NOT exist and you do not create
  it: the verifier creates it in its one run (step 4).
- `KA` = `REPO/scripts/plateau_terminal_sliding/KernelAudit.lean`; `VER` = `REPO/scripts/verify_parity.sh`.

## Rule changes for Phase 2
- Rule 11 becomes: the repository is changed in this phase by exactly THREE commands of yours, each the only tool
  call of its message, every path absolute: the placement of the verifier and the placement of the inventory script
  (step 3; each ALONE in its command apart from the leading `cd`), and the production run (step 4). What the run
  itself writes is the verifier's doing. Nothing else: nothing staged, nothing placed in `EV` by you (the other
  evidence files are placed in a later phase, through staging trees).
- Rule 9, replaced for every run that takes longer than about two minutes (the full runs of step 2 and the
  production run): start it with the Bash tool's background option, its output redirected by the command itself
  into a file under `A`, and a line with the exit status and `date -u` written by the same command line when it
  ends. Between the launch and the harness's completion notice: NO Bash command at all (so: no look at the output
  file, at `EV`, at the harness's `tasks/` folder; no `sleep`; no second process). Text work with Write, Edit and
  Read on your own scratch files is allowed meanwhile. After the notice, read YOUR output file. One such run at a
  time. The harness's moving of foreground commands (your H-2 to H-5) was my brief's fault, not yours.
- Rule 9 for step 4 only: the verifier runs with `REPO` as the project, ONCE, `nice -n 19`, nothing else compiling.
- In `A`: results of Phase 1 stay as they are; this phase's runs write into new folders (suffix `_r2` or a new time
  stamp); no file of Phase 1 is overwritten.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the same 18 lines); nothing staged;
   `shasum -a 256` of `VER` (`0a28529b…55f9`) and of `KA` (`14cc59b5…115b`); `test ! -e` on `EV`.
1. THE SECOND VERSIONS, by a script (`A/make_repaired_v2.py`; each replacement exact and occurring once):
   `A/verify_parity_repaired_v2.sh` and `A/KernelAudit_repaired_v2.lean` = your v1 files with the two wording changes
   of point 6. Diffs v1 → v2 and parent → v2 (`A/verifier_diff_v2.txt`, `A/kernelaudit_diff_v2.txt`); a check that
   the v1 → v2 diffs touch comment lines only; `sh -n`; both Python here-documents of the verifier compile and hold
   no byte outside ASCII; lines, bytes, sha256. THESE are the final files.
2. ALL CONTROLS AGAIN ON v2, logs of record in new folders; one process at a time; if any expectation is not met:
   STOP and hand back, nothing is placed.
   - K: the stage-level controls (R-prod-stage with the byte comparison against OLD and the by-hand run without
     the variable; P-lf, P-ls, P-gen as before), the FULL runs R-all, X-forbidden, X-axiom, X-missing on the
     repaired v2 pair, the three NEW full parent runs of point 7, X-evidence on labelled copies of the new R-all
     output, and the codec check. Seven full runs, each as the new rule 9 says.
   - Guard: both images again (created, attached and detached by your script, 64 MB each, under new folders):
     E-empty, E-digit, the lifecycles, the preserved handling, E-populated (258 cases, parent and v2) and
     E-fallback (SIMULATED), with the independent mode check and the `docs/` listing before every run, and the
     summary (`A/guard_summary_r2.txt`). Say what differs from the Phase 1 results, if anything.
3. PLACEMENT — two commands, each alone, each in its own message, `<A>` written out in full:
   `cp <A>/verify_parity_repaired_v2.sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh`
   `cp <A>/KernelAudit_repaired_v2.lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_terminal_sliding/KernelAudit.lean`
   Then, read-only (a separate command): both sha256 equal the v2 files'; both modes 644;
   `git -C … diff --numstat` for the two paths; the status of rule 4 shows exactly two more lines (` M` for each);
   `test ! -e` on `EV`.
4. THE ONE PRODUCTION RUN (the commission: "Run the repaired production verifier once into a genuinely fresh
   milestone evidence directory on the existing research sources."). One command line, in the background, the only
   tool call of its message:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > <A>/production_run_start.txt; EVIDENCE=/Users/liamwelsh/Claude/turmite-lean/docs/m2_kernel_identities_empty_directory_guard_evidence nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh > <A>/production_run_output.txt 2>&1; echo "exit status $? | ended $(date -u)" > <A>/production_run_exit.txt`
   No Bash command until the completion notice. IF IT DOES NOT END WITH `verify_parity: PASS`: do NOT run it again,
   do not touch `EV`; record the exit status and the last 40 lines and STOP.
5. AFTER-RUN CHECKS, read-only, by a script whose output you keep (`A/after_run_checks.py`, output
   `A/after_run_checks_output.txt`):
   - exit status and last line; the number of `Compiled …` lines and of lines containing `warning` or `error`; the
     run's output against `OLD/verify_parity_output.txt` (byte-identical or every differing line);
   - `EV` holds exactly FOURTEEN files: the thirteen historical outputs and
     `plateau_terminal_sliding_kernel_identities.txt`;
   - the commission: "Compare the toolchain record and all six signature/audit pairs byte for byte with
     docs/m2_audit_names_guard_identity_anchor_e_evidence/ at 06fc1f00": EACH of the thirteen compared (`cmp`, both
     sha256) with its namesake as COMMITTED at `06fc1f00` (the blob's bytes through
     `git -C /Users/liamwelsh/Claude/turmite-lean show 06fc1f001bd232dd2ffccab1822e9a680baa9cd0:<path>`, read-only)
     and with the working-tree file in `OLD`;
   - the commission: "Confirm 36 terminal-sliding signature blocks and 96 distinct audited kernel declarations. Count
     identities from the authoritative inventory.": the signature blocks counted from the statements file; the
     identities counted from the STREAM by a decoder of your own in this script (not the verifier's lines): N, the
     number of distinct identities, the 28 targets as four-component identities, every dependency identity with its
     count, the trailer, the transcript against the records' texts; and the stream compared byte for byte with the
     R-prod-stage stream of step 2 (the same sources: say whether they are identical);
   - the status; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` (expected: every line OK but the two
     placed files); which tracked files the run REWROTE, by modification time against
     `A/production_run_start.txt` (state what you see; do not describe what the run "writes" from memory).
6. Drafts in scratch (nothing placed):
   - `A/main_text_v1.md` — this milestone's report (it will be
     `docs/m2_kernel_identities_empty_directory_guard_report.md`; no name in `A` contains the letters `report`), at
     most 1,900 words by a counting script. Summary (at most 140 words); 1 Kernel identities: the reviewed defect
     reproduced at `06fc1f00` (the three genuine declarations with their exact components, and the parent's reason
     and exit status for each, at stage level and at the entry point); the repair (the stream, its encoding in two
     sentences, V1 to V6 in one line each, why no check inside the traversal); the controls, one line each with the
     result (each declaration once; the same-display pairs; numeric against string; the reused controls; the
     forbidden dependency, the axiom, the missing target; duplicate and damaged evidence with the check that fired);
     2 The destination guard: the defect reproduced on a case-sensitive volume with an empty and a digit-only
     `docs/`; the rule (E1 to E3); ONE table of the commission's rows with parent → repaired outcome PER FILE-SYSTEM
     MODE, the file systems as recorded and how each mode was established independently; totals per mode;
     the retained protections; the fallback and the unknown mode, marked SIMULATED; 3 The production run: the
     thirteen comparisons, the 36 and the 96 (and where the 96 was counted); 4 Preservation (what was compared with
     what; left for the orchestrator's figures where they are mine — say so); 5 Limits and unverified claims
     (S-2, S-3, S-8, S-10, S-11, S-12 named exactly; what was only simulated; what was not run); 6 Provenance: who
     decided and wrote what (the specifications K and E are the session's; the lines of both files, the control
     scripts and every run are yours; the session's own guard sample and stream reader are the session's), failures
     BY PARTY (yours from your logs, with times; mine quoted from `IN2/my_failures.txt`), and what is not claimed.
     Every number from an output you name; evidence cited by the path it WILL have under `EV` (see the plan). No
     commit hash of this milestone. Frozen when you hand back.
   - `A/regression/README_regression.md` — the "short reproduction note" the commission asks for: what each script
     runs, what it needs (the pinned toolchain; `hdiutil`; a current `.lake/build`), how long it takes, how to rerun
     it, and what it leaves behind; written for the EVIDENCE layout below, not for your scratch layout, and naming
     every file as it will be PLACED.
   - `A/last_map_draft.tsv` (`<repository-relative destination><TAB><source path relative to SP>`) for every file
     YOU will place, and `A/last_map_pending.txt` for those that exist only later; checked by a script (sources
     exist, no destination twice, no forbidden suffix `.lean` `.olean` `.ilean` `.ndjson`, nothing outside `EV` and
     the report file, sizes).
   THE PLAN for `EV` (placed in a later phase): from YOUR tree — the report file (your final text);
   `EV/verify_parity_output.txt`; `EV/verifier_diff.txt` and `EV/kernelaudit_diff.txt` (parent → final);
   `EV/after_run_checks.py` and its output; `EV/regression/` (the control scripts in their final form, the
   reproduction note, the logs of record of the v2 runs — K: logs, results, the decoded records concerned, the
   fixture states as diffs, and the R-all stream and transcript of the fixture run as labelled `.txt` files; guard:
   per mode, with the `hdiutil` log and the file-system record, and the summary); `EV/regression/first_version/` (the
   logs of the Phase 1 runs on v1); `EV/process/subagent/` (your logs as snapshots, both `spec_check` files,
   `departures.txt`, the scripts that made v1 and v2, the four versions as inert `.sh.txt` and `.lean.txt`, their
   diffs, your state captures); `EV/process/text_versions/` (the versions of the report with hashes, word counts,
   checks); `EV/process/` itself: your readings of my texts and `failures_and_reruns.txt` with its generator; LAST
   the inventory. From MY tree: `EV/README.md`, `EV/orchestrator_checks/`, my files of `EV/process/` (briefs, my
   failure lists, the commit message, my clock, my audits). NOT placed: replicas, isolated copies, the disk images,
   shims, derived working folders, the labelled damaged copies (the commission: "Keep fixture declarations and
   failing evidence out of production proof sources and historical archives").
7. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged; no process of yours left
   running; both images detached.

## Hand-back 2 (concise; I re-check everything myself)
First line `PHASE 2 COMPLETE: both files placed; one production run, PASS; thirteen outputs identical` or
`STOPPED: …`. Then: the v2 files (sha256, lines, diff counts against v1 and against the parent; the comment-only and
ASCII checks); the controls on v2 (K: each control with exit status and reason, the three full parent runs; guard:
runs and expectations met / not met per mode, the table; anything that differs from Phase 1); the three repository
writes with their clock readings; the production run (start, end, exit status, last line, counts); the thirteen
comparisons (against the commit and against the working tree); the 36 and the 96 and where each was counted; the
stream against the stage-level stream; which tracked files the run rewrote; the drafts (paths, sha256, words; the
map: files, bytes, by folder; what is pending; anything of the plan that cannot be done); every failure, rerun,
breach and harness display with its clock reading — count your messages with more than one tool call, your commands
with a relative repository path, your commands with a second `cd` and your Bash commands between each background
launch and its notice before you write "none"; what you did not do.
