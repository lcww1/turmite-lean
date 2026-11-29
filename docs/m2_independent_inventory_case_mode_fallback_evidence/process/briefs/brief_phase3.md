# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 3 (placement of the two final files; THE ONE production run; after-run checks; reproduction note; map draft)

Phase 2 is accepted. This brief continues the earlier ones: their paths, rules and the commission stay in force, with
the changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays
READ-ONLY.

## What my review of Phase 2 found
1. My script audits (from a copy of your record made at 17:54:11 GMT on 2026-11-29; `IN3/session_checks/audits_P2.txt`,
   `timeline_P2.txt`): 118 tool calls (38 Bash, 45 Edit, 28 Read, 6 Write, the hand-back); every message with
   exactly one tool call; no error-flagged result; no git write; no second `cd`; no repository path in relative
   form; no Write or Edit outside `A`; four background launches (17:07:46, 17:08:22, 17:11:57, 17:41:14 by the
   record's stamps) and no Bash command of yours between any of them and its notice. My state check at 17:54:31 GMT
   is identical to the one at the launch apart from its time line (`check_pre_after_P2.txt`).
2. The second versions. My own `diff -u`: v1 to v2, the verifier 4 hunks (29 lines added, 21 removed), the driver 2
   hunks (4 added, 1 removed); parent to v2 byte-identical to your `A/verifier_diff_v2.txt` (6 hunks, 77 added, 38
   removed); lines 374-615 of v2 and 335-576 of the parent have the same sha256; `sh -n` passes; the driver holds no
   byte outside ASCII and none of the scan's words. I read both v1-to-v2 diffs in full: they are G1, G2, V1, D1 and
   D2 and nothing else. THE SECOND VERSIONS ARE THE FINAL FILES.
3. Your G-2: your reading of the commission's sentence is mine, and the option is NOT taken (where the LOOKUP reason
   is given it is true, and the mode has not been asked there). It goes into the report's limits, with the two
   combinations that no control covers (your section 6).
4. My own fault sample on v2, with the class for a failed lookup and with N6 and N7 (88 runs, both of my images,
   ended 17:55:27 GMT): no mismatch with my derivation; the refusal texts are the ones you quote
   (`my_fault_spot_output_v2_CS.txt`, `..._CI.txt`).
5. My own reader and my own extraction of the parent's final block on the rerun's copies (M1 to M7, the two faulty
   producers' pairs): each as labelled; the parent's block accepts every production-environment copy (exit 0);
   producer b's pair is the M1 copy byte for byte (`my_mutants_check_output_v2.txt`).
6. My failure list is `IN3/my_failures.txt` (its items are those of Phase 2; no new one since).

## New paths
- `IN3` = `SP/iif_inputs_phase3` (read-only): this brief; `my_failures.txt`; `session_checks/` (my outputs named above
  and the scripts that made them, for your information: do not run them).
- `EV` = `REPO/docs/m2_independent_inventory_case_mode_fallback_evidence` — it does NOT exist and you do not create
  it: the verifier creates it in its one run (step 2).
- `VER` = `REPO/scripts/verify_parity.sh` (tracked; it is replaced by your second version);
  `KR` = `REPO/scripts/plateau_terminal_sliding/KernelReference.lean` (it does not exist yet; your second version of
  the driver becomes it); `KA` = `REPO/scripts/plateau_terminal_sliding/KernelAudit.lean` (NOT changed in this
  milestone).
- THE FINAL FILES are your second versions, as frozen in Phase 2: `A/verify_parity_repaired_v2.sh` (sha256
  `7fcce75fa452b27ca40a75256920201281fd8f68442de3727b5f91418fc5b876`) and `A/KernelReference_v2.lean` (sha256 `afeaa8f7084206b13f3f58f010df6e6f2ec2f9dda3e6ee875f96d55157dc6e8b`).

## Rule changes for Phase 3
- Rule 11 becomes: the repository is changed in this phase by exactly THREE commands of yours, each the only tool
  call of its message, every path absolute: the placement of the verifier and the placement of the driver (step 1;
  each ALONE in its command apart from the leading `cd`), and the production run (step 2). What the run itself
  writes is the verifier's doing. Nothing else: nothing staged, nothing placed in `EV` by you (the other evidence
  files are placed in a later phase, through staging trees).
- Rule 9 for step 2: the verifier runs with `REPO` as the project, ONCE, `nice -n 19`, nothing else compiling, in the
  BACKGROUND with its output redirected by the command itself; between the launch and the harness's completion
  notice NO Bash command at all (no look at the output file, at `EV`, at the harness's `tasks/` folder; no `sleep`;
  no second process). Text work with Write, Edit and Read on your own scratch files is allowed meanwhile.
- ONE tool call per message, in every message. Your frozen files of Phases 1 and 2 stay as they are.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the same 18 lines); nothing staged;
   `shasum -a 256` of `VER` (`11a31169…658c`), of `KA` (`01647aad…e5a7`) and of the two final files (the values
   above); `test ! -e` on `KR` and on `EV`; no `lean` or `lake` process running.
1. PLACEMENT — two commands, each alone, each in its own message, `<A>` written out in full:
   `cp <A>/verify_parity_repaired_v2.sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh`
   `cp -n <A>/KernelReference_v2.lean /Users/liamwelsh/Claude/turmite-lean/scripts/plateau_terminal_sliding/KernelReference.lean`
   Then, read-only (a separate command): both sha256 equal the final files'; both modes 644; `KA` unchanged
   (sha256); `git -C … diff --numstat` for `scripts/verify_parity.sh`; the status of rule 4 shows exactly two more
   lines (` M scripts/verify_parity.sh` and `?? scripts/plateau_terminal_sliding/KernelReference.lean`);
   `test ! -e` on `EV`.
2. THE ONE PRODUCTION RUN (the commission: "Run the repaired verifier once on the final production sources into a
   genuinely fresh milestone evidence directory."). One command line, in the background, the only tool call of its
   message:
   `cd /Users/liamwelsh/Claude/turmite-lean && date -u > <A>/production_run_start.txt; EVIDENCE=/Users/liamwelsh/Claude/turmite-lean/docs/m2_independent_inventory_case_mode_fallback_evidence nice -n 19 sh /Users/liamwelsh/Claude/turmite-lean/scripts/verify_parity.sh > <A>/production_run_output.txt 2>&1; echo "exit status $? | ended $(date -u)" > <A>/production_run_exit.txt`
   No Bash command until the completion notice. IF IT DOES NOT END WITH `verify_parity: PASS`: do NOT run it again,
   do not touch `EV`; record the exit status and the last 40 lines and STOP.
3. AFTER-RUN CHECKS, read-only, by a script whose output you keep (`A/after_run_checks.py`, output
   `A/after_run_checks_output.txt`):
   - exit status and last line; the number of `Compiled …` lines and of lines containing `warning` or `error`; the
     run's output against `OLD/verify_parity_output.txt`, every differing line listed (expected: the driver's one
     new line and the scan's count, 6 files before and 7 now; anything else is a finding);
   - `EV` holds exactly FOURTEEN files: the toolchain record, the six signature/audit pairs and
     `plateau_terminal_sliding_kernel_identities.txt`;
   - the commission: "Compare all 14 baseline outputs byte for byte with
     docs/m2_kernel_identities_empty_directory_guard_evidence/ at ccf81af0": EACH of the fourteen compared (`cmp`,
     both sha256) with its namesake as COMMITTED at `ccf81af0` (the blob's bytes through
     `git -C /Users/liamwelsh/Claude/turmite-lean show ccf81af043c113bb6f9881f75bd38122aead6e2c:<path>`, read-only)
     and with the working-tree file in `OLD`;
   - the commission: "Confirm 36 terminal-sliding signatures and 96 distinct declarations from the independent
     production inventory. Report the fixture count separately.": the signature blocks counted from the statements
     file; the 96 from the DRIVER'S OWN LINE in the captured output (its count comes from the live environment: quote
     the line, and say how often it occurs) and, separately, from the stream by a decoder of your own in this script
     (N, the number of distinct identities, the 28 targets as four-component identities, every dependency identity
     with its count, the trailer, the transcript against the records' texts); the stream compared byte for byte with
     the prodstage stream of Phase 2 (the same sources: say whether they are identical); the fixture count (112)
     quoted from the Phase 2 logs, with the log's name;
   - the status; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256` (expected: every line OK but
     `scripts/verify_parity.sh`); which tracked files the run REWROTE, by modification time against
     `A/production_run_start.txt` (state what you see; do not describe what the run "writes" from memory).
4. Drafts in scratch (nothing placed; no name in `A` contains the letters `report`):
   - `A/regression/README_regression.md` — the reproduction note ("reproducible controls"): what each script runs,
     what it needs (the pinned toolchain; `hdiutil`; a current `.lake/build`), how long it takes, how to rerun it,
     what it leaves behind, which controls exercise the ENTRY POINT and which the production comparison DIRECTLY
     (the commission: "record which checks exercised the entry point and which exercised its production comparison
     directly"), and which results are SIMULATED; written for the EVIDENCE layout below, not for your scratch
     layout, naming every file as it will be PLACED.
   - `A/last_map_draft.tsv` (`<repository-relative destination><TAB><source path relative to SP>`) for every file
     YOU will place, and `A/last_map_pending.txt` for those that exist only later; checked by a script (sources
     exist, no destination twice, no forbidden suffix `.lean` `.olean` `.ilean` `.ndjson`, nothing outside `EV` and
     the report file, sizes).
   THE PLAN for `EV` (placed in a later phase): from YOUR tree — the report file
   (`docs/m2_independent_inventory_case_mode_fallback_report.md`; you draft it in the NEXT phase, with my figures in
   hand); `EV/verify_parity_output.txt`; `EV/verifier_diff.txt` (parent → final) and `EV/kernelreference_new_file_diff.txt`
   (the driver against nothing); `EV/after_run_checks.py` and its output; `EV/regression/` (the control scripts in
   their final form, the reproduction note, the logs of record of the Phase 2 runs on the final versions — R: logs,
   results, the summaries, the full diagnostics of every rejecting driver run, the decoded records concerned, the
   fixture states as diffs (the two labelled faulty producers are text inside the control script), and the fixture
   run's stream and transcript as labelled `.txt` files; guard: per mode, with the `hdiutil` log and the file-system record, the
   summary, the quoted refusals and the comparison with the first versions); `EV/regression/first_version/` (the
   logs of the Phase 1 runs on v1); `EV/process/subagent/` (your logs as snapshots, the three `spec_check` files,
   `departures.txt`, the scripts that made v1 and v2, the four versions as inert `.sh.txt` and `.lean.txt`, their
   diffs, your state captures); `EV/process/text_versions/` (the versions of the report with hashes, word counts,
   checks); `EV/process/` itself: your readings of my texts and `failures_and_reruns.txt` with its generator; LAST
   the inventory. From MY tree: `EV/README.md`, `EV/orchestrator_checks/`, my files of `EV/process/` (briefs, my
   failure lists, the commit message, my clock, my audits). NOT placed: replicas, isolated copies, the disk images,
   shims, derived working folders, the labelled mutated and damaged copies of evidence (the commission: "Keep
   mutations in disposable copies").
5. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged; no process of yours left
   running; nothing mounted under `A`.

## Hand-back 3 (concise; I re-check everything myself)
First line `PHASE 3 COMPLETE: both files placed; one production run, PASS; fourteen outputs identical` or
`STOPPED: …`. Then: the three repository writes with their clock readings; the production run (start, end, exit
status, last line, counts; the driver's line; the differing lines against the previous output); the fourteen
comparisons (against the commit and against the working tree); the 36, the 96 (from the driver's line and from the
stream) and the fixture count with its source; the stream against the stage-level stream; which tracked files the
run rewrote; the drafts (paths, sha256; the map: files, bytes, by folder; what is pending; anything of the plan that
cannot be done); every failure, rerun, breach and harness display with its clock reading — count your messages with
more than one tool call, your commands with a relative repository path, your commands with a second `cd` and your
Bash commands between the background launch and its notice before you write "none"; what you did not do.
