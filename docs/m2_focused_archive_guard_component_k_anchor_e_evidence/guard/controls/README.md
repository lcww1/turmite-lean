# Controls of the focused driver's destination guard (written by the subagent)

**Needs.** macOS (hdiutil, diskutil); python3 3.10 or later (harness and guard); git, only for a status check before
and after. No Lean or Lake: both resolve to logging shims, asserted before every run.

**Paths.** The harness hard-codes this milestone's scratch layout and the repository path near its top (SP, A_REAL, O,
REPO). It reads the base driver, the b6363a65 blob, from O/base_driver/. To rerun elsewhere, edit those constants and
store the candidate as a .sh file (here: ../candidates/verify_plateau_slide_failure_candidate_v2.sh.txt).

**Runs of record** (reconstructed from the recorded arguments; A = the subagent's scratch folder):

    python3 -I A/controls/gka_guard_controls_v2.py CS r7 --candidate A/guard/verify_plateau_slide_failure_candidate_v2.sh --label v2
    python3 -I A/controls/gka_guard_controls_v2.py CI r7 --candidate A/guard/verify_plateau_slide_failure_candidate_v2.sh --label v2

**Creates and removes.** Each run creates a new folder holding:
- a 64 MB image ("Case-sensitive APFS" or "APFS"), attached at mnt/ and detached at the end, also on failure;
- out/, copied here as run_cs_r7/ and run_ci_r7/: guard_log.txt, results.jsonl, summary.txt, the diskutil outputs and
  script_used.py.

A replica of stand-ins on the image is rebuilt before every case. The git status goes to a private file. Images and
replicas are not kept.

**Result files.** results_cs_r7.tsv and results_ci_r7.tsv are made by derive_r7.py. There is one row per run of one
case on one script. The columns are:
- seq, id, group (K1–K17, X);
- version (base or cand); mode;
- kind: ACTUAL, or SIMULATED (a labelled fault injected into one lookup of the guard, or a fake python3);
- evidence_given;
- expectation and outcome (A or R, with place or class);
- status (exit); class;
- resolved_destination_seen_by_lake; created_directory; shim_calls; snapshot_equal; met;
- mine (a case the subagent added).

**When a run is met.**
- **Acceptance:** exit 97, both streams empty, exactly the two shim calls, and exactly the destination and its
  toolchain.txt created where expected.
- **Refusal:** exit 2, empty standard output, an empty shim log, and the replica identical before and after. The
  repaired guard must also give exactly its two lines with the expected class.
- **No expectation** (K14 on the base script): recorded only.

**Earlier runs** (earlier_runs/).
- **Kept:** each run's console, its tables, summary.txt, script_used.py and diskutil outputs.
- **Left out for size:** their results.jsonl and guard_log.txt.
- **Why each run was repeated:**
  - r1 → r2: the harness demanded an unreachable fault (K16.S12b; F2).
  - r3 → r4: two scratch names contained a refused word (F3, B3); r4 is v1's run of record.
  - r5 → r7: v2's first full run showed no archive refusal by the _evidence name rule, so K17 grew by eight cases.
  - r6 → r8: v1 on K17 (recorded only), repeated on the larger K17.
