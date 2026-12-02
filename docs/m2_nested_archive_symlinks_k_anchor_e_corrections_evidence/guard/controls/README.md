# Controls of the nested archive guard (written by the subagent)

**Needs.** macOS (hdiutil, diskutil); python3 ≥ 3.10 (here 3.13.12); git, only for private status checks before
and after. No Lean or Lake: both are logging shims. The harness hard-codes the scratch layout and the repository
path (SP, A_REAL, O, REPO) and reads the base driver (sha256 f593776f...) from O/base_driver/; to rerun, edit them and
restore ../candidates/verify_plateau_slide_failure_candidate_v4.sh.txt as a .sh file.

**How the harness was made.** From gka_guard_controls_v2_copy.py, a byte copy of the previous milestone's harness,
make_harness_nsc.py and harness_patch_parts.txt made nsc_guard_controls.py; make_harness_nsc_b.py and
harness_patch_parts_b.txt made the harness of record, nsc_guard_controls_b.py. Diffs and make logs are beside them.

**Runs of record**, as in commands_run.txt (where each line ends in one space):

    2026-12-02 19:01:12 UTC | python3 -I /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/controls/nsc_guard_controls_b.py CS r10 --candidate /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/guard/verify_plateau_slide_failure_candidate_v4.sh --label v4
    2026-12-02 19:02:45 UTC | python3 -I /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/controls/nsc_guard_controls_b.py CI r10 --candidate /private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc/guard/verify_plateau_slide_failure_candidate_v4.sh --label v4

**Creates and removes.** Each run creates a new folder with a 64 MB image (Case-sensitive APFS or APFS), attached at
mnt/ and detached at the end, also on failure, and out/, copied here as run_cs_r10/ and run_ci_r10/ (guard_log.txt,
results.jsonl, summary.txt, invocation.txt, the diskutil outputs, script_used.py = nsc_guard_controls_b.py). A replica
of stand-ins is rebuilt on the image for every case and version; a lifecycle sequence's steps share one. Images, mount
points and replicas are not kept.

**Result files.** derive_nsc.py writes results_cs_r10.tsv, results_ci_r10.tsv, k18_table_r10.txt, cross_mode_r10.txt,
compare_r7cand_r10.txt (against the previous milestone's r7) and summary_r10.txt; k18_compact.py writes
k18_compact_r10.txt. A row of a results table is one run of one case on one version: seq; id; group; version (base =
the placed script of c03ea00f, cand = v4); mode (CS, CI); kind; evidence_given; expectation and outcome (A, or R with
its class); status (exit); class; resolved_destination_seen_by_lake; created_directory; shim_calls; snapshot_equal;
met; mine (the subagent's cases).

**Kinds.** ACTUAL: the real entry point on real stand-ins. SIMULATED: a labelled fault injected into one lookup or the
interpreter version (K16.S16) of the guard, or a fake python3. TRACED: no fault, every lookup traced, the listings
checked against the physical directories under docs/.

**When a run is met.** Acceptance: exit 97, both streams empty, exactly the two shim calls, exactly the destination and
its toolchain.txt created, that directory being the EVIDENCE lake saw. Refusal: exit 2, empty standard output, an empty
shim log, the replica unchanged, the expected class and text. A run reaching the 60 s limit is not met.

**Why r9 was followed by r10.** r9 (earlier_runs/: console, summary, invocation) was a smoke run: the first harness,
K18 only, CS, v3; 72 cases, all met. Then v4 replaced v3 (comments only) and the harness gained seven K18 cases. r10
is the run of record: every group, both volumes, harness b, v4.
