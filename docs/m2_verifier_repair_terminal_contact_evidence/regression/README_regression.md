# Regression controls for the repairs of `scripts/verify_parity.sh` (as placed in the evidence folder)

The subagent's README of the regression controls, adapted at the placement (Phase 6) to the layout of this folder;
the version written beside the runs is `process/subagent/README_regression_phase2_as_run.md`. Paths are relative to
the evidence folder `docs/m2_verifier_repair_terminal_contact_evidence/`, except those beginning `scripts/` or
`docs/` (relative to the repository). The scripts here are the final versions (Phase 2); each ran once as recorded
below, and none was edited after its run of record.

## What is here
- `regression/guard_controls.py`: the controls of the evidence-destination guard (finding 1).
- `regression/private_audit_controls.py`: the controls of the terminal-sliding audit validation (finding 2).
- `regression/compare_v1_v2.py`: compares the results files of two guard runs.
- The logs of record: `regression/guard_controls_log.txt`, `regression/private_audit_controls_log.txt` and
  `regression/compare_v1_v2_log.txt`; the guard run's results file `regression/guard_controls_results.json`; the
  exit status of the private-audit run, `regression/private_audit_controls_exit_status.txt` (the guard's and the
  comparison's exit statuses, both 0, were printed by the launching command).
- The five fixture states of the private-audit run, as diffs against the pristine copy:
  `regression/fixture_states/P_U.diff`, `regression/fixture_states/N1.diff`, `regression/fixture_states/N1b.diff`,
  `regression/fixture_states/N2.diff`, `regression/fixture_states/PA.diff`.
- `regression/phase1/`: the runs on the subagent's first version of the script, with their own README.

## `guard_controls.py`
    python3 -I regression/guard_controls.py WORKDIR --repo <repository> \
        --baseline <verify_parity.sh as committed at e14d1e05> --under-test <script under test>

It builds, in WORKDIR/replica/, a disposable replica: the script of the run and a docs/ of stand-in directories made
by the script itself (one per name of the script's list of 80 reservations, the terminal-sliding archive, two
unlisted archives, an ordinary parent, an ordinary directory holding toolchain.txt, the symlink fixtures), never a
copy of the real docs/. `lean` and `lake` are shims that log every call; `lake build` exits 97, so no toolchain is
started. Every case runs against both scripts, each time from a freshly rebuilt replica (the lifecycle sequences
excepted). ACCEPTED: exit status 97, the destination created holding toolchain.txt, a non-empty shim log. REFUSED:
exit status 2, the refusal on standard error, an empty shim log, the replica unchanged (names, types, sizes, link
targets, hashes). Cases g01 to g16. Needs python3, /bin/sh and git (status only); no Lean. Run of record: 2026-11-28
14:12:12-14:12:43 UTC (31 s): 422 verifier runs, 220 expectations met, 0 not met.

## `compare_v1_v2.py`
    python3 -I regression/compare_v1_v2.py regression/phase1/guard_controls_results.json \
        regression/guard_controls_results.json OUT_LOG --except x08u-root x08u-child

It compares, per case and version, the exit status, the complete standard error (each run's replica path
normalised), the shim-log length, the snapshot equality and the entries created or vanished. Run of record: 414
pairs compared, all equal, none missing; new in the second run: g14-child, g14-root, g15, g16. (At the run the two
results files were read from the runs' working directories; they are the two files named above.)

## `private_audit_controls.py`
    python3 -I regression/private_audit_controls.py WORKDIR --repo <repository> --under-test <script under test> \
        --baseline <verify_parity.sh as committed at e14d1e05> [--tracked-hashes <list>] [--observe-only] [--skip-version-check]

It builds WORKDIR/iso/, an isolated copy of the repository's sources made by an explicit list (the tracked files
under TurmiteLean/ and scripts/, TurmiteLean.lean, lakefile.toml, lake-manifest.json, lean-toolchain and the four
docs/*.txt files read by `scripts/verify_preserved_milestones.py`), checks every copy, replaces the copy's verifier
by the script under test and gives the copy Lake's build directory by a copy-on-write clone. The fixtures are Lean
text inside the script; each state is made from the pristine copy and recorded as a diff (the five files of
`regression/fixture_states/`). Controls: P+U and N1 (full runs of the entry point in the copy); PRE (the baseline's
final check block on the P+U outputs); N3a to N3d and M (derived copies of the real P+U audit); N1b and N2 (the
verifier's own stage build and inventory commands); PA (a private definition with generated auxiliaries). Needs the
repository with a current .lake/build, the pinned toolchain leanprover/lean4:v4.34.1 installed for elan, python3,
git (read only), cp, diff and sh; Lean and Lake run only inside the copy, one process at a time, under nice -n 19.
Run of record: 2026-11-28 14:13:06-14:20:22 UTC (435 s; --skip-version-check, the version having been checked once
in Phase 1): 38 expectations met, 0 not met; the P+U full run 209.0 s, the N1 full run 205.3 s.

## Not here
The working directories of the runs (the replicas, the shims and shim logs, the isolated copies, the extracted check
blocks, the derived audits, the stage areas); the console captures (every line of each is in the log of its run);
the copies of the scripts as used (byte-identical to the scripts here). The scripts rebuild all of it in an empty
WORKDIR.
