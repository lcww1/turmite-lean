# Regression controls, the Phase 1 runs (as placed in the evidence folder)

The subagent's README of its Phase 1 runs, adapted at the placement (Phase 6) to the layout of this folder; the
version written beside the runs is `process/subagent/README_regression_phase1_as_run.md`. Paths are relative to the
evidence folder `docs/m2_verifier_repair_terminal_contact_evidence/`. These runs tested the subagent's first version
of the repaired script, before the session's eight lines, the guard cases g14 to g16 and the control PA existed; the
final scripts, their runs of record and the rerun instructions are in `regression/README_regression.md`.

## What is here
- `regression/phase1/guard_controls_log.txt` and `regression/phase1/guard_controls_results.json`: the guard run of
  record, 2026-11-28 13:34:16-13:34:51 UTC: 418 verifier runs, 216 expectations met, 0 not met (the cases g01 to g13
  and two informational cases, x08).
- `regression/phase1/private_audit_controls_log.txt`: the private-audit run of record, 13:46:59-13:54:29 UTC: 33
  expectations met, 0 not met; the P+U full run 227 s, the N1 full run 208 s.
- `regression/phase1/observation_private_audit_controls_log.txt`: the observation run (`--observe-only`,
  13:44:59-13:45:14 UTC): the copy, the P+U state, the stage build and the inventory in an isolated copy, and the
  fixture records printed exactly as Lean printed them. It confirmed the private-name pattern that the first version
  already carried (written before this run).
- `regression/phase1/guard_v1.script_used.py.txt` and `regression/phase1/audit_v1.script_used.py.txt`: the two scripts
  as used by the runs of record, as inert text (save them as .py to run them). The observation run used an earlier
  version of the private-audit script, before two edits in its full-mode branch; that version was not kept.

## Rerunning
As for the final scripts (`regression/README_regression.md`), with the two script copies above saved as .py and the
subagent's first version of the verifier (`process/subagent/verify_parity_repaired_v1.sh.txt`, saved as .sh) as the
script under test.

## Not here
The working directories of the runs and their console captures (every line of each capture is in the log of its
run).
