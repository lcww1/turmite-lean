# Evidence: the focused driver's archive guard; component K and anchor E on paper

Milestone branch `lean/m2-focused-archive-guard-component-k-anchor-e-2026-12-01`, base commit
`b6363a65edbba1b33ecfabc65a33be55ebb675a9`. The report is
`docs/m2_focused_archive_guard_component_k_anchor_e_report.md`; the commission as issued is
`docs/m2_focused_archive_guard_component_k_anchor_e_instruction_verbatim.md`. This README was written by the
orchestrating session (Claude Fable 5.2) and read adversarially by the subagent (Claude Opus 5.5, max effort). Paths
below are relative to this folder.

## What is here

- `MANIFEST.sha256` — one line for every other file of this folder: sha256, size in bytes, path; sorted by path.
  From this folder, `awk '{print $1 "  " $3}' MANIFEST.sha256 | shasum -a 256 -c` checks the digests.
- `guard/` — the repair of the one production file that changed,
  `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
  - `guard_change.diff`: the change against the base commit.
  - `spec_check_v2.txt`: the subagent's line-by-line check of the placed version against the session's specification
    (G0 to G9 and G3b), every departure from the accepted verifier's guard, and the limits L1 to L10.
  - `candidates/`: both candidates (v1, superseded; v2, the placed bytes), the difference between them and the static
    checks. Shell scripts are stored with the added suffix `.txt`.
  - `controls/`: the control harness of record, its results on a case-sensitive and a case-insensitive APFS image
    (run r7), the tables derived from them, and a README on how to rerun; `controls/earlier_runs/` holds the other
    runs. Every control ran the actual entry point in a disposable replica with `lean` and `lake` shims; none ran
    Lean, Lake or the real driver, and none touched a real archive.
  - `session_sample/`: the session's own, independent sample (its harness, consoles and result files): candidate v1
    (the run r1 is void through the session's own PATH order; r2 counts), the same cases with the later additions
    against v1 (r3), and candidate v2 (r1).
- `focused/` — exactly the five output files of the ONE production run of the repaired driver (2026-12-02,
  01:04:37 to 01:04:52 UTC, into a new directory under an ordinary scratch parent), copied here after the run and
  after the comparison. They are byte-identical to the five files of
  `docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/` at the base commit. Because this folder holds
  `toolchain.txt`, the repaired guard refuses a destination at or beneath it.
- `focused_run/` — the run's captured output, its start and end, its difference from the earlier run's captured
  output, and the session's own byte comparison of the five files (`session_cmp_of_five_outputs.txt`).
- `paper/` — the paper audit of component K and anchor E: the subagent's blind pass and its list of claims, written
  before it saw the session's note; the session's closed note, frozen before the blind brief went out (two errors in
  it, found by the session, are recorded in `process/session/my_failures.txt`, items 3 and 4); the subagent's review
  of that note; and the citation checks of both parties. Nothing in this folder is kernel-checked.
- `process/` — how the work went: `process/session/` (the session's briefs, messages, clock, failure list, script
  audits of the subagent's record, state checks and the scripts that made them) and `process/subagent/` (the
  subagent's clock, step log, failure list and conduct log).

## What is not here

- The list of the author's untracked files. The commission: "Keep the path list private." Only its count and its
  digest are placed (`process/session/untracked_list_digest.txt`); the list stays in the session's scratch folder.
- The replica trees and the disk images of the controls. They are disposable; the harness rebuilds them.
- Any Lean source, build product or kernel export. No theorem statement, Lean source, toolchain file or dependency
  changed in this milestone.
- A rerun of the nanoda check or of the full verifier. Their records in the earlier evidence directories are prior
  evidence; the commission: "The five-file focused comparison suffices for this guard-only change."

## Reading the guard evidence

A refusal in the control results means: exit status 2, a diagnostic on standard error, an empty standard output,
no call of a shim, and an unchanged fixture tree. An acceptance means: the destination was created and the driver
went on to call the shim (the shim ends the run with its own status 97). `ACTUAL` cases use the real file system of
the image; `SIMULATED` cases inject a labelled fault into one lookup of the guard, or put a fake `python3` first on
PATH. The limits of the guard are in the report, section A6.
