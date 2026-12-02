# Evidence: the nested archive symlink guard; corrections to the K and anchor E paper

Milestone branch `lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02`, base commit
`c03ea00f83c2d42f44735a39f07b6981ace8e0c4`. The report is
`docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md` (its Part B is the correction note); the
commission as issued is `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md`. This
README was written by the orchestrating session (Claude Fable 5.2) and read adversarially by the subagent (Claude
Opus 5.5, max effort). Paths below are relative to this folder. The files were placed by the session, by script,
from two trees staged in scratch (the subagent's and its own). The process files are snapshots taken before the
placement; what happened afterwards (the placement, the subagent's check of the placed tree, the commit) is in the
commit message and in the session's hand-back to the author. Every inherited report and evidence folder, the
previous milestone's among them, is frozen: nothing in this folder replaces a file there.

## What is here

- `MANIFEST.sha256` — one line for every other file of this folder: sha256, size in bytes, path; sorted by path.
  From this folder, `awk '{print $1 "  " $3}' MANIFEST.sha256 | shasum -a 256 -c` checks the digests (no path in
  this folder contains a space).
- `guard/` — the repair of the one production file that changed,
  `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
  - `guard_change.diff`: the change against the base commit.
  - `spec_check_v4.txt`: the subagent's check of the placed version against the session's design (H0 to H6), the
    limits as they now stand, and the cost of the discovery walk.
  - `candidates/`: both candidates of this milestone (v3, superseded: two comment passages, eight lines, differ;
    v4, the placed bytes), their differences, the static checks with their scripts, and the scripts, parts files and logs that
    built the candidates. Shell scripts are stored with the added suffix `.txt`.
  - `controls/`: the control harness of record and how it was made from the previous milestone's; its results on
    a case-sensitive and a case-insensitive APFS image (run r10), the complete outputs of the two r10 run folders
    (`run_cs_r10/`, `run_ci_r10/`: per run the log line with its diagnostic, and the JSON lines with the
    injected faults and the traced lookups), the tables derived from them, `commands_run.txt` (the command lines as they
    were run) and a README; `controls/earlier_runs/` holds the smoke run r9. Every control ran the actual entry
    point (the previous script or a candidate) in a disposable replica with `lean` and `lake` shims first on
    PATH; none ran Lean or Lake, none ran a script inside the repository itself, and none touched a real archive.
    The inherited control that records the gap, K17.N2, is in the previous milestone's evidence
    (`docs/m2_focused_archive_guard_component_k_anchor_e_evidence/guard/controls/k17_table_r7.txt`), unchanged.
  - `session_sample/`: the session's own, independent sample (its harness, consoles and result files): a dry run
    of its 75 cases on the previous script (66 met; the nine not met are new cases that the repair changes) and
    the 75 cases on candidate v4, on the scratch volume and on a disposable case-sensitive image; and the
    session's own diff of v4 against the previous script.
- `focused/` — exactly the five output files of the ONE production run of the repaired driver (2026-12-02,
  19:19:00 to 19:19:15 UTC, into a new directory under an ordinary scratch parent), copied here after the run and
  after the comparison. They are byte-identical to the Git blobs at the base commit under
  `docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/`. Because this folder holds
  `toolchain.txt`, the guard refuses a destination at or beneath it.
- `focused_run/` — the run's captured output, its start and end, the record of the placement of the script, the
  difference of the captured output from the previous run's, and the session's own byte comparison of the five
  files (`session_cmp_of_five_outputs.txt`; an earlier record with a wrong count of signature heads is kept beside
  it under a name that says so).
- `paper/` — the correction note's history: the subagent's first version and its list of claims, written from the
  sources before it saw the session's notes; the session's source notes, frozen before the paper brief went out;
  the subagent's review of those notes; and the citation checks of both parties. The correction note itself is
  Part B of the report. Its new statements are paper results; nothing in this folder is kernel-checked.
- `process/` — how the work went: `process/session/` (the session's briefs, messages, clock, failure list, its
  starting-point figures, its decision on the harness refusal of the paper phase, script audits of the subagent's record, state checks and the
  scripts that made them) and `process/subagent/` (a snapshot of the subagent's logs — its `README.txt` gives the
  time, and the logs go on — and `text/`, the versions of the report with their checks).

## What is not here

- The names and the list of the author's untracked files. The commission: "Keep names and the list private." Only
  the count and the digest of the list are placed (`process/session/untracked_list_digest.txt`).
- The replica trees and the disk images of the controls. They are disposable; the harness rebuilds them.
- Any Lean source, build product or kernel export. No theorem statement, Lean source, toolchain file or dependency
  changed in this milestone.
- A rerun of the full verifier or of the independent kernel check. The commission: "The prior full-verifier and
  independent kernel records are sufficient for this driver-only change."

## Reading the guard evidence

A refusal in the control results means: exit status 2, a diagnostic on standard error, an empty standard output,
no call of a shim, and an unchanged fixture tree; a refusal of the repaired guard is exactly its two lines (the
diagnostic with the expected class and "Nothing was created, built or written."). An acceptance means: the
destination was created, both streams stayed empty, the shim log holds exactly its two calls, and the driver ended
with the shim's own status 97. `ACTUAL` cases use the real file system of the image; `SIMULATED` cases inject a
labelled fault into one lookup of the guard, or put a fake `python3` first on PATH; `TRACED` cases run the guard
under the tracing runner with no fault injected and compare what it listed with the directories that physically
lie under the replica's `docs/`. The limits of the guard, and the reading question put to the author (an archive
name that can be reached only through a directory link is recognised only by its marker), are in the report,
section A6.
