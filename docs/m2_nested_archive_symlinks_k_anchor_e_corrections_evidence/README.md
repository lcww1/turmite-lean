# Evidence: the nested archive symlink guard; corrections to the K and anchor E paper

Milestone branch `lean/m2-nested-archive-symlinks-k-anchor-e-corrections-2026-12-02`, base commit
`c03ea00f83c2d42f44735a39f07b6981ace8e0c4`. The report is
`docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md` (its Part B is the correction note); the
commission as issued is `docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md`. This
README was written by the orchestrating session (Claude Fable 5.2). The subagent (Claude Opus 5.5, max effort)
read its second and third versions adversarially; this fourth version applies the findings of the second reading
and was not read by the subagent again before the placement. Every path below is written from this folder, except
that a path beginning with `scripts/` or `docs/` is a repository path. The files were placed by the session, by
script, from two trees staged in scratch (the subagent's and its own). The process files are snapshots taken
before the placement. What happened afterwards is in the commit message (the placement and the session's checks
between it and the commit; the message is completed after those checks, so this folder holds no copy of it) and
in the session's hand-back to the author (the comparison of the finished commit with its parent, and the audits
of the last phases). Every inherited report and evidence folder, the previous milestone's among them, is
frozen: nothing in this folder replaces a file there.

## What is here

- `MANIFEST.sha256` — one line for every other file of this folder: sha256, size in bytes, path; sorted by path.
  From this folder, `awk '{print $1 "  " $3}' MANIFEST.sha256 | shasum -a 256 -c` checks the digests (no path in
  this folder contains a space).
- `guard/` — the repair of the one production file that changed,
  `scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
  - `guard/guard_change.diff`: the change against the base commit.
  - `guard/spec_check_v4.txt`: the subagent's check of the placed version against the session's design (H0 to
    H6), the limits, and the cost of the discovery walk; `guard/c3_anchors_v4.txt` and
    `guard/c3_cited_lines_v4.txt` hold the lines of v4 that it cites. Its limit L2 is stated more broadly than in
    the report's section A6, which amends it.
  - `guard/candidates/`: both candidates of this milestone (v3, superseded: two comment passages, eight lines,
    differ; v4, the placed bytes), their differences, the static checks with their scripts, and the scripts,
    parts files and logs that built the candidates. Shell scripts are stored with the added suffix `.txt`.
  - `guard/controls/`: the control harness of record and how it was made from the previous milestone's; its
    results on a case-sensitive and a case-insensitive APFS image (run r10), the complete outputs of the two r10
    run folders (`guard/controls/run_cs_r10/`, `guard/controls/run_ci_r10/`: per run the log line with its
    diagnostic, and the JSON lines with the injected faults and the traced lookups), the tables derived from
    them, `guard/controls/commands_run.txt` (the command lines as they were run) and `guard/controls/README.md`.
    `guard/controls/earlier_runs/` holds the console, the summary and the invocation of the smoke run r9 (the new
    group only, on the case-sensitive image, with the first harness and candidate v3); its per-case logs are not
    placed. Every control ran the actual entry point (the previous script or a candidate) in a disposable replica
    with `lean` and `lake` shims first on PATH; none ran Lean or Lake, none ran a script inside the repository
    itself, and none touched a real archive. The inherited control that records the gap, K17.N2, is in the
    previous milestone's evidence
    (`docs/m2_focused_archive_guard_component_k_anchor_e_evidence/guard/controls/k17_table_r7.txt`), unchanged.
  - `guard/session_sample/`: the session's own, independent sample (its harness, consoles and result files): a
    dry run of its 75 cases on the previous script (66 met; the nine not met are new cases that the repair
    changes) and the 75 cases on candidate v4, on the scratch volume and on a disposable case-sensitive image;
    and the session's own diff of v4 against the previous script.
- `focused/` — exactly the five output files of the ONE production run of the repaired driver (2026-12-02,
  19:19:00 to 19:19:15 UTC, into a new directory under an ordinary scratch parent), copied here after the run and
  after the comparison. They are byte-identical to the Git blobs at the base commit under
  `docs/m2_focused_archive_guard_component_k_anchor_e_evidence/focused/`. Because `focused/` holds
  `focused/toolchain.txt`, the guard refuses a destination at or beneath it.
- `focused_run/` — the run's captured output, its start and end, the record of the placement of the script in the
  repository with the script that made it (`focused_run/place_v4.py`, run by the subagent after the session had
  accepted v4), the difference of the captured output from the previous run's, and the session's own byte
  comparison of the five files (`focused_run/session_cmp_of_five_outputs.txt`; an earlier record with a wrong
  count of signature heads is kept beside it under a name that says so).
- `paper/` — the correction note's history: the subagent's first version and its list of claims, written from the
  sources before it saw the session's notes; the session's source notes, frozen before the paper brief went out;
  the subagent's review of those notes; and the citation checks of both parties. The correction note itself is
  Part B of the report. Its new statements are paper results; nothing in `paper/` is kernel-checked.
- `process/` — how the work went.
  - `process/session/`: the session's briefs with the files it handed over, its messages to the subagent, its
    clock, its failure list, its decision on the harness refusal of the paper phase, its script audits of the
    subagent's record, its state checks, the scripts that made these files, and, in
    `process/session/session_text_versions/`, the earlier versions of this README and the versions of the commit
    message written before the placement (in the last two its paragraph 5 is still a form to be completed).
  - `process/subagent/`: a snapshot of the subagent's logs (`process/subagent/README.txt` gives the time; the
    logs go on), the two hdiutil records taken before and after the control runs, and `process/subagent/text/`:
    the versions of the report with their checks, change lists and line diffs, and the subagent's two readings of
    the session's two texts with their check scripts and outputs.

## What is not here

- The names and the list of the author's untracked files. The commission: "Keep names and the list private." Only
  the count and the digest of the list are placed (`process/session/untracked_list_digest.txt`).
- The replica trees and the disk images of the controls. They are disposable; the harness rebuilds them.
- The commit message. It is the commit's own; the versions written before the placement are in
  `process/session/session_text_versions/`.
- Any Lean source, build product or kernel export. No theorem statement, Lean source, toolchain file or
  dependency changed in this milestone.
- A rerun of the full verifier or of the independent kernel check. The commission: "The prior full-verifier and
  independent kernel records are sufficient for this driver-only change."

## Reading the guard evidence

A refusal by the guard program means: exit status 2; on standard error exactly two lines, the diagnostic with the
expected class and a line ending "Nothing was created, built or written."; an empty standard output; no call of a
shim; an unchanged fixture tree. Of the refusals of the repaired script, 386 of 390 on the case-sensitive image
and 390 of 394 on the case-insensitive one have that form. The four others on each volume are not the guard
program's: K14.unset, K14.empty and K14.outside-repository-root are one-line checks of the driver itself, and in
the simulated race K16.S14 a fake `python3` creates the destination once the guard has accepted it, so that the
exclusive mkdir fails (mkdir's error and the driver's line; the entry the fake created is the one change of the
tree). An acceptance means: the destination was created, both streams stayed empty, the shim log holds exactly its
two calls, and the driver ended with the shim's own status 97. `ACTUAL` cases use the real file system of the
image. `SIMULATED` cases inject a labelled fault into a lookup of the guard (two faults in K16.S9c and S9d) or a
too old interpreter version (K16.S16), or put a fake `python3` first on PATH (K16.S11b to S11e, S14). `TRACED`
cases run the guard under the tracing runner with no fault injected and compare what it listed with the
directories that physically lie under the replica's `docs/`. The limits of the guard are in the report, section
A6, with the reading question put to the author: an archive name that can be reached only through a directory
link (a plain link out of `docs/`, or an `_evidence` link inside the target of another `_evidence` link) is
recognised only by its marker, unless the directory it leads to lies at or beneath one that is already protected.
