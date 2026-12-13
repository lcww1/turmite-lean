# Evidence — M2: last visit to the top-right cell and exclusion of two support arcs, kernel-checked

This folder holds the evidence of the milestone that `docs/m2_last_visit_support_arcs_instruction_verbatim.md`
commissions and that `docs/m2_last_visit_support_arcs_report.md` reports. Two parties worked on it: the
orchestrating session (Claude Fable 5.2), which fixed the statements, wrote the briefs, ran its own checks and wrote
this file, and ONE subagent (Claude Opus 5.5 at max effort), which proved the theorems, wrote the focused driver, ran
the runs of record and wrote the report. @@TIMES_SENTENCE@@
`MANIFEST.sha256` lists every file of the milestone with its digest and size: the files of this folder (except the
manifest itself), the report, the verbatim record, the two modules and the five driver files. This file is short on
purpose: the report carries the account; here is what each part of the folder is, who made it, and what it does and
does not show.

## What the milestone adds

- Two Lean modules in a new directory, with four public theorems, private helpers and no definition:
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean`
  (`topRight_cell_north_history_eq_natParity_last_pass`, the commission's A; `topRight_cell_last_pass_exchanged`,
  its B; `topRight_cell_side_history_eq_natParity_last_pass`, its C) and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean`
  (`not_both_entry_sides_support_of_gap_three`, its D). Neither module imports the other, so there are two import
  paths: `TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit` and
  `TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs`. Lean's own print of the four statements is
  `focused/plateau_last_visit_support_arcs_theorem_statements.txt`.
- All four theorems are CONDITIONAL on their hypotheses. Nothing in this folder shows that a pair of returns with
  those hypotheses exists, nor which parity the last visiting lap has at any pair, nor which value a history label
  takes at any pair, nor that a cell with a supporting entry side exists at any pair.
- The two further propositions of the commission's section 3 (the criterion with `k % 2 = 0`, and the mask
  equivalence) are checked as Lean EXAMPLES in conformance files outside the library; no declaration of the
  library states them.
- Open and deferred, in the commission's words:
  {{68|At each shortest-gap tuple|forces k even.}}
  {{68|Neither the parity formula|settles P3.}}
  {{68|Leave the full visit-count classification|audits for later.}}
- Section 6 of the report supersedes three wordings of the paper audit
  `docs/m2_p3_north_edge_history_forcing_audit.md` (its lines 68, 86 and 102), as the commission asks. That is TEXT
  with citations; the audit and its instruction record are unchanged.
- A focused driver, `scripts/plateau_last_visit_support_arcs/` (five files): four made from the files of the
  previous Lean milestone's driver (`scripts/plateau_north_edge_history/`) by replacements, and the fifth, the
  expected statements, printed by Lean; the descriptive comment in the shell driver's header and in line 4 of
  `TheoremStatements.lean` was replaced afterwards (item 9 below); the verbatim record; the report; this folder.
- By the session's re-hashes of the worktree's 12,380 tracked files against the list taken before the work (the last
  one before the staging: `orchestrator_checks/tracked_baseline_check_summary.txt`), each of those files had its
  listed content at the time of each re-hash, and each status check of the worktree showed no tracked file modified.
  That is what the re-hashes show; they are not a comparison of trees. The comparison of the commit's tree with its parent can only be made after
  the commit; it is the session's check after the commit and is not in this folder.

## Sources and their hashes

@@EIGHT_TABLE@@

@@SOURCE_TIMES@@

## Commands and results, in the order of the work

Each item names the party and the files that hold the commands, the statuses and the outputs. Times are GMT; those
before midnight are of 2026-12-12, the others of 2026-12-13.

@@STEPS@@

@@RUNS_TABLE@@

@@AFTER_RUNS@@

## The parts of this folder

- The fourteen files at the top level beside this README and the manifest, and `verify_parity_output.txt`: the
  outputs and the captured output of run 1 (the accepted verifier, unchanged); `parity_run/`: its start and end
  records.
- `focused_f2_f3/`, `focused_top_right_cell/`, `focused_lower_row_separation/`, `focused_south_support_side/`,
  `focused_first_contact_visit_count/`, `focused_all_gap_sharing/`, `focused_north_edge_history/`: the five outputs
  of each inherited focused driver's run of record; the folders of the same names with `_run` hold each run's start
  and end records and captured output.
- `focused/` and `focused_run/`: the same for the NEW driver — the focused evidence of the four new theorems.
- `repository_build_run/`: the repository build of record.
- `nanoda/`: the session's exporter and nanoda check, with its own README.
- `subagent/` (334 files): files of the subagent's scratch folder, copied by its staging script; `process/subagent_staging/stage_map.tsv` names the source of each file that it staged, and `process/subagent_staging/left_out.txt` what it left out. The subfolders: `subagent/logs/` (its four logs as they stood at that staging); `subagent/phase1/`, `subagent/phase2/`, `subagent/phase2d/`, `subagent/phase4/` and `subagent/phase5/` (by the phase of the work); `subagent/controls/`; `subagent/runs_of_record/` (the runs' own records are the `_run` folders above). Among these files are its builds, conformance files, inventories, the driver's development, its controls, its comparisons and summaries for the runs of record, the two versions of the report with their drafts, templates, build scripts, checks and lists of claims, the outputs of its first, stopped staging run, its audit of its own log texts and the checks it made for its reading of the session's three texts; the list is a selection, not the folder's whole contents@@SUBAGENT_PARTS@@.
- `orchestrator_checks/` (89 files, no subfolder), all the session's: its check scripts as they ran (30 Python scripts, and three shell scripts kept as `.sh.txt`); three Lean files that it wrote for its checks, kept as `.lean.txt`; 51 captured outputs, of those scripts and files, of two baseline builds and of checks that its commands made; and two lists, `orchestrator_checks/frozen_eight.sha256` (the digests of the eight frozen files) and `orchestrator_checks/lean_files_no_replay.txt` (341 Lean files, none of them a closed module).
- `process/`: the session's clock, its failures list, its messages to the subagent, the bodies of the subagent's hand-backs, the session's script audits of the subagent's record and the commit message as drafted before the commit. In `process/briefs/`: the briefs as issued, one draft that was not sent, the generators of four of them, the session's figures and the other texts that went with the briefs; its subfolders hold what went with the briefs of Phases 2b, 2c, 2d and 5 and, for each stopped commit attempt, its brief, its other inputs and the session's texts as then placed. In `process/subagent_staging/`: byte copies of the map, the manifest and the left-out list of the subagent's last staging tree. In `process/subagent_files_of_commit_attempt_1/` and the folders numbered after it: the session's copies of the subagent's logs and files of each stopped commit attempt (items 17 onwards). The other files at the top level of `process/` are the session's scripts, templates and source texts, among them the tools with which it made the verbatim record, the figures for the briefs, this README and the commit message, took texts from its own record, audited the subagent's record and staged, and its check of the commit.

## What the checks show, and their limits

@@LIMITS@@

## Failures and deviations, by party

- The session's own list: `process/my_failures.txt` (@@FAILURE_COUNT@@ items, in order). Its decisions are in items
  A5, B2 to B4, D1, E3 and F3 of `process/briefs/session_figures_phase4.txt`: two modules in a new directory with
  two import paths, the last-visit condition as one hypothesis in B and C, the name `_huv` of an unused hypothesis
  of D, a new driver folder, the branch ref and the worktree registration that creating the isolated worktree added
  to the repository's shared git directory, the nanoda chain run twice, 54 of the 56 control rows not rerun after
  the last change of two comments, and the disposable checkout as a clone with a copied build directory.
- The subagent's own logs of its failures and breaches are under `subagent/`; the report's section 9 gives them with
  counts, and the bodies of its hand-backs are `process/subagent_handback_phase*.txt`.
- The session's script audits of the subagent's record, phase by phase: `process/orchestrator_transcript_audits.txt`
  (they read submitted tool inputs only).

## Not in this folder

@@NOT_HERE@@
