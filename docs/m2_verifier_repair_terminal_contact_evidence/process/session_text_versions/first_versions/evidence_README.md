# Evidence — M2 verifier repairs and the paper audit of terminal companion contact

Milestone of 2026-11-28 on the branch `lean/m2-verifier-repair-terminal-contact-2026-11-28`, from the baseline
`e14d1e050bdf68f26353d0e9126cb086118ac3bc`. The commission is recorded verbatim in
`docs/m2_verifier_repair_terminal_contact_instruction_verbatim.md`; the report is
`docs/m2_verifier_repair_terminal_contact_report.md` (Part A the verifier, Part B the paper audit, Part C provenance).

This README was written by the orchestrating session (Claude Fable 5.2); it says what the files and folders here are
and which party made them (file by file for the top level; by folder below it; `evidence_inventory.txt` lists every
file with its sha256 and size). "The subagent" is the one Claude Opus 5.5 subagent that the session briefed for this
milestone. No file here ends in `.lean`: Lean text appears only inside scripts and in files ending `.txt` or `.diff`.

## Who did what
- **The session** checked the starting point, took the preservation baseline, placed the commission's record, fixed
  the two repair specifications (G for the destination guard, V for the audit validation) and their control
  matrices, wrote the briefs, audited the subagent's record by script after every phase, read its diff of the
  verifier and its logs of record in full, compared the thirteen outputs and the placed verifier itself (read-only),
  wrote eight lines of the verifier (the reservation in any letter case), wrote its own note on the paper question
  before the subagent's pass, read that pass and the report, and wrote this README and the commit message. The
  session ran no Lean, Lake or verifier command in this milestone.
- **The subagent** implemented G and V, wrote the regression scripts, ran both control suites twice (on its first
  version and on the final version of the script) and the two full runs of the repaired entry point inside each
  private-audit suite run, reviewed the session's eight lines, placed the repaired verifier by one command and made
  the ONE production run, made the after-run checks, made its blind pass on the paper question, read the session's
  note and the session's texts adversarially, and wrote the report.
- **Tools.** The thirteen verifier outputs are what the verifier and Lean wrote in the production run;
  `verify_parity_output.txt` is that run's standard output and error as the subagent's redirection captured them.

## Top level
- The thirteen outputs of the one production run: `toolchain.txt` and the six pairs `kernel_axiom_audit.txt` /
  `theorem_statements.txt`, `highways_…`, `plateau_…`, `plateau_separation_…`, `plateau_first_contact_…`,
  `plateau_terminal_sliding_…`. Written by the repaired `scripts/verify_parity.sh` into this directory, which the run
  itself created. Each is byte-identical to its namesake in `docs/m2_plateau_terminal_sliding_evidence/` (the
  subagent's comparison: `after_run_checks_output.txt`; the session's own:
  `orchestrator_checks/thirteen_outputs_check_output.txt`).
- `verify_parity_output.txt` — the captured output of that run (ends `verify_parity: PASS`).
- `verifier_diff.txt` — `diff -u` of the verifier as committed at the baseline against the repaired one (the
  subagent's file; 63 lines added, 6 removed).
- `after_run_checks.py`, `after_run_checks_output.txt` — the subagent's read-only checks after the run.
- `README.md` — this file (the session). `evidence_inventory.txt` — every other file of this directory with sha256
  and size, written last by the subagent's script.

## `regression/` — the reproducible controls (the subagent's)
- `README_regression.md` says what each script runs, what it needs and how long it takes. `guard_controls.py` builds
  a disposable replica with stand-in archives and shimmed `lean`/`lake` and runs every case against the baseline
  script and the script under test; `private_audit_controls.py` builds an isolated copy of the sources, applies the
  fixtures there and runs the controls of the audit validation; `compare_v1_v2.py` compares two guard runs. Each
  takes an empty working directory and writes only there. The fixtures are Lean text inside
  `private_audit_controls.py`; the states they produce are recorded as diffs.
- The logs of record are those of the runs on the FINAL script (2026-11-28, Phase 2); `regression/phase1/` holds the
  logs, the README and the script versions of the runs on the subagent's first version (Phase 1), before the
  session's eight lines, the cases g14–g16 and the control PA existed.
- Not here: the replicas and the isolated copies themselves (the scripts rebuild them; the copies hold the
  repository's Lean sources and a clone of Lake's build directory).

## `orchestrator_checks/` — the session's own checks
- The preservation baseline: `baseline_out.txt` (the baseline script's output), `tracked.sha256` (the 6,954 tracked
  files at the baseline) and `archives_tracked.sha256` (the 6,279 tracked files of the 104 directories under
  `docs/`). Of the third list, the author's 1,514 untracked files, only the digest and the line count are here
  (`untracked_list_digest.txt`): the session did not put the names of the author's untracked files into a tracked
  file. The record's header says that the three lists are copied into this evidence; for the third list that
  sentence is not carried out, by this decision of the session.
- The outputs of the session's state check (`check.sh`, a read-only script) at the launch, after each phase and
  before the final placement.
- `thirteen_outputs_check.py` with its output; `reserved_directories_check_output.txt` (all 80 reserved directories
  exist; every directory under `docs/` is recognised by the list, the name rule or `toolchain.txt`).
- The session's eight lines of the verifier: `make_v2_verifier.py` (the two exact replacements) and
  `diff_v1_to_v2.txt`; `my_diff_v1.txt`, the session's own diff of the baseline against the subagent's first version.
- The session's citation checks of the subagent's blind pass and of the report.

## `process/` — how the work went
- The session's files: the tools that extracted and composed the commission's record; the briefs of every phase
  (`process/briefs/`), with the session's lists of its own failures; the messages that started the subagent and its
  phases; a snapshot of the session's clock; the script audits of the subagent's record and their scripts; the
  baseline and check scripts; `orchestrator_note_paper.md`, the session's note on the paper question, frozen before
  the subagent's pass; the session's reading of the report's first version; the earlier versions of the session's
  texts with the lists of changes; `commit_message.txt`.
- The subagent's files (`process/subagent/` and `process/report_versions/`): its logs (clock, conduct, failures,
  steps); `spec_check.txt`; the script that made its first version of the verifier, that version and its diff; its
  review of the session's eight lines; `paper_pass1.md`, its blind pass, with its checker and search script; its
  review of the session's note; the versions of the report with their word counts and citation checks; its readings
  of the session's texts; `failures_and_reruns.txt`, the failures of both parties, generated at the end.

## What was run here, and what is earlier evidence
Run in this milestone: the two control suites, twice; four full runs of the repaired entry point inside the isolated
copies (two per private-audit suite run); the one production run. No exporter and no nanoda ran. Earlier evidence,
not rerun: the evidence folders of the earlier milestones under `docs/` (unchanged at every state check of the
session: 6,279 tracked files in 104 directories) and the reviews of them; the independent review that the commission
describes was not seen by either party beyond the commission's own words.

## What is not claimed
No theorem was added and no Lean source changed. Part B of the report is a paper audit and is not kernel-checked.
Whether a collision exists, and determination on R, remain open.
