# Evidence — M2 verifier repairs and the paper audit of terminal companion contact

Milestone of 2026-11-28 on the branch `lean/m2-verifier-repair-terminal-contact-2026-11-28`, from the baseline
`e14d1e050bdf68f26353d0e9126cb086118ac3bc`. The commission is recorded verbatim in
`docs/m2_verifier_repair_terminal_contact_instruction_verbatim.md`; the report is
`docs/m2_verifier_repair_terminal_contact_report.md` (Part A the verifier, Part B the paper audit, Part C provenance).

This README was written by the orchestrating session (Claude Fable 5.2); it says what the files and folders here are
and which party made them (file by file for the top level and for `process/` itself; by folder below them;
`evidence_inventory.txt` lists every other file with its sha256 and size). "The subagent" is the one Claude Opus 5.5
subagent that the session briefed for this milestone. No file here ends in `.lean`, `.olean`, `.ilean` or `.ndjson`;
Lean text (fixtures, statement lines, quotations) appears only inside scripts and in files ending `.txt`, `.diff` or
`.md`.

## Who did what
- **The session** checked the starting point, took the preservation baseline, placed the commission's record, fixed
  the two repair specifications (G for the destination guard, V for the audit validation) and their control
  matrices, wrote the briefs, audited the subagent's record by script after each phase up to the placement, read its
  diff of the verifier and its logs of record in full, compared the thirteen outputs and the placed verifier itself
  (read-only), wrote eight lines of the verifier (the reservation in any letter case), wrote its own note on the
  paper question before the subagent's pass, read that pass and the report, and wrote this README and the commit
  message. The session ran no Lean, Lake or verifier command in this milestone.
- **The subagent** implemented G and V, wrote the regression scripts, ran the observation run of the audit suite,
  both control suites twice (on its first version and on the final version of the script), the two full runs of the
  repaired entry point inside each private-audit suite run, and the comparison of the two guard runs, reviewed the
  session's eight lines, placed the repaired verifier by one command and made the ONE production run, made the
  after-run checks, made its blind pass on the paper question, read the session's note and the session's texts
  adversarially, and wrote the report.
- **Tools.** The thirteen verifier outputs are what the verifier and Lean wrote in the production run;
  `verify_parity_output.txt` is that run's standard output and error as the subagent's redirection captured them
  (its command ended `> …/production_run_output.txt 2>&1`, by the session's audit of the submitted command).

## Top level
- The thirteen outputs of the one production run: `toolchain.txt` and the six pairs `kernel_axiom_audit.txt` /
  `theorem_statements.txt`, `highways_…`, `plateau_…`, `plateau_separation_…`, `plateau_first_contact_…`,
  `plateau_terminal_sliding_…`. Written by the repaired `scripts/verify_parity.sh` into this directory, which the run
  itself created. Each is byte-identical to its namesake in `docs/m2_plateau_terminal_sliding_evidence/` (the
  subagent's comparison: `after_run_checks_output.txt`; the session's own:
  `orchestrator_checks/thirteen_outputs_check_output.txt`).
- `verify_parity_output.txt` — the captured output of that run (ends `verify_parity: PASS`).
- `verifier_diff.txt` — `diff -u` of the verifier as committed at the baseline against the repaired one (the
  subagent's file; 63 lines added, 6 removed; its header names a scratch copy of the committed file, byte-identical
  to it).
- `after_run_checks.py`, `after_run_checks_output.txt` — the subagent's read-only checks after the run.
- `README.md` — this file (the session). `evidence_inventory.txt` — every other file of this folder and its
  subfolders with sha256 and size, written last by the subagent's script.

## `regression/` — the reproducible controls (the subagent's)
- `README_regression.md` says what each script runs, what it needs and how long it takes (the subagent adapted it
  to this folder's layout at the placement; the versions written beside the runs are in `process/subagent/`).
  `guard_controls.py` builds a disposable replica with stand-in archives and shimmed `lean`/`lake` and runs every
  case against the baseline script and the script under test; `private_audit_controls.py` builds an isolated copy of
  the sources, applies the fixtures there and runs the controls of the audit validation. These two each take an
  empty working directory and write only there; `compare_v1_v2.py` reads the results files of two guard runs and
  writes one log. The fixtures are Lean text inside `private_audit_controls.py`; the five states they produce are
  recorded as diffs in `fixture_states/`.
- The logs of record (`guard_controls_log.txt`, `private_audit_controls_log.txt`, `compare_v1_v2_log.txt`) and the
  guard run's results file (`guard_controls_results.json`) are those of the runs on the FINAL script (2026-11-28,
  Phase 2). `regression/phase1/` holds the same for the runs on the subagent's first version (Phase 1) — its README,
  the two logs, the observation run's log, the guard results file and the two script versions as used — before the
  session's eight lines, the cases g14–g16 and the control PA existed.
- Not here: the working directories of the runs — the replicas, the shims and shim logs, the isolated copies (they
  hold the repository's Lean sources and a clone of Lake's build directory), the extracted check blocks, the derived
  audits, the console captures (the subagent found every line of each Phase 2 capture in its run's log) and the
  Phase 2 copies of the scripts as used (byte-identical to the scripts placed here, by the subagent's comparison).
  The scripts rebuild all of it.

## `orchestrator_checks/` — the session's own checks
- The preservation baseline: `baseline_out.txt` (the baseline script's output), `tracked.sha256` (the 6,954 tracked
  files at the baseline) and `archives_tracked.sha256` (the 6,279 tracked files of the 104 directories under
  `docs/`). Of the third list, the author's 1,514 untracked files, only the digest and the line count are here
  (`untracked_list_digest.txt`): the session did not put the paths of the author's untracked files into a tracked
  file. The record's header says that the three lists are copied into this evidence; for the third list that
  sentence is not carried out, by this decision of the session. (The 17 top-level names of the author's untracked
  entries do appear here, in captures of the working-tree status, and one of them as the name of a stand-in in the
  guard controls; by the session's search, two tracked files of earlier evidence folders already contain that name.)
- The outputs of the session's state check (`check.sh`, a read-only script) at the launch, after each phase and
  before the final placement.
- `thirteen_outputs_check.py` with its output; `reserved_directories_check_output.txt` (all 80 reserved directories
  exist; every directory directly under `docs/` is recognised by the list, the name rule or `toolchain.txt`).
- The session's eight lines of the verifier: `make_v2_verifier.py` (the two exact replacements) and
  `diff_v1_to_v2.txt`; `my_diff_v1.txt`, the session's own diff of the baseline against the subagent's first version.
- The session's citation checker and its outputs for the subagent's blind pass and for the first two versions of
  the report (the third version differs from the second by three replacements that touch no quotation).

## `process/` — how the work went
- The session's files, in `process/` itself: the tools that extracted and composed the commission's record; the
  messages that started the subagent and its phases; a snapshot of the session's clock; the script audits of the
  subagent's record and their scripts; the baseline, check and staging scripts; `orchestrator_note_paper.md`, the
  session's note on the paper question, frozen before the subagent's pass; the session's reading of the report's
  first version and its decisions on the subagent's readings; `commit_message.txt`. In `process/briefs/`: the briefs
  of every phase, with the session's lists of its own failures. In `process/session_text_versions/`: the earlier
  versions of this README and of the commit message, with the lists of changes.
- The subagent's files, in `process/` itself: its readings of the session's texts
  (`review_of_session_texts_pass1.txt`, …) and `failures_and_reruns.txt` — the failures, reruns and breaches of both
  parties, generated at the end by the subagent's script from its logs and from the session's list as given — with
  that script.
- `process/subagent/` (the subagent's): its logs (clock, conduct, failures, steps); `spec_check.txt`; the script
  that made its first version of the verifier, that version as inert text and its diff; its review of the session's
  eight lines; its state captures; `paper_pass1.md`, its blind pass, with its checker and its search script (the
  outputs of the Phase 3 searches were not saved); its review of the session's note with three search outputs; its
  word counters and the generators of the report's second version; the regression READMEs as written beside the
  runs; its final map of the placement.
- `process/report_versions/` (the subagent's): the versions of the report with their hashes, word counts,
  citation-check outputs and lists of changes.

## What was run here, and what is earlier evidence
Run in this milestone, all by the subagent: one observation run of the private-audit suite (the stage build and the
inventory in an isolated copy, before the Phase 1 controls); the two control suites, twice; four full runs of the
repaired entry point inside the isolated copies (two per private-audit suite run); the one production run. Read-only
checks: the subagent's comparison of the two guard runs and its after-run checks; the session's state checks and
comparisons. No exporter and no nanoda ran. Earlier evidence, not rerun: the evidence folders of the earlier
milestones under `docs/` (unchanged at every state check of the session: 6,279 tracked files in 104 directories) and
the reviews of them; the independent review that the commission describes was not seen by either party beyond the
commission's own words.

## What is not claimed
No theorem was added and no Lean source changed. Part B of the report is a paper audit and is not kernel-checked.
Whether a collision exists, and determination on R, remain open.
