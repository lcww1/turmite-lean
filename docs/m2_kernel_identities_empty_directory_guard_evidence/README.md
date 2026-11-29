# Evidence — M2: kernel declaration identities and the empty-directory guard

Milestone of 2026-11-28 and 2026-11-29 on the branch `lean/m2-kernel-identities-empty-directory-guard-2026-11-28`,
from `06fc1f001bd232dd2ffccab1822e9a680baa9cd0`. The commission is recorded verbatim, under a header by the session,
in `docs/m2_kernel_identities_empty_directory_guard_instruction_verbatim.md`; this milestone's report is
`docs/m2_kernel_identities_empty_directory_guard_report.md`. Two tracked files of the baseline change, both parts of
the verifier: `scripts/verify_parity.sh` (151 lines added, 50 removed) and
`scripts/plateau_terminal_sliding/KernelAudit.lean` (38 added, 6 removed). The other paths of the commit are new: the
commission's record, the report and this folder.

This README was written by the orchestrating session (Claude Fable 5.2). It says what the files and folders here are
and which party made them: file by file for the top level, by folder below it; `process/inventory.txt` lists every
file of this folder except itself, with its sha256 and size. "The subagent" is the one Claude Opus 5.5 subagent that
the session briefed for this milestone. No file here ends in `.lean`, `.olean`, `.ilean` or `.ndjson`: the fixtures
are Lean text inside the control scripts, their logs and their diffs, and the versions of the two changed files are
kept as `.sh.txt` and `.lean.txt`.

## Who did what
- **The session** checked the starting point, took the preservation baseline, created the branch and placed the
  commission's record. Before the first brief it probed, in its scratch folder, what `pathconf` answers on an empty
  `docs/` (two 40 MB disk images, one per APFS case mode: created, attached, queried, detached; the command and its
  output, as the session's record holds them, are `orchestrator_checks/pathconf_probe_record.txt`). It wrote the two
  repair specifications (K: the identity stream, its encoding and the checks V1 to V6; E: the case mode of `docs/`,
  E1 to E3), the list of control cases and the briefs. After each phase it audited the subagent's record by script,
  ran its read-only state check and read what the phase had produced: both diffs in full, the subagent's check of
  the specifications, the results of the controls, the report. It decided the two comment-wording changes of the
  second version and the three full runs of the entry point of `06fc1f00`. Its own checks of the result are in
  `orchestrator_checks/`. It wrote this README and the commit message. By the session's count of its own commands
  (`orchestrator_checks/session_commands_check_output.txt`) none has `lean` or `lake` as a command word and none
  starts the verifier directly; the verifier's script ran for the session only inside its guard sample, in replicas
  on its two disk images, with shims in place of `lean` and `lake`.
- **The subagent** checked the two specifications before writing (it classed no finding unsound), wrote every
  changed line of the two files (two versions; the second differs from the first in comment lines only) and every
  control script, ran the controls on each version (the observation run with the scripts of `06fc1f00` before the
  first version only; the three full runs of the entry point of `06fc1f00` on the final versions only), placed the
  two files (one `cp` each) and made the ONE production run, made the after-run checks, wrote the report and the
  reproduction note, read the session's texts adversarially, placed the report and the other files of this folder
  (all but the fourteen that the run wrote), and made the one commit (one `git add` of an explicit path list, one
  `git commit`) on the session's go-ahead.
- **Tools.** The fourteen files that the production run wrote are output of the verifier, Lean and Lake;
  `verify_parity_output.txt` is that run's standard output and error as the run's command line (written by the
  session, run by the subagent) captured them.

## Top level
- The thirteen historical outputs of the one production run (`toolchain.txt` and the six pairs
  `…kernel_axiom_audit.txt` / `…theorem_statements.txt`) and a fourteenth, new in this milestone:
  `plateau_terminal_sliding_kernel_identities.txt`, the identity stream that the repaired inventory script writes and
  the verifier checks. The run itself created this directory. Each of the thirteen is byte-identical to its namesake
  in `docs/m2_audit_names_guard_identity_anchor_e_evidence/` as committed at `06fc1f00` (the subagent's comparison:
  `after_run_checks_output.txt`; the session's: `orchestrator_checks/thirteen_outputs_check_output.txt`).
- `verify_parity_output.txt` — the captured output of that run (it ends `verify_parity: PASS`).
- `verifier_diff.txt`, `kernelaudit_diff.txt` — the two files of `06fc1f00` against the placed ones (the subagent's).
- `after_run_checks.py`, `after_run_checks_output.txt` — the subagent's read-only checks after the run.
- `README.md` — this file (the session).

## `regression/` — the controls and the reproduction note (the subagent's)
`README_regression.md` says what each script runs, what it needs and how to rerun it. `kie_audit_r2.py` holds the
kernel-identity controls: it builds an isolated copy of the sources and writes genuine Lean fixtures into it, among
them private theorems whose names hold a line feed and U+2028, a generated name with the component
`review» anchor`, pairs of different names that print alike, a numeric against a string component, a forbidden
dependency, a target-module axiom and a missing target. `kie_guard_r2.py` holds the destination-guard controls; each
invocation makes one disposable APFS disk image of the case mode it is given. `kie_guard_summary_r2.py` makes the
tables of both modes, `kie_records_concerned_r2.py` decodes the records that the damaged-evidence variants concern,
`compare_r1_r2.py` compares the runs on the two versions (its output is `compare_r1_r2_output.txt`) and
`extract_hdiutil_log.py` extracts the `hdiutil` blocks of a guard log.

`audit/` and `guard/` hold the logs and results of record, from the runs on the FINAL versions of the two files. In
`audit/`: the hashes of the isolated copy's sources, the results of the damaged-evidence variants, the records they
concern and the codec output; `logs/` (one log per invocation, each with the script as it was used); `states/` (the
states of the isolated copy as diffs: the fixture states and the pristine one); `blocks/` (the final check blocks of
both verifiers, extracted, as inert `.sh.txt`); `full_runs/` (the start, output and exit records of the seven full
runs); `fixture_run/` (the stream and the transcript of the genuine fixture run, labelled as such in their names:
fixture output, not production evidence). In `guard/`: the summary and, per case mode (`cs/`, `ci/`), the log, the
results, the file-system record, the script as used and the `hdiutil` blocks. `first_version/` holds the first forms
of the scripts and their runs on the first versions, with the observation run. Not here: the working directories of
the runs (isolated copies, replicas, disk images, shims, derived and damaged folders); the scripts rebuild them.

## `orchestrator_checks/` — the session's own checks
- The preservation baseline: `baseline_out.txt`, `tracked.sha256` (the 7,332 tracked files at `06fc1f00`) and
  `archives_tracked.sha256` (the 6,653 tracked files of the 106 evidence and archive directories under `docs/`); of
  the list of the author's 1,514 untracked files only the digest and the line count (`untracked_list_digest.txt`),
  so that their paths do not enter a tracked file. The outputs of the session's state check at the launch, after
  each of Phases 1 to 4 and before the final placement (`check_…_output.txt`; its script is
  `process/check_script.sh.txt`, read-only; it re-hashes every file of the three lists).
- `thirteen_outputs_check.py` with its output: the thirteen outputs against the blobs committed at `06fc1f00` and
  against the working tree, the stream read by the session's own decoder, the placed files against the subagent's
  final versions. `my_stream_check.py` with its output: the session's separate reader of the stream, on the
  subagent's fixture run on the final versions and on the production folder.
- `production_run_writes_check.sh.txt` with its output: what the production run wrote in the repository, by
  modification time.
- `my_guard_spot.py` with two outputs: the session's guard sample (40 runs: the script of `06fc1f00` and the
  repaired one, both case modes, an empty and a digit-only `docs/`, five destinations), once with the subagent's
  first version as the repaired script and once with the placed verifier.
- `pathconf_probe_record.txt`: the session's probe before the first brief. `pathconf_key_check_output.txt`: the key
  that the guard passes to `pathconf` on this host, and the SDK's definition.
- `my_placed_diff_verify_parity.txt`, `my_placed_diff_KernelAudit.txt`: `git diff` of `06fc1f00` against the placed
  files. `no_eval_check.sh.txt` with its output: the session's search for `#eval` and `#reduce` (see below).
- `session_commands_check.py` with its output: the session's own Bash commands of this milestone by kind (`lean` or
  `lake` as a command word, the verifier started directly, its syntax checks of the verifier's versions, its guard
  sample, its disk-image commands, its writes into the repository). `copied_scripts_check.py` with its output: which
  of the session's scripts are byte-for-byte copies of the previous milestone's files of the same names, which are
  adapted from them (one, `stage_kie.py`, from `stage_nfa.py`) and which are new; some of the copies still name an
  earlier milestone in their first lines.

## `process/` — how the work went
- The session's files, in `process/` itself: the tools that extracted and composed the commission's record
  (`extract_commission.py`, `compose_verbatim.py`, `header_template_kie.md`); `messages_to_subagent.txt`, the
  messages that started the subagent and its phases before the placement, with the scripts that took them and their
  stamps from the session's record (`extract_sent.py`, `find_send_stamp.py`); `orchestrator_clock.txt`, a snapshot
  of the session's clock; `orchestrator_transcript_audits.txt`, the script audits of the subagent's record for the
  phases before the placement, with their scripts (`audit_phase.py`, `paths_touched.py`, `relative_paths.py`,
  `multi_call_messages.py`, `make_audits_file.sh.txt`, `make_audits_all.sh.txt`, `show_hits.py`,
  `bash_timeline.py`); `my_errors.py` and `my_commands.py`, which list the session's own error-flagged tool results
  and search its own commands; the baseline, check and staging scripts (`baseline_script.sh.txt`,
  `check_script.sh.txt`, `stage_kie.py`, `make_stage_inputs.sh.txt`) and the session's own check of the names in
  this README (`readme_names_check.py`); the session's readings of the report
  (`session_review_of_main_text_v1.txt`, `session_review_of_main_text_v2.txt`); its decisions on the subagent's
  readings (`session_decisions_on_readings.txt`); `commit_message.txt`. In `process/briefs/`: the briefs of the
  phases before the commit, with the session's lists of its own failures and, for Phase 3, the plan of its staging
  tree. In `process/session_text_versions/`: the earlier versions of this README and of the commit message, with the
  changes between the versions.
- The subagent's files, in `process/` itself: `readings_of_session_texts.txt` (which of the session's texts it read,
  how and when); its adversarial readings of this README and of the commit message and its checks of their later
  versions (`review_of_session_texts_….txt`, `check_of_session_texts_….txt`), with the scripts and outputs of its
  checks of the names and numbers in them; `failures_and_reruns.txt` (generated by its script
  `make_failures_and_reruns.py`, also here, from its logs: its failures, reruns and breaches, and its records of
  harness displays and of a context compaction); and `inventory.txt`, made after both staging trees were placed and
  placed last.
- `process/subagent/` (the subagent's): its logs, its check of the specifications, its record of departures from the
  briefs, the scripts that made the two versions of the two files with their outputs, both versions as inert text,
  their diffs, its state captures, the production run's start and exit lines, its tracked-file check after the run,
  its counts of the guard results by group (the report's section 2 cites them), a word count of the reproduction
  note, and its maps of the placement with their scripts and checks.
- `process/text_versions/` (the subagent's): the versions of the report with their word and character counts, the
  counting scripts, and the list and the diff of the changes between the versions.

## What was run, and what was written where
Run in this milestone by the subagent: before the first version, one observation run with the scripts of `06fc1f00`
(what that inventory prints for the fixtures); the kernel-identity controls on each version of the two files
(stage-level runs in an isolated copy; four full runs of the repaired entry point per version; the labelled damaged
copies of genuine output) and, on the final versions only, three full runs of the entry point of `06fc1f00`; the
guard controls in both case modes, once for each version of the two files, each time on a new disposable image (four
images in all; each time 669 verifier runs in the case-sensitive mode and 665 in the case-insensitive one, of the
script of `06fc1f00` and of the repaired one, with shims in place of `lean` and `lake`); the one production run. Run
by the session: its `pathconf` probe and its guard sample (above), and read-only checks. Every Lean input of the
controls is a tracked source, a version of the inventory script (kept in `process/subagent/`), text written inside
the control scripts (the fixtures and one inspection script) or a statement-check file that the verifier's own
generators write into the copy during a run (for the terminal-sliding stage
`scripts/plateau_terminal_sliding/TheoremStatements.lean`; in fixture states that hold the public fixture theorem
the generator prepared 37 signatures, one more than for the tracked sources). The session's search of the control
scripts and of the versions of the two files finds `#eval` and `#reduce` only in the control scripts' own statement
of the rule and in the verifier's scans for the two words (`orchestrator_checks/no_eval_check_output.txt`); that
search does not cover the generated statement-check files, which the isolated copies no longer hold in that form.
The verifier's final block scans the terminal-sliding one, with the stage's modules, for both words (lines 457 to
465 of the placed `scripts/verify_parity.sh`). The fixtures declare theorems, a definition and axioms (one fixture
metaprogram adds theorems through `addDecl`), and the inventory script inspects declarations. No exporter and no
nanoda ran.

Writes into the repository, by party: the session created the branch and placed the commission's record (one command
each); the subagent placed the two files, made the production run (which created this folder with its fourteen files
and rewrote six tracked statement files under `scripts/` with unchanged content; by the session's look afterwards no
file under `.lake/` has a modification time inside the run's window:
`orchestrator_checks/production_run_writes_check_output.txt`), placed the report and the other evidence files, and
made the commit. The controls wrote in the subagent's scratch folders and on its disposable disk images; the
session's probe and guard sample wrote in the session's scratch folder and on its own two images. By the session's
state checks no tracked file of the baseline other than the two changed ones differs from the baseline, all 6,653
tracked files of the earlier evidence and archive directories are unchanged, and the author's untracked files are
unchanged.

## What is not claimed, and what is unverified
No theorem was added and no Lean source under `TurmiteLean/` changed. The repairs concern the verifier's
terminal-sliding audit and its destination guard, nothing else. The guard's fallback (no answer from `pathconf`) and
its refusal when the case mode cannot be established were exercised only with a simulated interpreter, never on a
real volume; no host other than this one, and no file system other than the two APFS case modes, was tried. The
report's section 5 lists the known limits of both repairs. Unverified by anything in this folder: what each party
says of its own conduct rests on its own logs and, for the subagent, on the session's script audits of its record;
neither party's record is here. The report's list of the session's failures is the list that stood when the report
was frozen; the later ones are in the last list of `process/briefs/`.
