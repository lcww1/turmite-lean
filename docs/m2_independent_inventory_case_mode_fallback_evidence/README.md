# Evidence — M2: independent kernel inventory and the case-mode fallback

Milestone of 2026-11-29 on the branch `lean/m2-independent-inventory-case-mode-fallback-2026-11-29`, from
`ccf81af043c113bb6f9881f75bd38122aead6e2c`. The commission is recorded verbatim, under a header by the session, in
`docs/m2_independent_inventory_case_mode_fallback_instruction_verbatim.md`; this milestone's report is
`docs/m2_independent_inventory_case_mode_fallback_report.md`. One tracked file of the baseline changes, the verifier
`scripts/verify_parity.sh` (77 lines added, 38 removed), and one file is new beside the audit script whose two output
files it checks: `scripts/plateau_terminal_sliding/KernelReference.lean` (368 lines), the verifier-only driver of the
independent inventory. `scripts/plateau_terminal_sliding/KernelAudit.lean` is unchanged. The other paths of the commit
are new: the commission's record, the report and this folder. The commit's hash and its tree diff against `ccf81af0`
are reported in the session's final hand-back; they cannot be recorded in the commit itself.

This README was written by the orchestrating session (Claude Fable 5.2). It says what the files and folders here are
and which party made them: file by file for the top level, by folder below it; `process/inventory.txt` lists every
file of this folder except itself, with its sha256 and size. "The subagent" is the one Claude Opus 5.5 subagent that
the session briefed for this milestone. No file here ends in `.lean`, `.olean`, `.ilean` or `.ndjson`: the fixtures
and the two faulty producers are Lean text inside the control scripts and, as applied to the isolated copy, in the
state diffs of `regression/audit/states/`, and the versions of the verifier and of the driver are kept as `.sh.txt`
and `.lean.txt`.

## Who did what
- **The session** checked the starting point, took the preservation baseline, created the branch and placed the
  commission's record. It wrote the two repair specifications (R: a separate verifier-only Lean driver that derives,
  in memory, the stream and the transcript that the live environment requires and compares the two delivered files
  with them, under the label V7; F: a lookup with three outcomes, the fallback's three looks at one entry, and the
  refusal of a fold-equal spelling when a lookup of the pair itself fails), the list of control cases (the subagent
  added the driver's variants E1 to E15, as the first brief asked) and the briefs. After each phase before the commit
  it audited the subagent's record by script, ran its read-only state check and read what the phase had produced: the
  diffs and the driver in full, the subagent's checks of the specifications, the control summaries, the report. Its
  own fault sample of the guard showed a flaw of its first specification (a failed lookup of the pair was refused with
  the unknown-mode reason); it then specified the second versions (the changes G1, G2, V1, D1 and D2 of
  `process/briefs/brief_phase2.md`: G1 after its sample, G2 its own relabelling, V1 and D2 from the subagent's
  findings R-1 and R-10, D1 from the subagent's note on a word) and asked for every control again. It decided that
  nothing be placed before it had read the second versions, that the guard's earlier predicates stay unrepaired
  (outside the commission's section 4) and that the option of the subagent's finding G-2 not be taken. Its own checks
  of the result are in `orchestrator_checks/`. It wrote this README and the commit message. By the session's count of
  its own commands (`orchestrator_checks/session_commands_check_output.txt`) none has `lean` or `lake` as a command
  word and none starts the verifier directly: a version of the verifier's script ran for the session only inside its
  fault sample, in replicas on its two disk images, with shims in place of `lean`, `lake` and `python3`; and the final
  check block of the verifier as committed at `ccf81af0` (Python that only reads) ran inside its reader of the
  labelled copies, with the repository as its working directory.
- **The subagent** checked the two specifications, and later the changes of the second versions, before writing (it
  classed no finding unsound), wrote the driver (its three helpers copied from the audit script, as specification R
  asks) and every changed line of the verifier (two versions of each), and the control scripts, adapting the previous
  milestone's where they existed; it ran the controls on each version (the second faulty producer and the cases E16,
  N6 and N7 on the final versions only), placed the two files (one `cp` each) and made the ONE production run, made
  the after-run checks, wrote the report and the reproduction note, read the session's texts adversarially, placed the
  report and the other files of this folder (all but the fourteen that the run wrote), and made the one commit (one
  `git add` of an explicit path list, one `git commit`) on the session's go-ahead.
- **Tools.** The fourteen files that the production run wrote are output of the verifier, Lean and Lake;
  `verify_parity_output.txt` is that run's standard output and error as the run's command line (written by the
  session, run by the subagent) captured them.

## Top level
- The fourteen outputs of the one production run: `toolchain.txt`, the six pairs `…kernel_axiom_audit.txt` /
  `…theorem_statements.txt`, and `plateau_terminal_sliding_kernel_identities.txt`. The run itself created this
  directory. Each of the fourteen is byte-identical to its namesake in
  `docs/m2_kernel_identities_empty_directory_guard_evidence/` as committed at `ccf81af0` (the subagent's comparison:
  `after_run_checks_output.txt`; the session's: `orchestrator_checks/fourteen_outputs_check_output.txt`).
- `verify_parity_output.txt` — the captured output of that run (it ends `verify_parity: PASS`; the driver's line,
  "Independent kernel inventory: 96 plateau terminal-sliding declarations; …", stands in it once).
- `verifier_diff.txt` — the verifier of `ccf81af0` against the final version, which the placed file equals byte for
  byte; `kernelreference_new_file_diff.txt` — the final driver as a diff against nothing (both the subagent's, made
  before the placement).
- `after_run_checks.py`, `after_run_checks_output.txt` — the subagent's read-only checks after the run, in their
  second form (the first form, one of whose own checks was wrong, is kept with its output in
  `process/subagent/scripts_and_checks/` as `after_run_checks_first.py` and `after_run_checks_output_first_run.txt`).
- `README.md` — this file (the session).

## `regression/` — the controls and the reproduction note (the subagent's)
`README_regression.md` says what each script runs, what it needs and how to rerun it, which controls exercise the
verifier's ENTRY POINT and which the production comparison DIRECTLY, and which results are SIMULATED.
`iif_audit_r2.py` holds the controls of the independent inventory: it builds an isolated copy of the sources and
writes genuine Lean fixtures into it (those of the previous milestone: names that hold a line feed, U+2028 and a raw
guillemet, three pairs of different names that print alike, a numeric against a string component, a forbidden
dependency, a target-module axiom and a missing target), two LABELLED FAULTY producers (the audit script with one
record left out of both files, or with one identity changed by a byte) and labelled derived copies of genuine
evidence. `iif_guard_r2.py` holds the guard's controls; each invocation makes one disposable APFS disk image of the
case mode it is given, and its fault scenarios put first on PATH a `python3` shim that makes the native query
unavailable (except in the scenarios N6 and N7) and injects the named lookup or listing fault (every such result is
SIMULATED). The other scripts make the summaries, decode the records that the labelled copies concern and compare the
two control rounds.

`audit/` and `guard/` hold the logs and results of record, from the runs on the FINAL versions of the two files. In
`audit/`: the summary of the controls, the records that the labelled copies concern and the comparison of the driver's
outputs between the two rounds; `console/` (what the invocations printed); `logs/` (one log per invocation of record);
`driver_runs/` (the standard output of each of the 74 stage-level driver runs of record: 70 V7 diagnostics in full and
4 agreement lines; the driver's lines in the full runs are in `full_runs/`); `full_runs/` (the output and error of the
eight full runs of an entry point); `results/`; `states/` (19 diffs of the isolated copy against its pristine form,
one per state used: the fixture states, the faulty-producer states and the states with only the version under test in
place); `fixture_run/` (the stream and the transcript of the genuine fixture run, labelled as such in their names:
fixture output, not production evidence). In `guard/`: the summary, the comparison with the first round and, per case
mode (`cs/`, `ci/`), the log (it holds every `hdiutil` call), the results and the file-system record. `first_version/`
holds the first forms of the scripts and their runs on the first versions. Not here: the working directories of the
runs (isolated copies, replicas, disk images, shims, the labelled mutated and damaged copies themselves) and the
development runs; the scripts rebuild what they need.

## `orchestrator_checks/` — the session's own checks
- The preservation baseline: `baseline_out.txt`, `tracked.sha256` (the 7,682 tracked files at `ccf81af0`) and
  `archives_tracked.sha256` (the 7,001 tracked files of the 107 evidence and archive directories under `docs/`); of
  the list of the author's 1,514 untracked files only the digest and the line count (`untracked_list_digest.txt`), so
  that their paths do not enter a tracked file. The outputs of the session's state check at the launch, after each of
  Phases 1 to 6 and before the final placement (`check_…_output.txt`; its script is `process/check_script.sh.txt`,
  read-only; it re-hashes every file of the three lists).
- `fourteen_outputs_check.py` with its output: the fourteen outputs against the blobs committed at `ccf81af0` and
  against the working tree, the stream read by the session's own decoder, the placed verifier and driver against the
  subagent's final versions, the captured output against the previous milestone's.
  `production_run_writes_check.sh.txt` with its output: what the production run wrote in the repository, by
  modification time. `my_placed_diff_verify_parity.txt`: `git diff` of `ccf81af0` against the placed verifier.
- `my_verifier_diff_v1.txt`, `my_verifier_diff_v1_to_v2.txt`, `my_driver_diff_v1_to_v2.txt`: the session's own diffs
  of the subagent's versions.
- `my_mutants_check.py` with two outputs (the first and the second control round): the session's own reader of the
  stream on the subagent's labelled copies, and its own extraction of the final check block of `ccf81af0` run on the
  production-environment copies.
- `my_fault_spot.py` with two outputs and `my_fault_spot_v2.py` with four: the session's fault sample of the guard
  (every fault SIMULATED by the session's own `python3` shim; the script of `ccf81af0` against the subagent's first
  version, against its second version, and against the placed verifier; each on a case-sensitive and on a
  case-insensitive APFS image).
- `collectaxioms_source_note.txt`: what the session read in `Lean/Util/CollectAxioms.lean` of the pinned toolchain.
- `no_eval_check.sh.txt` with its output: the session's search for `#eval` and `#reduce` (see below).
  `session_commands_check.py` with its output: the session's own Bash commands of this milestone by kind.
  `copied_scripts_check.py` with its output: which of the session's scripts are byte-for-byte copies of the previous
  milestone's files, which are adapted from them and which are new; some of the copies still name an earlier milestone
  in their first lines.

## `process/` — how the work went
- The session's files, in `process/` itself: the tools that extracted and composed the commission's record
  (`extract_commission.py`, `compose_verbatim.py`, `header_template_iif.md`); `messages_to_subagent.txt`, the messages
  that started the subagent and its phases before the placement, with the scripts that took them and their stamps from
  the session's record (`extract_sent.py`, `find_send_stamp.py`); `orchestrator_clock.txt`, a snapshot of the
  session's clock; `orchestrator_transcript_audits.txt`, the script audits of the subagent's record for the phases
  before the placement, with their scripts (`audit_phase.py`, `paths_touched.py`, `relative_paths.py`,
  `multi_call_messages.py`, `make_audits_file.sh.txt`, `make_audits_all.sh.txt`, `show_hits.py`, `find_hits.py`,
  `bash_timeline.py`); `my_errors.py` and `my_commands.py`, which list the session's own error-flagged tool results
  and search its own commands; the baseline, check and staging scripts (`baseline_script.sh.txt`,
  `check_script.sh.txt`, `stage_iif.py`, `make_stage_inputs.sh.txt`) and the session's own check of the names in this
  README (`readme_names_check.py`); the session's readings of the report (`session_review_of_main_text_….txt`, named
  after the draft that each one read); its decisions on the subagent's readings (`session_decisions_on_readings.txt`);
  `commit_message.txt`. In `process/briefs/`: the briefs of the phases before the commit, with the session's lists of
  its own failures and, for Phase 4, the session's figures for the report. In `process/session_text_versions/`: the
  earlier versions of this README and of the commit message, with the changes between the versions.
- The subagent's files, in `process/` itself: its adversarial readings of this README and of the commit message and
  its checks of their later versions, with the scripts and outputs of its checks of the names and numbers in them;
  `failures_and_reruns.txt` with its generator (from the subagent's logs: its failures, reruns and breaches, and its
  records of harness displays and of its context compactions); and `inventory.txt`, made after both staging trees were
  placed and placed last.
- `process/subagent/` (the subagent's): its checks of the specifications (`spec_check….txt`), its record of departures
  from the briefs, the two scripts that made the versions of the two files with their outputs (`make_repaired_v1.py`,
  `make_repaired_v2.py`), and its maps of the placement; `handbacks/` (its reports to the session at the end of each
  phase before the placement); `logs/` (its clock, conduct, failure and step logs, per phase, those of the placement
  phase as snapshots taken at the placement); `scripts_and_checks/` (the changes of the control scripts between the
  rounds, its checks of the driver's text and of the driver runs, the first form of the after-run checks with its
  output, the scripts that made and checked its maps, with the outputs of the checks, and its checks of the report's
  versions); `state/` (its state captures); `versions/` (both versions of the verifier and of the driver as inert
  text, with their diffs).
- `process/text_versions/` (the subagent's): the versions of the report with their counts of record, the diffs between
  them, the records of the changes made for the session's readings, and the counting scripts.

## What was run, and what was written where
Every Lean, Lake and verifier run of the subagent was inside its isolated copies, replicas and disposable images,
except the one production run (its read-only checks read the repository). What it ran: development runs of the
driver's drafts and of the control scripts (not of record, not here); the controls of the independent inventory on
each version, the second faulty producer and the variant E16 on the final versions only (stage-level runs of the
producer's line, the driver's line and the two final check blocks on genuine and on labelled copies of evidence; six
full runs of an entry point on the first versions, eight on the final ones, two of the eight and one of the six being
runs of the entry point of `ccf81af0` on a faulty-producer state); the guard controls in both case modes, once for
each version, each time on a new disposable image (four images in all; 750 and 762 verifier runs in the case-sensitive
mode, 746 and 758 in the case-insensitive one, of the script of `ccf81af0` and of the repaired one, with shims in
place of `lean` and `lake`; the scenarios N6 and N7 in the second round only); the one production run. Run by the
session: its fault sample (three times, on its own two images, which it had made in the previous milestone), its
reader of the labelled copies (twice) and read-only checks. Every Lean input of the controls is a tracked source, the
audit script, a version of the driver (kept in `process/subagent/versions/`), text written inside the control scripts
(the fixtures, the two faulty producers and one inspection script) or a statement-check file that the verifier's own
generators write into the copy during a run. The session's search of the control scripts and of the versions of the
verifier and of the driver finds `#eval` and `#reduce` only in the control scripts' own statement of the rule, in
checks that the driver passes the verifier's scan, and in the verifier's scans for the two words
(`orchestrator_checks/no_eval_check_output.txt`). The fixtures' text is covered through the control scripts that hold
it, and the verifier's own scan covered the fixture's module in the full runs on the good fixture (8 files); the
statement-check files generated in the runs are not covered by the session's search, and the isolated copies no longer
hold them. The verifier's final block scans the terminal-sliding statement-check file, the stage's modules, the audit
script and the driver for both words. The fixtures declare theorems, a definition and axioms (one fixture metaprogram
adds theorems through `addDecl`); the audit script, the driver and the inspection script inspect declarations. No
exporter and no nanoda ran.

Writes into the repository, by party: the session created the branch and placed the commission's record (one command
each); the subagent placed the two files, made the production run (which created this folder with its fourteen files
and rewrote six tracked statement files under `scripts/` with unchanged content; by the session's look afterwards no
file under `.lake/` has a modification time inside the run's window:
`orchestrator_checks/production_run_writes_check_output.txt`), placed the report and the other evidence files, and
made the commit. The controls wrote in the subagent's scratch folders and on its disposable disk images; the session's
fault sample wrote on the session's own two images and in its scratch folder. By the session's state checks no tracked
file of the baseline other than the verifier differs from the baseline, all 7,001 tracked files of the earlier
evidence and archive directories are unchanged, and the author's untracked files are unchanged.

## What is not claimed, and what is unverified
No theorem was added and no Lean source under `TurmiteLean/` changed. The repairs concern the verifier's
terminal-sliding audit and its destination guard, nothing else. The inventory is independent in its inputs, not in its
implementation: it runs on the same toolchain and the same built modules as the audit script, and `collectAxioms`
returns, for an imported constant, the list that Lean stored in the built module where one is stored; which of the
terminal-sliding constants have a stored list was not established. Every lookup fault of the guard's controls and of
the session's sample was SIMULATED by a replaced `python3`; no real EIO or EACCES was observed, and no host other than
this one, and no file system other than the two APFS case modes, was tried. The session did not run the driver: what
it prints rests on the subagent's runs and on the session's reading of its text and of the run outputs. The report's
section 5 lists the known limits of both repairs. Unverified by anything in this folder: what each party says of its
own conduct rests on its own logs and, for the subagent, on the session's script audits of its record; neither party's
transcript is here. The report quotes the session's failures, items 0 to 10, from
`process/briefs/my_failures_to_phase5.txt`, the list that stood when the report's third version was frozen (the fourth
changed two sentences of its section 1 only); the later items are in `process/briefs/my_failures_to_phase7.txt`, the
session's last list before the commit, and what followed that list is in the session's final hand-back only.
