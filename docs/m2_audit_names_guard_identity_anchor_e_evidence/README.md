# Evidence — M2: audit-name validation, guard identity and the anchor E correction

Milestone of 2026-11-28 on the branch `lean/m2-audit-names-guard-identity-anchor-e-2026-11-28`, from
`6a1e91bf344d31377b2092c60f1bfd6af513984b`. The commission is recorded verbatim in
`docs/m2_audit_names_guard_identity_anchor_e_instruction_verbatim.md`; this milestone's report is
`docs/m2_audit_names_guard_identity_anchor_e_report.md`. Two tracked files of the baseline change:
`scripts/verify_parity.sh` and three lines (129, 137, 139: the affected prose of B5 and B7) of
`docs/m2_verifier_repair_terminal_contact_report.md`. The previous milestone's evidence folder
(`docs/m2_verifier_repair_terminal_contact_evidence/`) is unchanged; its scripts, logs, manifests, hashes and its
snapshots of that report describe commit `6a1e91bf`.

This README was written by the orchestrating session (Claude Fable 5.2); it says what the files and folders here are
and which party made them (file by file for the top level and for `process/` itself; by folder below them;
`evidence_inventory.txt` lists every other file with its sha256 and size). "The subagent" is the one Claude Opus 5.5
subagent that the session briefed for this milestone (not the subagent of the previous milestone). No file here ends
in `.lean`, `.olean`, `.ilean` or `.ndjson`; Lean text (fixtures, statement lines, quotations) appears only inside
scripts and in files ending `.txt`, `.diff` or `.md`.

## Who did what
- **The session** checked the starting point, took the preservation baseline, created the branch, placed the
  commission's record, fixed the two repair specifications (N for the record names, I for the reservations and
  file-system identity) and the control cases, wrote the briefs, wrote the replacement text for B5 and B7 (three
  versions: proposed, final, final second version), decided on the subagent's findings, audited the subagent's record
  by script after each phase up to the placement, read its diff of the verifier and its findings in full, and this
  milestone's report (the first two versions in full, the third by its complete diff against the second), compared the
  thirteen outputs and the placed verifier itself (read-only), and wrote this README and the commit message. The
  session ran no Lean, Lake or verifier command in this milestone; before the brief it created, attached and detached
  one small case-sensitive disk image in its own scratch folder, to learn whether that was possible.
- **The subagent** wrote the changed lines of the verifier (two versions; the second differs from the first by one
  line), adapted two of the previous milestone's control scripts and wrote three new ones, ran the observation run,
  the guard controls twice (on each version) in both file-system modes, and the name controls twice (on each version),
  each with two full runs of the repaired entry point in an isolated copy, placed the verifier by one command and made
  the ONE production run, made the after-run checks, read the session's B5/B7 text three times before it was applied,
  applied it to a copy by its script and placed the result by one command, wrote this milestone's report and placed
  it, read the session's texts adversarially, placed the evidence files of both staging trees, and made the one commit
  (one `git add` of an explicit path list, one `git commit`) on the session's go-ahead.
- **Tools.** The thirteen verifier outputs are what the verifier and Lean wrote in the production run;
  `verify_parity_output.txt` is that run's standard output and error as the subagent's redirection captured them.

## Top level
- The thirteen outputs of the one production run (`toolchain.txt` and the six pairs of `…kernel_axiom_audit.txt` /
  `…theorem_statements.txt`), written by the repaired `scripts/verify_parity.sh` into this directory, which the run
  itself created. Each is byte-identical to its namesake in `docs/m2_verifier_repair_terminal_contact_evidence/` (the
  subagent's comparison: `after_run_checks_output.txt`; the session's own:
  `orchestrator_checks/thirteen_outputs_check_output.txt`).
- `verify_parity_output.txt` — the captured output of that run (ends `verify_parity: PASS`).
- `verifier_diff.txt` — the verifier of `6a1e91bf` against the repaired one (the subagent's file).
- `after_run_checks.py`, `after_run_checks_output.txt` — the subagent's read-only checks after the run.
- `README.md` — this file (the session). `evidence_inventory.txt` — every other file of this folder and its subfolders
  with sha256 and size, made by the subagent's script after both staging trees were placed and placed last, by one
  `install`.

## `regression/` — the controls and the reproduction note (the subagent's)
- `README_regression.md` is the short reproduction note: what each script runs, what it needs and how to rerun it. Two
  scripts are adaptations of the previous milestone's controls: `guard_controls_nfa.py` (a replica of stand-in
  archives with shimmed `lean`/`lake`, every case against the script of `6a1e91bf` and the script under test) and
  `audit_controls_nfa.py` (an isolated copy of the sources with its fixtures, among them `«review anchor»`,
  `PaperReview.ordinaryName`, an imported declaration named in the stage's namespace and a forbidden dependency).
  Three are new: `cs_mode_nfa.py` (the same guard matrix on a disposable case-sensitive APFS disk image that it
  creates, attaches and detaches), `compare_modes_nfa.py` and `compare_runs_v1_v2_nfa.py`.
- `guard_ci/` and `guard_cs/` hold the logs of record of the guard controls on the FINAL script in the two file-system
  modes: the file system as recorded and the lookup observation (`filesystem.txt`), the log, the results file, the
  cases whose outcome or standard error differs between the verifier of `6a1e91bf` and the final one, and for the
  image the `hdiutil` log. `audit/` holds the log of record of the name controls and the fixture states as diffs.
  `compare_modes.txt` shows that both modes ran the same cases; `compare_runs_v1_v2.txt` compares the runs on the two
  versions of the script.
- `first_version/` holds the same for the runs on the subagent's first version of the script (Phase 1), with the
  observation run that preceded the name pattern.
- Not here: the working directories of the runs (replicas, isolated copies, the disk images, shims, derived
  folders, console captures); the scripts rebuild them.

## `report_edit/` — the correction of B5 and B7
The subagent's readings of the session's text (`review_of_proposed_B5_B7.txt`, `review_of_final_B5_B7.txt` and its
check of the second version), its citation checker for the passages with its output, the script that applied the four
replacements with its output, a unified diff of the previous report before and after, and the citation check of the
whole edited report (its second version; the first, which printed an inexact offset for the commission's lines, is in
`process/subagent/`). The session's three versions of the text are in `process/`.

## `orchestrator_checks/` — the session's own checks
- The preservation baseline: `baseline_out.txt`, `tracked.sha256` (the 7,114 tracked files at the baseline) and
  `archives_tracked.sha256` (the 6,437 tracked files of the 105 directories under `docs/`); of the list of the
  author's 1,514 untracked files only the digest and the line count (`untracked_list_digest.txt`), so that their paths
  do not enter a tracked file. The outputs of the session's state check (its script is `process/check_script.sh.txt`,
  read-only; it re-hashes every file of the three lists) at the launch, after each phase and before the final
  placement.
- `thirteen_outputs_check.py` with its output; `my_diff_v1.txt`, the session's own diff of the verifier of `6a1e91bf`
  against the subagent's first version; `expected_report_after_edit_v2.md.sha256`, the hash that the session computed
  for the edited report before the subagent applied the edit; the session's citation check of the edited report with
  its script; `production_run_writes_check.sh.txt` with its output (what the production run wrote in the repository,
  by modification time); `copied_scripts_check.py` with its output (which of the session's scripts are copies of the
  previous milestone's).

## `process/` — how the work went
- The session's files, in `process/` itself: the tools that extracted and composed the commission's record; the
  messages that started the subagent and its phases up to the first part of Phase 5, which stopped before any
  placement (the message that resumed the placement was sent after this tree was built; it points to its brief and
  repeats its main rules), with the script that extracted them from the session's record (`extract_sent.py`); a
  snapshot of the session's clock; the script audits of the subagent's record and their scripts; the script that lists
  the session's own error-flagged tool results (`my_errors.py`); the baseline, check and staging scripts; the three
  versions of the B5/B7 text (`proposed_B5_B7.md`, `final_B5_B7.md`, `final_B5_B7_v2.md`); the session's two readings
  of this milestone's report; its decisions on the subagent's readings (`session_decisions_on_readings.txt`); the
  scripts that built the second and third versions of its two texts and the fourth version of this README;
  `commit_message.txt`. Ten of the session's scripts in `process/` are byte-for-byte copies of the files of the same
  names in the previous milestone's `process/` folder (`orchestrator_checks/copied_scripts_check_output.txt` lists
  them); of these, `extract_commission.py`, `compose_verbatim.py` and `baseline_script.sh.txt` still carry the name of
  the plateau terminal-sliding milestone in their headers, and `extract_sent.py` that of the previous milestone. In
  `process/briefs/`: the briefs of Phases 1 to 5 (the fifth, the placement, has two: its first part stopped at the
  subagent's check of the third versions of the session's texts, before anything was placed) with the session's lists
  of its own failures; the brief for the commit is written after the placement and is not here. In
  `process/session_text_versions/`: the three earlier versions of this README and the two earlier versions of the
  commit message, with the lists of changes.
- The subagent's files, in `process/` itself: its two readings of the session's texts
  (`review_of_session_texts_pass1.txt`, `review_of_session_texts_pass2.txt`), its check of their third versions
  (`check_of_session_texts_v3.txt`), which stopped the placement, its check of this README's fourth version
  (`check_of_session_texts_v4.txt`) and `failures_and_reruns.txt` — generated at the end by its script (second
  version): the subagent's part from its two logs (its failures, reruns and breaches, and its records of harness
  displays and context compactions), then the session's last list of its own failures, appended verbatim — with both
  versions of that script.
- `process/subagent/` (the subagent's): its logs, `spec_check.txt`, the scripts that made the two versions of the
  verifier with their outputs, both versions as inert text, their diffs, its state captures, its final map of the
  placement.
- `process/text_versions/` (the subagent's): the versions of this milestone's report with their checks.

## What was run here, and what is earlier evidence
Run in this milestone, all by the subagent: one observation run (the stage build, the inventory, the statement
generator and the statement check in an isolated copy); the guard controls twice in each of the two file-system modes;
the name controls twice, each with two full runs of the repaired entry point in an isolated copy; the one production
run. Writes into the repository, by party: the session created the branch and placed the commission's record (one
command each); the subagent placed the verifier, made the production run (which created the evidence folder with the
thirteen outputs and rewrote six tracked statement files under `scripts/` with unchanged content; by the session's
look afterwards no file under `.lake/` has a modification time inside the run's window:
`orchestrator_checks/production_run_writes_check_output.txt`), placed the edited report, this milestone's report and
the evidence files, and made the commit. The observation run and the controls wrote in the subagent's scratch folders
and on the disposable disk image; the session's probe (see above) wrote in its scratch folder. By the session's state
checks (`orchestrator_checks/`: after each phase and before the final placement) no tracked file of the baseline other
than `scripts/verify_parity.sh` and the previous report differs from the baseline, and the author's untracked files
are unchanged; its script audits of the subagent's record (`process/`: after each phase up to the placement) count the
subagent's repository-writing commands. No exporter and no nanoda ran. Every check that the commission asks for was
run; none had to be left out. Earlier evidence, not rerun: the evidence folders of the earlier milestones under
`docs/` (unchanged at every state check of the session).

## What is not claimed
No theorem was added and no Lean source changed. The corrected passages of B5 and B7 are a paper argument, not
kernel-checked; the previous report's verdict stays inconclusive for ρ = 3, ρ = 4 and ρ ≥ 5. Whether a collision
exists, and determination on R, remain open.
