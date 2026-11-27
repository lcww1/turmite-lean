# Evidence — M2 plateau first single pass (Lean)

Branch `lean/m2-plateau-first-single-pass-2026-11-27`, from the baseline
`6abe849ab7f31281c243b54ba07cc4b7cec383d1`. Commission:
`docs/m2_plateau_first_single_pass_instruction_verbatim.md`. Report: `docs/m2_plateau_first_single_pass_report.md`.
This README was written by the orchestrating session (Claude Fable 5.2); it says what each file is and which party
made it. "The subagent" is the one Claude Opus 5.5 subagent that the session briefed for this milestone.

## Who did what

- **The author** commissioned the milestone by a typed message that names a file; the record above reproduces that
  file and gives the times.
- **The session** verified the starting point, created the branch and placed the record; fixed the 30 target
  statements and the two definitions before briefing the subagent (`orchestrator_checks/targets_fixed.lean.txt`);
  wrote the briefs (`process/briefs/`), including the texts of the verifier's new comment paragraph, build lines and
  audit block; audited the subagent's record by script after each of its phases that ended before the final
  placement (`process/orchestrator_transcript_audits.txt`) and checked the tree against hash lists taken before any work
  (`orchestrator_checks/check_*_output.txt`); read the four modules in full; ran its own conformance check
  (`orchestrator_checks/conform_orch_out.txt`) and the exporter and nanoda check (`nanoda/`, which has its own
  README); compared the nine inherited verifier outputs with `docs/m2_plateau_end_strip_evidence` itself; reviewed
  the report; and wrote this README, `nanoda/README.md` and the commit message.
- **The subagent** wrote the four modules under `TurmiteLean/Highways/PlateauFirstContact/` and their 13 helper
  lemmas; made the three files under `scripts/plateau_first_contact/` from the end-strip stage's files by scripted
  replacements; edited `scripts/verify_parity.sh` by one scripted edit, inserting the session's texts; rehearsed the
  verifier's refusals on a scratch replica; made the verifier's one run of record; made the identity checks and the
  correspondence table; wrote the report; and read the session's texts before they were placed. The commit that
  contains this file is made by the subagent on the session's go-ahead, from a list of explicit paths.

## What is in this folder

Written by the verifier in its run of record (2026-11-27 15:52:10–15:59:19 GMT by the subagent's clock):
- `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt`, `highways_theorem_statements.txt`,
  `highways_kernel_axiom_audit.txt`, `plateau_theorem_statements.txt`, `plateau_kernel_axiom_audit.txt`,
  `plateau_separation_theorem_statements.txt`, `plateau_separation_kernel_axiom_audit.txt` — the nine inherited
  outputs, byte-identical to the files of the same names in `docs/m2_plateau_end_strip_evidence`
  (`inclusion_check_output.txt`; the session's own comparison is in `process/orchestrator_clock.txt`, entry 9).
- `plateau_first_contact_theorem_statements.txt` (the elaborated statements of the 45 named declarations of the four
  modules) and `plateau_first_contact_kernel_axiom_audit.txt` (the kernel dependency audit, by defining module, of
  their 61 constants) — the two new outputs.

Placed by the subagent after the run:
- `verify_parity_output.txt` (the run's complete output, ending `verify_parity: PASS`), `verifier_runs.txt` and
  `make_verifier_runs.py`.
- `edit_verifier.py`, `edit_verifier_output.txt` — the scripted edit of the verifier and its diff.
- `make_first_contact_scripts.py`, `make_first_contact_scripts_out.txt`, `pretest_generator_parse.py`,
  `pretest_generator_parse_out.txt` — how the three files of `scripts/plateau_first_contact/` were made and tested.
- `first_contact_audit_dryrun.txt`, `first_contact_statements_dryrun.txt`, `dryrun_analysis.py`,
  `first_contact_dryrun_analysis.txt`, `dryrun_block_vi.py`, `dryrun_block_vi_output.txt` — the dry run of the new
  audit before the verifier was edited.
- `rehearse.py`, `refusal_rehearsal_log.txt` — the refusal rehearsal on a scratch replica.
- `inclusion_check.py`, `inclusion_check_output.txt` — the identity and inclusion checks.
- `print_definitions.lean.txt`, `print_definitions_out.txt` — the two definitions as Lean prints them.
- `theorem_correspondence.md`, `make_theorem_correspondence.py` — every target of the commission mapped to its
  declaration, with hypotheses, offset range and foundations; all 45 statements in full; the helpers; the inherited
  results.
- `failures_and_reruns.txt`, `make_failures_and_reruns.py` — failures, reruns, breaches and harness displays up to
  the end of the second phase, by party; `process/failures_and_reruns_addendum.txt` continues it.
- `phase1/` — the subagent's first phase: build outputs, its conformance file and output, its inventory by defining
  module, its scans and its scripts; `phase1/sources.txt` says which scratch file each one is.

Placed from the session's staging tree (`process/stage_fsp.py` built it; the manifest's hashes were checked before
and after placement):
- `README.md` — this file.
- `orchestrator_checks/` — the fixed statements and the output of their elaboration against the baseline; the
  generator of the session's conformance file, that file and its output; the outputs of the session's state check
  after each phase and before the final placement.
- `nanoda/` — the session's exporter and nanoda check, with its own README, scripts, step outputs, logs,
  configurations, manifests and coverage lists. The export itself and the control fixtures are not kept; their
  hashes are.
- `process/` — the commit message; a snapshot of the session's clock log; the briefs and the session's lists of its
  own failures as given to the subagent; the messages that started each phase; the baseline and check scripts and
  the baseline script's output; the scripts of the session's transcript audits and their outputs; the scripts that
  found the issuing message and composed the record, with the header template; the first versions of the texts that
  were changed after a reading, and the lists of changes.

Added by the subagent after that placement: its readings of the session's texts
(`process/review_of_session_texts_*.txt`), `process/failures_and_reruns_addendum.txt` with its generator, snapshots of
its three logs (`process/subagent_clock.txt`, `process/subagent_conduct.txt`, `process/subagent_failures.txt`), and
last `evidence_inventory.txt`, which lists every other file of this folder with its size and hash.

## Newly run, and inherited

Newly run in this milestone: the builds of the four modules; the verifier's run of record, which recompiles the
whole library; the session's conformance check; the session's exporter and nanoda check, which builds 179 modules
afresh in an isolated snapshot. The session's check is not independent of the work: the same session fixed the
statements and directed it.

Inherited, not rerun: the evidence folders of the earlier milestones, which the verifier protects and nobody
changed (the session's hash lists cover every tracked file in them), and the reviews of the earlier milestones that
the repository's reports record. Of the earlier evidence the parties opened, as far as the session knows from its own
record and from its script audits of the subagent's record: the nine output files compared above and eight model
scripts in `docs/m2_plateau_end_strip_evidence` (the subagent); and the committed manifests of
`docs/m6_nanoda_audit_record_evidence`, against which the nanoda check pins its tools (the session). Hashing scripts
— the session's baseline and check scripts, the verifier's own preservation check, the rehearsal's digest of its
scratch replica — read the bytes of tracked files without displaying them.

## What the Lean results do not show

Every theorem of this milestone about a pair of returns is conditional on a collision of two odd returns of the
blank start. None shows that a collision exists or that none does. Determination on R remains open. The report says
what is deferred.
