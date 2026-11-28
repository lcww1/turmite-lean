# Evidence — M2 shifted records and finite terminal sliding (Lean)

Branch `lean/m2-plateau-terminal-sliding-2026-11-27`, from the baseline
`c2d8f0d7cb95b2e4f13a6a9f6d840421939e3492`. Commission:
`docs/m2_plateau_terminal_sliding_instruction_verbatim.md`. Report: `docs/m2_plateau_terminal_sliding_report.md`.
This README was written by the orchestrating session (Claude Fable 5.2); it says what the files and folders here are
and which party made them (file by file for the folder's top level and `phase1/`; `nanoda/README.md` for `nanoda/`;
`evidence_inventory.txt` lists every file). "The subagent" is the one Claude Opus 5.5 subagent that the session
briefed for this milestone.

## Who did what

- **The author** commissioned the milestone by pasting the commission's text into the chat; the record above
  reproduces that text and gives the times.
- **The session** verified the baseline, created the branch and placed the record; fixed the 28 target statements
  before briefing the subagent (`orchestrator_checks/targets_fixed.lean.txt`; it fixed no definition); wrote the
  briefs (`process/briefs/`), including the texts of the verifier's new comment sentence, build lines and audit block
  (the block's name pattern was filled in by the subagent's edit script, by the brief's rule) and the replacement text
  of one passage of the module docstring of `ShiftedData.lean`; audited the subagent's record by script after each of
  its phases that ended before the final placement (`process/orchestrator_transcript_audits.txt`) and checked the tree
  against hash lists taken before any work (`orchestrator_checks/check_*_output.txt`); read the four modules in full;
  ran its own conformance check (`orchestrator_checks/conform_orch_out.txt`) and the exporter and nanoda check
  (`nanoda/`, which has its own README); compared the eleven inherited verifier outputs with
  `docs/m2_plateau_first_single_pass_evidence` itself; reviewed the report; and wrote this README, `nanoda/README.md`
  and the commit message.
- **The subagent** wrote the four modules under `TurmiteLean/Highways/PlateauTerminalSliding/` — every proof, the
  eight helper lemmas and the docstrings, one passage of which it replaced by the session's text; made
  `KernelAudit.lean` and the statement generator under `scripts/plateau_terminal_sliding/` from the first-contact
  stage's files by counted scripted replacements, and generated `TheoremStatements.lean` with the new generator;
  edited `scripts/verify_parity.sh` by one scripted edit, inserting the session's texts; rehearsed the verifier's
  refusals on a scratch replica; made the verifier's one run of record; ran its conformance checks, its inventory
  and scans, the dry runs of the new audit and its baseline hash check; made the identity checks and the
  correspondence table; wrote the report; and read the session's texts before they were placed. The commit that
  contains this file is made by the subagent on the session's go-ahead, from a list of explicit paths.
- **Tools.** The thirteen verifier outputs are what the verifier and Lean wrote; the build and compile outputs in
  `phase1/build_outputs.txt` are what Lake and Lean printed, quoted in full under the subagent's header and headings;
  the nanoda logs hold what Lean, the exporter and nanoda printed, beside run records written by the session's driver
  and the figures of `/usr/bin/time`. The sections below say which party ran each tool.

## What is in this folder

Written by the verifier in its run of record (2026-11-27 23:48:28–23:55:50 GMT by the subagent's clock):
- `toolchain.txt`, `theorem_statements.txt`, `kernel_axiom_audit.txt`, `highways_theorem_statements.txt`,
  `highways_kernel_axiom_audit.txt`, `plateau_theorem_statements.txt`, `plateau_kernel_axiom_audit.txt`,
  `plateau_separation_theorem_statements.txt`, `plateau_separation_kernel_axiom_audit.txt`,
  `plateau_first_contact_theorem_statements.txt`, `plateau_first_contact_kernel_axiom_audit.txt` — the eleven
  inherited outputs, byte-identical to the files of the same names in `docs/m2_plateau_first_single_pass_evidence`
  (`inclusion_check_output.txt`; the session's own comparison, made at 00:05:16 GMT on 2026-11-28, is in
  `process/orchestrator_clock.txt`, entry 7).
- `plateau_terminal_sliding_theorem_statements.txt` (the elaborated statements of the 36 named declarations of the
  four modules) and `plateau_terminal_sliding_kernel_axiom_audit.txt` (the kernel dependency audit, by defining
  module, of their 96 constants) — the two new outputs.

Placed by the subagent after the run:
- `verify_parity_output.txt` (the run's complete output, ending `verify_parity: PASS`) and `verifier_runs.txt`.
- `edit_verifier.py`, `edit_verifier_output.txt` — the scripted edit of the verifier and its diff.
- `terminal_sliding_audit_dryrun.txt`, `terminal_sliding_statements_dryrun.txt`, `dryrun_block_vi.py`,
  `dryrun_block_vi_output.txt` — the dry runs of the new audit: its outputs before the verifier was edited, and its
  checking block on the edited text before that was placed.
- `rehearse.py`, `refusal_rehearsal_log.txt` — the refusal rehearsal on a scratch replica.
- `inclusion_check.py`, `inclusion_check_output.txt` — the identity and inclusion checks.
- `theorem_correspondence.md`, `make_theorem_correspondence.py` — every target of the commission mapped to its
  declaration, with hypotheses, witness, offset range and foundations; all 36 statements in full; the helpers; the
  inherited results.
- `failures_and_reruns.txt`, `make_failures_and_reruns.py` — failures, reruns, breaches and harness displays as the
  logs held them when the file was generated (2026-11-27 23:58:35 GMT by the subagent's clock, during step 6 of the
  second phase), by party, with the session's list as it stood at 23:32 GMT. It lacks the subagent's disclosure of its
  step-8 check and the relative-path breach of the second phase, and its first line names a wider scope ("up to and
  including Phase 2"). `process/failures_and_reruns_addendum.txt` continues it from there and corrects that line.
- `phase1/` — the subagent's first phase: build outputs, its conformance file and output, its inventory by defining
  module, its scan and four of its scripts.

Placed from the session's staging tree (`process/stage_pts.py` builds it with a manifest of hashes; the subagent
checks the tree against the manifest before placing it, and the session checks the placed files against it before
the commit):
- `README.md` — this file.
- `orchestrator_checks/` — the fixed statements and the output of their elaboration against the baseline; the
  generator of the session's conformance file, that file and its output; the outputs of the session's state check
  after the first and after the second phase and before the final placement.
- `nanoda/` — the session's exporter and nanoda check, with its own README, scripts, step outputs, logs,
  configurations, manifests and coverage lists. The export itself and the control fixtures are not kept; their
  hashes are.
- `process/` — the session's own files, except where named as the subagent's: the commit message; a snapshot of the
  session's clock log; the briefs and the session's lists of its own failures as given to the subagent; the messages
  that started the subagent and its later phases; the baseline and check scripts and the baseline script's output;
  the scripts of the session's transcript audits and the audits' outputs; the script that extracted the commission
  from the session record, the header template and the script that composed the record; three small scripts with
  which the session read its own record; the scripts that made the later versions of its three texts from the first
  by exact replacements; the staging script; the session's review of the report
  draft, its decisions on the subagent's readings and its citation check of the report, with the checker; the first
  and the second versions of the session's three texts, with the lists of changes. The report draft and the list of
  changes from the draft to the report, kept under `process/report_versions/`, are the subagent's files.

Added by the subagent after that placement: its readings of the session's texts
(`process/review_of_session_texts_*.txt`); three outputs of its first phase that were not placed with the others
(`process/subagent_phase1/`: its second conformance file, in the import context of the fixed-statement file, with its
output, and the comparison of the printed types with that file's); the scripts and outputs of its second phase that
were not placed with the others (`process/subagent_phase2/`: how the three files of
`scripts/plateau_terminal_sliding/` were made and pre-tested, the analysis of the dry runs, the generator of
`verifier_runs.txt`, the record of the docstring correction of step 0a, and its baseline hash check); the generator,
the template and the tag checker of the report with their outputs (`process/report_versions/`) and the other
scripts and outputs of its third and fourth phases (`process/subagent_phase3/`, `process/subagent_phase4/`);
`process/failures_and_reruns_addendum.txt` with its generator;
snapshots of its three logs (`process/subagent_clock.txt`, `process/subagent_conduct.txt`,
`process/subagent_failures.txt`); and last `evidence_inventory.txt`, which lists every other file of this folder
with its size and hash.

## Newly run, and inherited

Newly run in this milestone (the report has the table): the builds and explicit compiles of the four modules, before
and after the docstring correction; both parties' conformance checks; the subagent's inventory and scans; the dry
runs of the new audit; the refusal rehearsal; the verifier's run of record, which builds its targets with
`lake build` (Lake rebuilds what is out of date and replays the rest) and compiles 258 modules explicitly with
`lake env lean` (235 under `TurmiteLean/Parity`, 23 under `TurmiteLean/Highways`, the four new ones among them;
`verifier_runs.txt`); the identity and inclusion checks; the subagent's baseline hash check of the tracked files
that are not Lean sources; the session's state checks and its comparison of the eleven outputs; the session's
exporter and nanoda check, which builds 167 modules afresh in an isolated snapshot. The session's exporter and
nanoda check is not independent of the work: the same session fixed the statements and directed it.

Inherited, not rerun: the evidence folders of the earlier milestones (103 directories under `docs`, 5,971 tracked
files in the session's hash list, unchanged at each of the session's state checks; 80 of the 103 directories are
archives that the edited verifier protects), and the reviews of the earlier milestones that the repository's reports
record. Of the earlier evidence folders the parties opened, as far as the session knows from its own record, from
its script audits of the
subagent's record and from the subagent's own account: the eleven output files compared above (both parties); ten
model scripts and the previous run's `verify_parity_output.txt` in `docs/m2_plateau_first_single_pass_evidence` (the
subagent); the file list `evidence_inventory.txt` of that folder, and the committed manifests of
`docs/m6_nanoda_audit_record_evidence`, against which the nanoda check pins its tools (the session). Both parties
also read the specification, `docs/m2_plateau_first_contact_report.md` (the session its lines 65–79; the subagent the
whole file). Copying and
hashing — the session's baseline and check scripts and its comparison of the eleven outputs, the subagent's baseline
check and the local copy that made its rehearsal replica, the verifier's own preservation check, the rehearsal's
digest of the replica, the session's nanoda snapshot and its root and source check — read the bytes of tracked files
without displaying them.

## What the Lean results do not show

Every theorem of this milestone that has a collision hypothesis (the oddness of i and j and `BlankReturnDataEq i j`,
with `FirstSinglePass i j τ` where it is stated and `i < j` where a conclusion needs it) says nothing unless a
collision of two odd returns of the blank start exists; four of the eight helpers have no such hypothesis. No theorem
of this milestone shows that a collision exists or that none does. The terminal reduction stops at the first pair
whose immediate successor, two indices later, is not a collision; it classifies no later pair. A difference of
shifted data contradicts nothing about the original pair. Determination on R remains open. The report says what else
is not proved.
