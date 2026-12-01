# Evidence — M2: F2 and F3 for odd blank LLRR returns, kernel-checked

This folder belongs to the commit that adds it, on the branch
`lean/m2-plateau-mask-arcs-slide-failure-2026-12-01`, whose parent is the accepted repair commit
`efe781adb7b75779cb82aa434c9eac8e3acf7dcb`. The commission is recorded verbatim in
`docs/m2_plateau_mask_arcs_slide_failure_instruction_verbatim.md`; the proof report is
`docs/m2_plateau_mask_arcs_slide_failure_report.md`. This README was written by the orchestrating session (Claude
Fable 5.2); it says what each part of the folder is, who made it, and what it does and does not show. Times are GMT
on 2026-12-01.

## What the milestone adds

Three theorems in two new modules under `TurmiteLean/Highways/PlateauSlideFailure/`, kernel-checked by the pinned
Lean 4.34.1: `returnMask_arcs_before_firstSinglePass` (F2 of section B9 of
`docs/m2_verifier_repair_terminal_contact_report.md`), `two_step_slide_fails_iff` (F3, order-free form) and
`two_step_slide_fails_iff_of_lt` (F3, ordered form). They are CONDITIONAL local results: each assumes odd returns
`u`, `v` with `BlankReturnDataEq u v`. Whether any such pair exists, odd blank-return injectivity and determination
remain open; the component K obstruction and the shared-anchor-E audit are left for a later commission. A separate
focused driver for the new declarations is added under `scripts/plateau_slide_failure/` (five files). No existing
file is changed: the accepted verifier `scripts/verify_parity.sh` and its drivers are byte-identical to the accepted
commit.

## Who did what

- **The author** issued the commission and, in a second typed message, named the accepted commit and its independent
  review; the record's header quotes that message, three lines of the review and one sentence of its section on a
  known limitation. The review file is the author's document outside the repository and is not placed here.
- **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the two
  modules, the five driver files and the report, ran the module builds and the repository build, the driver's
  development runs and controls, the one run of the accepted verifier and the driver's run of record, and made
  `process/inventory.txt`. Its files are under `subagent/`, with `verify_parity_output.txt` and
  `focused_verify_output.txt` beside this README.
- **The orchestrating session** fixed the three statements before the first brief, wrote the briefs, read both
  modules in full and every file of the driver (the first version in full and each later change as its own diff
  against the kept earlier version: `orchestrator_checks/my_diff_*.txt`), ran its own checks (below), placed the
  verbatim record and created the branch. It proved nothing in Lean and changed no existing repository file; besides
  the verbatim record, this README and the commit message it made every file under `orchestrator_checks/`, `nanoda/`
  and `process/` except `process/inventory.txt`.

## The parts of this folder

- **The fourteen files beside this README** (`toolchain.txt`, six pairs `*kernel_axiom_audit.txt` /
  `*theorem_statements.txt`, `plateau_terminal_sliding_kernel_identities.txt`) are the outputs of the ONE run of the
  accepted verifier into this folder when it did not yet exist (the subagent's three checks before the run:
  `subagent/runs_of_record/p3_fresh_1.txt` to `p3_fresh_3.txt`), 20:54:04 to 20:57:48, exit 0, last line
  `verify_parity: PASS`; `verify_parity_output.txt` is that run's captured output. All fourteen are byte-identical
  to the same files of `docs/m2_independent_inventory_case_mode_fallback_evidence/` as committed at `efe781ad`, and
  the captured output equals that folder's `verify_parity_output.txt`
  (`orchestrator_checks/fourteen_outputs_check_output.txt`; the subagent's own comparison is under
  `subagent/runs_of_record/`). The run's independent inventory check is its line `Independent kernel inventory: 96
  plateau terminal-sliding declarations; the delivered identity stream and transcript are the ones this environment
  requires.`
- **`focused/`** holds the five outputs of the focused driver's run of record (20:59:39 to 20:59:46, exit 0, last
  line `verify_plateau_slide_failure: PASS`; captured output `focused_verify_output.txt`): its toolchain record, the
  kernel dependency audit of every constant that the two new modules define (the transcript), the identity stream
  with exact kernel identities and axiom dependencies, the table of kinds and defining modules, and the three
  captured signatures. The audit finds 18 constants, all theorems: the 3 public theorems, 3 private helpers and 12
  auxiliaries that Lean generated (`<theorem>._proof_1_k`); `MaskArcs` 11, `SlideFailure` 7; only `propext`,
  `Classical.choice` and `Quot.sound` occur as axiom dependencies.
- **`nanoda/`** is the session's check with the pinned exporter and nanoda on a fresh build of an isolated snapshot
  of the final sources: `Checked 3521 declarations with no errors`; its export roots, its inventory and the focused
  driver's audit name the same 18 constants. Its own `README.md` gives method, controls and limits. It is
  independent of Lean's kernel in implementation; it is not an independent party's check.
- **`orchestrator_checks/`** holds the session's other checks: the preservation baseline (`baseline_out.txt`,
  `tracked.sha256`, `archives_tracked.sha256`, `untracked_list_digest.txt`) and its state checks at launch, after
  each of the subagent's Phases 1, 2, 2b, 2c, 3, 4, 5 and 6, and before the final placement (`check_*_output.txt`);
  the
  fixed statements and their conformance (`targets_fixed.lean.txt`, `conform_orch.lean.txt`,
  `conform_orch_out.txt`, `pp_compare_output.txt`, `signatures_vs_targets_output.txt`); the check of the
  docstrings' attributions (`where_defined_output.txt`); the session's three samples of the driver's checker
  (`my_checker_sample*.py` and their outputs) and its own run of the final checker on the run of record
  (`my_run_of_checker_on_record.txt`); the checks of the verifier's run (`fourteen_outputs_check_output.txt`,
  `production_run_writes_check_output.txt`); the mechanical check of the report's quoted blocks
  (`main_text_check_output.txt`); the search for `#eval` and `#reduce` (`no_eval_check_output.txt`, and its rerun
  before the placement); and the count of the session's own commands (`session_commands_check_output.txt`).
- **`process/`** holds how the work went, as it stood when the session made these files, before the placement (the
  placement and the commit came afterwards; the brief for the commit is not here): the briefs (`briefs/`, with what
  was handed over at Phases 4 to 6; what Phases 1 and 2b handed over lies, byte-identical, in
  `orchestrator_checks/`, and the commission's text is the verbatim record), the session's messages to the subagent
  (`messages_to_subagent.txt`), its clock (`orchestrator_clock.txt`), its script audits of the subagent's record
  with the time lines, through its Phase 6 (`orchestrator_transcript_audits.txt`), its own failure list
  (`my_failures.txt`), its decisions on the subagent's readings of this README and of the commit message
  (`session_decisions_on_readings.txt`), the earlier versions of both texts (`session_text_versions/`), the scripts
  it used, the commit message (`commit_message.txt`), and
  `inventory.txt`, the manifest of this folder (sha256, size and path of every other file in it), made by the
  subagent at the placement after every other file was in place.
- **`subagent/`** holds the subagent's logs, with its later preflights, state checks and staging helpers
  (`logs/`), its files by phase (`phase1/`, `driver_development/`, `controls/`, `runs_of_record/`), and the versions
  of the report's text with its readings of the session's two texts (`text/`).

## What the checks show, and their limits

1. **Builds.** The subagent built the two modules and ran the repository build (`lake build`: exit 0, "Build
   completed successfully (35 jobs)."); the accepted verifier's run ends with the same build before PASS. The
   toolchain is recorded in `toolchain.txt` and `focused/toolchain.txt`.
2. **The statements are the commissioned ones.** The session wrote the three propositions before the first brief
   and elaborated them against the accepted sources; each is closed, verbatim, by the subagent's theorem of the
   agreed name; the printed types equal the printed targets, every leading binder explicit; and the signatures that
   the focused driver captured equal the targets after the normalisation that `signatures_vs_targets.py` states. The
   driver pins those signatures byte for byte to `scripts/plateau_slide_failure/expected_theorem_statements.txt`.
3. **The public surface is the three theorems.** The driver's source scan admits no declaration other than
   theorems and no public theorem other than the three; its check W9 admits, besides them, only private
   declarations and names of the shape `<theorem>._proof_i_j`. These are a lexical scan and a test of name shapes,
   not a Lean parser; the count of 12 auxiliaries is fixed by the nanoda inventory, not by the driver. The first
   version of the driver's checker was looser: the session's own sample found that it accepted an extra public
   record named under a target, a text naming another constant than its identity, and four source-scan cases;
   these were faults of the session's specification, corrected in two further phases before the runs of record
   (`my_checker_sample_output_v1.txt` to `_v3.txt`).
4. **Preservation.** The session hashed every tracked file (8,136), the tracked files of the 108 evidence and
   archive directories under `docs` (7,452, the previous milestone's evidence folder among them) and the author's
   1,514 untracked files before the work, and re-hashed all three lists at each of its state checks: unchanged each
   time. The comparison of the commit's tree with its parent's, path by path, is made by the session after the
   commit and reported to the author; it cannot be in this folder.
5. **Turmites and vant-hunts.** The session's script audits count no Bash command of the subagent that names
   either tree in its Phases 1 to 4; in Phase 5 the audit's pattern matches two commands, both in text only (a log
   entry describing what the harness displayed, and a search pattern over the subagent's own logs). The session's
   command check counts no command of its own that names either tree as a path. The desktop app starts both
   parties' shells in a folder of the Turmites tree; that is the harness's doing.
6. **No stage evaluation.** The two modules use no `decide`, `rfl` or `simp`, and their twelve `omega` calls prove
   arithmetic on indices (the session's reading of the modules; the report, section 7 f). None of the 89 files
   ending in `.lean` in the two parties' scratch folders for this milestone (the copies of the 185 repository
   modules in the nanoda snapshot were not searched), and none of the four new Lean files, holds `#eval` or
   `#reduce` (`no_eval_check_output.txt`); the tampered module copies of the controls and samples were scanned as
   text and never compiled.

## Failures and deviations, by party

- **The harness** refused one read-only command of the subagent in its first phase (a search for import lines).
  The subagent stopped; neither it nor the session retried the command or ran a substitute. The question it was to
  answer was settled by the session's conformance run and, as a by-product, by the import closure that the nanoda
  snapshot step records. Three steps of that phase were therefore not run by the subagent: the state check was run
  by the session, the inventory and the scan were replaced by the focused driver.
- **The subagent**, by the session's script audits of its record through its Phase 6: five messages with two tool
  calls (two in Phase 1, two in Phase 2b, one in Phase 5), three commands with relative repository paths (two in
  Phase 1, one in Phase 5; the two runs of record in their usage form were stated exceptions), one Edit attempted
  before a Read. Its own logs under `subagent/logs/` list these, its command errors and what came later. Its logs
  record two compaction notices (before its Phase 2 and in its Phase 5); the session's time lines of its record
  show one compaction record, at 21:34:49 in Phase 5.
- **The session**: `process/my_failures.txt` lists its own failures and faults in order. Among them: the subagent
  read this README and the commit message as an adversary before the placement and found twenty faults in the first
  versions and two in the second (`subagent/text/`); the session's decisions on each are in
  `process/session_decisions_on_readings.txt`.

Not in this folder: the export and the mutated exports of the nanoda check (their digests are in
`nanoda/manifests/exports_and_fixtures.sha256`), the tampered copies of the controls and samples, the author's
review file, and the names of the author's untracked files (their list's digest is in
`orchestrator_checks/untracked_list_digest.txt`; the subagent's status and check outputs are placed with those
names replaced by counts).
