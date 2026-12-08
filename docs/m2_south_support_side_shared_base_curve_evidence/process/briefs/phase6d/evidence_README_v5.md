# Evidence — M2: the south support side of c★ and a shared base curve at v = u + ρ + 2, kernel-checked

This folder belongs to the commit that adds it, on the branch
`lean/m2-south-support-side-shared-base-curve-2026-12-06`, whose parent is
`1084a422924579ab3e9b03bb0c242cd0d50d0721`. The commission is recorded verbatim in
`docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md`; the report is
`docs/m2_south_support_side_shared_base_curve_report.md`. This README was written by the orchestrating session (Claude
Fable 5.2). It is the evidence manifest in words: the sources and their hashes, the commands that were run and their
results, who made each part, and what the checks do and do not show. `MANIFEST.sha256` beside it lists every file of
the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT: a time from 22:43 to
23:59 is of 2026-12-06, a time from 00:00 on is of 2026-12-07. A time of 2026-12-08 is written with its date.

## What the milestone adds

Two public theorems, with 23 private helpers and 14 auxiliaries that Lean generated, in two new modules of the new
directory `TurmiteLean/Highways/PlateauSouthSupportSide/`, kernel-checked by the pinned Lean 4.34.1.

- `topRight_cell_south_support_side` (module `SouthSide.lean`; the commission's contract A): for odd return indices
  `u < v` of the blank trajectory with `BlankReturnDataEq u v`, and for a PRESCRIBED cell `c` that is top-right in
  the half-open walk footprint between the return times of `u` and `v` (it lies in the footprint, no cell of the
  footprint lies above it and none to its right in its row): `labelDifference u v ⟨c, Side.south⟩ = 1`. It has no ρ
  and no gap-equality, `FirstSinglePass`, `SinglePass` or slide hypothesis.
- `topRight_cell_shared_base_curve` (module `SharedBaseCurve.lean`, which imports the first; contract B): with the
  same hypotheses on `u`, `v` and `c`, and with `FirstSinglePass u v ρ` and `v = u + ρ + 2`, there are a cell `y`
  and a side `b` with `SinglePass u v ρ y`, `0 ≤ y.2`, `labelDifference u v ⟨y, b⟩ = 1` and `⟨c, Side.south⟩`
  curve-connected to `⟨y, b⟩` in the tiling of the stage field at `u`. Its proof applies the first theorem and the
  inherited `topRight_cell_not_connected_lower_support`. It has no failed-slide hypothesis and no lower bound on ρ.

The statements as Lean printed them are in `focused/plateau_south_support_side_theorem_statements.txt`. Both
theorems are CONDITIONAL: they say nothing about whether a pair with their hypotheses exists. In the commission's
words: "Existence of an actual equality pair, sharing for a prescribed upper contact, and the general same-side case
remain open." The commission's binding example — the existing cell of `topRight_cell_ne_first_contact`, obtained
once, with both results applied to that very witness — is closed in a Lean file that the session wrote before the
two modules existed (`orchestrator_checks/conform_orch.lean.txt`, its example C3).

A separate focused driver for the new declarations is added under `scripts/plateau_south_support_side/` (five
files). The commit only adds files: the accepted verifier `scripts/verify_parity.sh` and the three inherited focused
drivers (`scripts/plateau_slide_failure/`, `scripts/plateau_top_right_cell/` and
`scripts/plateau_lower_row_separation/`) are byte-identical to the parent commit
(`orchestrator_checks/outputs_identity_check_output.txt`).

## Sources and their hashes

The eight files that were in place before the runs of record, as they are committed (lines, bytes, sha256):

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_south_support_side_shared_base_curve_instruction_verbatim.md` | 73 | 13,740 | `b771be742916f7dd9bdb512bec77cbcb2bdde769d637e3b68d2f7c87438ce2a4` |
| `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` | 377 | 25,460 | `5e921324ef222e50ef35f939b6cf30b7e49bdcc69edd2f2dc2b91e071907319f` |
| `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean` | 257 | 17,838 | `f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22` |
| `scripts/plateau_south_support_side/KernelAudit.lean` | 82 | 5,501 | `ee7ec4300003549d9a21890f475bf059f4cfa2f0e66a39bb2a99bf3087311c57` |
| `scripts/plateau_south_support_side/TheoremStatements.lean` | 8 | 660 | `a8a0f08c65e525c968ff9e21cdf6be2910985cf16d04d025e300d34d538df102` |
| `scripts/plateau_south_support_side/check_outputs.py` | 527 | 29,244 | `0b706f60bf09e5311b52e65c4f5e081ebebe9a3c79eddd00cd13ffdbef603be8` |
| `scripts/plateau_south_support_side/expected_theorem_statements.txt` | 80 | 5,178 | `4a23f8e2417d5f19ef65ff1aa199255ae8e1dff190e131f4647b4bcbbfbc9f6c` |
| `scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` | 511 | 35,159 | `122bc89a3cc581d94e61c949c3574842770c5aad8d814b2e9804e8b4616307e3` |

The two modules did not change after the session's nanoda check (23:56:30 to 23:59:22): at 00:39:57, after the runs
of record, the 184 source files of that check's isolated snapshot were byte-identical to the working tree
(`nanoda/step_outputs/root_and_source_checks_on_record_output.txt`). The two modules and the five driver files were
frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
session after the runs (00:48:14) and after the subagent's hand-backs of Phases 4, 5 and 6 (02:21:40, 03:00:46 and
03:51:49): unchanged each time (`process/orchestrator_clock.txt`; `process/briefs/brief_phase4.md` states the first
result). The snapshot is listed with hashes in `nanoda/manifests/snapshot.sha256`; its export (26,425,726 bytes,
sha256 `fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813`) is not committed, and its hash is in
`nanoda/manifests/exports_and_fixtures.sha256`.

## Commands and results

Items 1 to 7 were run from the repository root; the nanoda check of item 8 ran on its isolated snapshot in a
scratch folder (`nanoda/README.md`). All ran on the M2. Each command of items 1 to 7 was started under
`nice -n 19`; the scripts of item 8 start each Lean, exporter and nanoda process under `nice -n 19`
(`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same time:
the session's listing from its copy of the subagent's record
(`orchestrator_checks/subagent_process_commands_output.txt`) shows 24 Bash commands of the subagent that start Lake,
Lean, the verifier or a focused driver, each start with `nice -n 19` in front, and each command ended before the
next began. Thirteen of the 24 were background calls (the two module builds and the repository build of its Phase 1
and again of its Phase 1b, the driver's development run, the five runs of items 1 to 5 and the build of item 6); the
listing takes the stamp of the completion notice as the end of such a call. The listing prints 29 starts in the 24
commands. Two of the 29 are not starts: in the controls command of 00:13:16, which starts the new driver twice with
a destination it must refuse (controls C15 and C16; refused both times, `subagent/controls/results.txt`), the
driver's command line is also written twice to a log with `echo`, and the listing counts those too. So there were 27
starts. The listing reads the subagent's Bash commands: a process started inside a script file would not be seen by
it. The session's audits by phase (`process/orchestrator_transcript_audits.txt`) apply a rule of their own and count
one `lake` command word in Phase 5: it stands in the pattern of a grep (record stamp 02:43:13) and starts nothing.
The session's listing of its own commands (`orchestrator_checks/my_process_commands_output.txt`) shows seven that
start Lean, Lake, the exporter or nanoda. Six are foreground calls, each ended before the next began. The seventh is
a background call: the chain of steps 2 to 8 of the nanoda check, started at 23:56:43; the listing shows its start
only, and its end, 23:59:22, is in the check's own step files (`nanoda/README.md`). By the stamps of the two records
no command of one list falls inside a command of the other: the session's ran before the subagent was launched
(22:52 and 22:53; the first message to the subagent is stamped 22:59:26), between the subagent's first hand-back
(23:39:31) and the message of its Phase 1b (23:49:23), between its hand-back of Phase 1b (23:55:10) and the message
of its Phase 2 (00:00:21), and after its hand-back of Phase 3 (00:37:08), before the message of its Phase 4
(00:48:53).
Where a path is written `<scratch>`, the run's destination or capture file lay in a scratch folder outside the
repository, and byte copies are placed here. The commission asks for "separate fresh destinations outside every
archive": the accepted verifier takes no destination outside `docs/`, so its run of record went into this folder,
which did not exist before it and is no inherited archive; each focused driver refuses a destination beneath a
`docs/` directory whose name ends in `_evidence`, so the four focused runs went into four new scratch folders.
The five destinations were fresh: the subagent's listing made before the runs (00:27:11) shows that this folder and
the four scratch destinations did not exist and that the scratch parent was empty
(`subagent/runs_of_record/preflight_p3.txt`); the new driver refuses a destination that exists (control C15).

1. **The accepted verifier, once** (the subagent's run, 00:27:34 to 00:31:19, exit 0, last line
   `verify_parity: PASS`):
   `EVIDENCE=docs/m2_south_support_side_shared_base_curve_evidence nice -n 19 sh scripts/verify_parity.sh`.
   It wrote the fourteen files beside this README into this folder; its captured output is
   `verify_parity_output.txt` (98,805 bytes, 1,182 lines). All fourteen are byte-identical to the same-named files
   at the root of `docs/m2_lower_row_separation_equality_case_evidence/` as blobs of the parent commit, and the
   captured output equals that folder's `verify_parity_output.txt`
   (`orchestrator_checks/outputs_identity_check_output.txt`; the subagent's own comparison is under `subagent/`).
   The run also rewrote six tracked `scripts/*/TheoremStatements.lean` files with unchanged bytes. By modification
   times it wrote no other file outside `.git` and `.lake` and none under `.lake`; the check does not look inside
   `.git` (`orchestrator_checks/record_run_writes_check_output_run1.txt`).
2. **The F2/F3 focused driver, once** (the subagent's run, 00:32:44 to 00:32:58, exit 0, last line
   `verify_plateau_slide_failure: PASS`):
   `EVIDENCE=<scratch>/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
   Its five outputs are placed in `focused_f2_f3/`, its captured output and its start and end files in
   `focused_f2_f3_run/`. All five are byte-identical to the same-named files of
   `docs/m2_lower_row_separation_equality_case_evidence/focused_f2_f3/` as blobs of the parent commit.
3. **The top-right-cell focused driver, once** (the subagent's run, 00:33:28 to 00:33:37, exit 0, last line
   `verify_plateau_top_right_cell: PASS`):
   `EVIDENCE=<scratch>/focused_top_right_cell nice -n 19 sh
   scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` (one line).
   Its five outputs are placed in `focused_top_right_cell/`, its captured output and its start and end files in
   `focused_top_right_cell_run/`. All five are byte-identical to the same-named files of
   `docs/m2_lower_row_separation_equality_case_evidence/focused_top_right_cell/` as blobs of the parent commit.
4. **The lower-row-separation focused driver, once** (the subagent's run, 00:34:06 to 00:34:14, exit 0, last line
   `verify_plateau_lower_row_separation: PASS`):
   `EVIDENCE=<scratch>/focused_lower_row_separation nice -n 19 sh
   scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` (one line).
   Its five outputs are placed in `focused_lower_row_separation/`, its captured output and its start and end files
   in `focused_lower_row_separation_run/`. All five are byte-identical to the same-named files of
   `docs/m2_lower_row_separation_equality_case_evidence/focused/` as blobs of the parent commit.
5. **The new focused driver, once** (the subagent's run, 00:34:44 to 00:34:52, exit 0, last line
   `verify_plateau_south_support_side: PASS`):
   `EVIDENCE=<scratch>/focused_south_support_side nice -n 19 sh
   scripts/plateau_south_support_side/verify_plateau_south_support_side.sh` (one line).
   Its five outputs — the new theorems' checks, recorded apart from the inherited ones — are the toolchain record,
   the kernel dependency audit of every constant that the two new modules define (the transcript), the identity
   stream with exact kernel identities and dependencies, the table of kinds and defining modules, and the captured
   signatures; they are placed in `focused/`, the run's captured output and its start and end files in
   `focused_run/`. The audit finds 39 constants, all theorems: the 2 public theorems, 23 private helpers and 14
   auxiliaries that Lean generated, 13 of them under the names of private helpers and 1 under a public theorem's
   name (`topRight_cell_shared_base_curve._proof_1_1`); 27 are defined by `SouthSide` and 12 by `SharedBaseCurve`;
   only `propext`, `Classical.choice` and `Quot.sound` occur as axiom dependencies; the captured signatures equal
   `scripts/plateau_south_support_side/expected_theorem_statements.txt` byte for byte. In this run Lake replayed
   the two modules' builds of the subagent's Phase 1b (`Build completed successfully (185 jobs).`). The driver then
   compiled each of the two module files anew with `lake env lean` (its two `Compiled` lines); it gives that
   command no output file, so these compilations check the two files and write no compiled file. The audit and
   the signatures come from the driver's two Lean files, `KernelAudit.lean` and `TheoremStatements.lean`,
   elaborated by the same command: they import the two modules as Lake provides them, here as built in Phase 1b.
   By modification times the four focused runs of items 2 to 5 and the build of item 6 wrote no file in the
   repository outside `.git` (none outside `.git` and `.lake`, none under `.lake`); the check does not look inside
   `.git` (`orchestrator_checks/record_run_writes_check_output_runs2to5_and_build.txt`).
6. **The repository build, once, serially** (the subagent's run, started and ended at 00:35:34, exit 0):
   `nice -n 19 lake build`; its output is the one line `Build completed successfully (35 jobs).`
   (`repository_build_run/`). The repository's root file imports no `Highways` module and the default target of
   the Lake file is `TurmiteLean`, so this build compiles neither new module: what compiles them is the explicit
   module builds and compilations of the subagent, the focused driver of item 5 and the session's fresh build of
   item 8.
7. **The session's statement checks**, each elaborated with `nice -n 19 lake env lean <file>`:
   `orchestrator_checks/targets_fixed.lean.txt` (the two propositions, fixed before the first brief; elaborated
   once, 22:52:13 to 22:52:17, exit 0) and `orchestrator_checks/conform_orch.lean.txt`, elaborated at 23:45:46 to
   23:45:50 and, after the correction of one attribution in a docstring paragraph of `SouthSide.lean` (its lines
   66 to 69), again at 23:56:03 to 23:56:07 (both exit 0, the two outputs byte-identical). The second file holds
   eleven `example`s, all accepted: the two fixed
   propositions closed verbatim by the two theorems; then, in the commission's notation (`TopRight`, `t`, `F`, `T`,
   `δ` as local abbreviations), contract A for a prescribed cell from the common return hypotheses and `TopRight`
   only (C1); contract B for the same prescribed cell (C2); the commission's binding example, in which the existing
   cell of `topRight_cell_ne_first_contact` is obtained once and both results are applied to that very witness
   (C3); A at that witness without the gap equality (C4); A and B with a SUCCESSFUL +2 slide among the hypotheses,
   not used (C5, C6); B at ρ = 4 (C7); and two scope facts from existing theorems only: the gap equality forces an
   even ρ (C8), and at ρ = 4 the immediate +2 slide fails (C9). To re-run one of the two files, copy the
   `.lean.txt` file to a name ending in `.lean` outside `docs/` and elaborate it.
   The subagent's own conformance file (nine `example`s: under its labels (i), (ii), (ii') and (iii) to (v), with
   two under (v), and the two fixed propositions; elaborated 23:29:46 to 23:29:49, exit 0, by its steps log, and
   again in its Phase 1b) and its outputs are `subagent/phase1/conform.lean.txt`, `subagent/phase1/conform_out.txt`
   and `subagent/phase1b/conform_out_2.txt`.
8. **The session's exporter and nanoda check** (23:56:30 to 23:59:22; commands and scripts in `nanoda/`): `Checked
   3514 declarations with no errors`; its 39 export roots, its inventory, the new driver's audit and the subagent's
   two earlier inventories (`subagent/phase1/inventory_out.txt` and `subagent/phase1b/inventory_out_2.txt`, both
   written before the roots file: `nanoda/step_outputs/roots_vs_phase1_inventory_output.txt`) name the same 39
   constants, and the defining module and the kind of each of the 39 rows of the driver's table equal the session's
   inventory (`nanoda/step_outputs/rows_vs_inventory_output_record.txt`). There are two mutation controls, one for
   each public theorem, each rejected. `nanoda/README.md` gives method, controls and limits. The check is independent
   of Lean's kernel in implementation; it is not an independent party's check. After the runs of record the session
   also compared, with one `lean --run` process of the pinned binary (00:40:25 to 00:40:33, exit 0:
   `nanoda/step_outputs/olean_compare_times.txt`), the two compiled modules of the repository's build with those of
   its own fresh build: 27 and 12 constants in both, all with identical type, value and remaining data. The compiled
   files differ as bytes (`orchestrator_checks/olean_bytes_compare_output.txt`).

The subagent's builds, by its steps log (`subagent/logs/steps_log.txt`; the captured outputs are under
`subagent/phase1/` and `subagent/phase1b/`), every command under `nice -n 19` by the session's listing. In Phase 1:
the explicit module build `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` (23:21:37 to 23:21:41,
exit 0, `Build completed successfully (183 jobs).`) and an explicit compilation of the final file with
`lake env lean` (23:23:22 to 23:23:26, exit 0); the explicit module build
`lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` (23:25:29 to 23:25:30, exit 0,
`Build completed successfully (185 jobs).`) and an explicit compilation of the final file (23:28:35 to 23:28:38,
exit 0); then the repository build `lake build` (23:28:58, exit 0, `Build completed successfully (35 jobs).`).
Before each module build the subagent had compiled the module once with `lake env lean` (the session's listing shows
the two calls, begun at 23:21:00 and 23:25:11). In Phase 1b, after the correction of one attribution in a
docstring paragraph of `SouthSide.lean`, the same again: the two module builds (23:51:55 to 23:51:59 and 23:52:26
to 23:52:29, 183 and 185 jobs), the two compilations (23:52:49 to 23:52:50) and the repository build (23:52:57 to
23:52:58, 35 jobs), all exit 0. The repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the
session's count), and the default target of the Lake file is `TurmiteLean`. What compiles the two new modules is
therefore the explicit module builds, the explicit compilations, the focused driver and the session's fresh build
of the nanoda check.

## Who did what

- **The author** issued the commission as one pasted text. A usage limit stopped the session when the subagent's
  hand-back of Phase 6c arrived (04:22:47); the author's typed word "continue" started it again (22:40:04 on
  2026-12-08). By the two records neither the session nor the subagent made a tool call in between.
- **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the two
  modules, the five driver files and the report, ran the builds, the driver's development run and controls, the
  five runs of items 1 to 5 and the build of item 6, and read the session's texts. Its files are under `subagent/`
  and `process/subagent_staging/`; the captured outputs and the start and end files of its six runs are in
  `verify_parity_output.txt`, `parity_run/`, `focused_f2_f3_run/`, `focused_top_right_cell_run/`,
  `focused_lower_row_separation_run/`, `focused_run/` and `repository_build_run/`.
- **The orchestrating session** fixed the two statements before the first brief, wrote the briefs, read the two
  modules in full and the driver as a difference against its model, ran its own checks (above and below), created
  the branch, placed the verbatim record, wrote this README, `nanoda/README.md`, the manifest and the commit
  message, and placed the files of this folder other than the fourteen. It wrote no part of the modules, of the
  driver or of the report; its Lean files are the statement checks of item 7 and the helper programs of the nanoda
  check (`nanoda/scripts/`), and its findings on the report's versions are among the inputs of the briefs. It
  re-checked no proof of an inherited theorem by reading it (its nanoda check re-checks mechanically those on which
  the 39 roots depend, item 8): it read the statements that its checks needed and, to check one
  sentence of the report, the five-line proof of `succ_mem_walkFootprint`; the first lines of some other inherited
  proofs came into the same displays, and it drew nothing from them (item K' of
  `process/briefs/phase5/session_figures_addendum_1.txt`). It has not seen the independent review that the
  commission cites: it knows of it only what the commission's first paragraph says.

## The parts of this folder

- **The fourteen files beside this README** (`toolchain.txt`, six pairs `*kernel_axiom_audit.txt` /
  `*theorem_statements.txt`, `plateau_terminal_sliding_kernel_identities.txt`): item 1 above.
- **`focused/`, `focused_run/`**: item 5, the new theorems' own evidence. **`focused_f2_f3/`,
  `focused_f2_f3_run/`**: item 2. **`focused_top_right_cell/`, `focused_top_right_cell_run/`**: item 3.
  **`focused_lower_row_separation/`, `focused_lower_row_separation_run/`**: item 4. **`parity_run/`**: the start
  and end files of item 1. **`repository_build_run/`**: item 6.
- **`nanoda/`**: item 8.
- **`orchestrator_checks/`** holds the session's other checks:
  the state check after each phase (`check_after_phase*_output.txt`) and before the placement
  (`check_before_final_placement_output.txt`) and the digest of the private baseline list
  (`untracked_list_digest.txt`); the fixed statements and their conformance (`targets_fixed.lean.txt`,
  `targets_fixed_out.txt`, `conform_orch_precheck.lean.txt` and its output, `conform_orch.lean.txt` with its
  generator and its two outputs, `pp_compare_output.txt`, the two `signatures_vs_targets_output_*.txt`); the check
  of the modules' paragraphs "Inherited, not reproved" against the declaring files (`inherited_check_output.txt`,
  with the list of the 333 Lean files it reads, `lean_files_no_replay.txt`, and three `extra_*` files on the first
  hand-back's one wrong attribution); the comparison of the driver with its model (`driver_vs_model_output.txt`);
  the session's sample of the driver's checker (`my_checker_sample_ssc.py`, `my_checker_sample_output_1.txt`) and
  its own run of the checker on the run of record (`my_checker_run_on_record_output.txt`); the checks of the runs
  (`outputs_identity_check_output.txt`, the two `record_run_writes_check_output_*.txt`); the byte comparison of the
  compiled module files (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the subagent's
  record, of the subagent's commands that start Lake, Lean, the verifier or a focused driver
  (`subagent_process_commands_output.txt`) and the like listing of the session's own commands
  (`my_process_commands_output.txt`; the tool's first version, which missed two of them, is kept beside the patched
  one); the listing of the session's commands that name its nanoda work folder
  (`my_nanoda_folder_calls_output.txt`); the subagent's commands that name a repository path in relative form, by
  phase (`relative_paths_by_phase_output.txt`); the compaction marks of the subagent's record
  (`subagent_compaction_marks_output.txt`); the searches for `#eval` and `#reduce` (`no_eval_check_output.txt` and,
  before the placement, `no_eval_check_before_placement_output.txt`); the session's checks of the report as placed
  (`cite_check_output.txt` for its tagged quotations, `decl_cite_check_output.txt` for its declaration citations,
  `main_text_check_output.txt` for its text against the session's figures; `main_text_check_output_v*.txt` for
  earlier versions); and the checks of the subagent's staging trees (`check_subagent_stage_*_output.txt`). The
  scripts that made these outputs are in this folder or in `process/`; the state-check script is not placed (last
  section).
- **`process/`** holds how the work went:
  the briefs with their input files (`briefs/`; among the inputs are the session's figures and their addenda,
  its reviews of the report's versions and the versions of this README, of `nanoda/README.md` and of the commit
  message that the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), the bodies
  of the subagent's hand-backs, taken by script from the session's record (`subagent_handback_phase*.txt`; from
  Phase 5 on they hold its readings of the session's texts), the session's clock (`orchestrator_clock.txt`), its
  script audits of the subagent's record (`orchestrator_transcript_audits.txt`), its own failure list
  (`my_failures.txt`), its decisions on the subagent's readings of its texts
  (`session_decisions_on_readings.txt`), the subagent's records of its staging
  (`subagent_staging/`: its list of the files it did not place, with reasons, its map and its manifest), the scripts
  the session used and the commit message (`commit_message.txt`). These files end with the placement: the subagent's
  check of the placed tree, the commit and the session's checks after it are reported to the author and cannot be in
  this folder.
- **`subagent/`** holds
  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each log holds one closing line for each
  staging tree that the subagent built, and the last of these lines closes the placed copy), the files of its first
  phase (`phase1/`: preflight and state check, the build and compile logs, its conformance file with its generator
  and output, its inventory, its source scan, and its first draft of the second module) and of its Phase 1b
  (`phase1b/`: the module as first handed back, the difference to the corrected one, and the builds, conformance,
  inventory and scan repeated), the driver's development (`driver_development/`: the generator, the replacement
  list, the differences against the model, the development run), the controls (`controls/`), the comparisons and
  state checks of its runs of record (`runs_of_record/`), the files of its later phases (`phase4/`: preflight and
  state check, its reconciliation with the session's figures, its list of log lines with relative forms and the
  script that made its first staging tree; `phase5/`: preflight and state check, the script that made its second
  staging tree and its check of the names in the session's texts; `phase6/`: preflight and state check, the script
  that made its third staging tree and its check of names with its output), and under `report/` how the report was
  built (the generator with its output and the template of the placed version, the claims script and its list, the
  quotation, citation and word-count checks with their outputs, the comparison that shows sections 3 to 7
  unchanged since the second version, the differences between the versions and the texts of the earlier versions).
  Its readings of the session's texts are not files of their own: they are in its hand-backs under `process/`.
  By its hand-back of Phase 6b, its name checks of `phase5/` and `phase6/` counted a name written without its
  folder as placed without testing it and tested no name of the commit message; its name check of Phase 6b, of
  which neither the script nor the output is placed, has neither gap and found no name that is not provided. The
  session's own check of the names in this README is `orchestrator_checks/readme_paths_check_output.txt`.

## What the checks show, and their limits

1. **The statements are the commissioned contracts.** The commission writes both contracts out; the session wrote
   the two propositions from them before the first brief and elaborated them against the baseline sources. Each is
   closed, verbatim, by the subagent's theorem of the agreed name; both contracts in the commission's own notation
   are closed by the two theorems; the printed types equal the printed targets; and the signatures that the focused
   driver captured equal the targets after the normalisation that `signatures_vs_targets_ssc.py` states. The driver
   pins those signatures byte for byte to `scripts/plateau_south_support_side/expected_theorem_statements.txt`; this
   pin trusts the expected file, which is fixed by the commit and by the session's comparison with its targets. Two
   choices in the statements are the session's: the names of the two theorems, and that the second keeps the
   hypothesis `u < v`, which its gap equality implies (the commission: "Throughout, u and v are odd natural return
   indices, u < v, and BlankReturnDataEq u v holds.").
2. **The public surface is the two theorems.** The driver's source scan rejects, outside comments and string
   literals, the declaration and command words on its list (`def`, `abbrev`, `instance`, `structure`, `inductive`,
   `class`, `opaque`, `notation`, `macro`, `syntax`, `elab`, `attribute` and the others that the head of
   `check_outputs.py` lists) and every public theorem whose name is not one of the two targets' short names. It is a
   lexical test against lists, not a Lean parser: a command on none of its lists is not recognised by it. A constant
   that such a command declared would still be audited by defining module, and check W9 admits, besides the targets,
   only private declarations of the namespace (theorems, or definitions, which it would report: it reports none) and
   constants whose name extends one of these by exactly one component of the shape `_proof_i_j`. Fourteen such
   auxiliaries exist here; the name of one is NOT private (`topRight_cell_shared_base_curve._proof_1_1`): Lean
   generated it, the session accepted it, and it is audited, exported and checked like the other 38. The session's
   sample of the checker (71 cases, 68 as wanted) found three limits, and nothing was changed for them: the scan
   passes a public theorem of a target's short name inside a nested namespace (case U10; the audit record of such a
   declaration is refused, case N5); the checker passes a declarations table whose row for the first public target
   names the other module (case Y1: a public name carries no module component, so the checker cannot tell which of
   the two modules defines a public target; Lean writes the table, and the session's own inventory agrees with it on
   all 39 rows); and the scan passes a copy of `SharedBaseCurve.lean` that also declares a public theorem with the
   first target's short name (case Y8).
   The subagent's controls (`subagent/controls/results.txt`, 42 rows: 27 runs of the checker on genuine or tampered
   copies of the outputs; 13 scans, one of the two genuine modules and the driver's two Lean files (C13) and twelve
   of a copy of a module or of a driver file with one change; 2 runs of the shell driver with a destination it must
   refuse) behaved as required in 39 rows. The other 3 are report items, scans that pass: a copy of each
   module with its target made private (C17a, C17b; the checker refuses the outputs that such a module set would
   give, C17e and C17f) and a copy of `SouthSide.lean` with a public theorem of the other target's short name (C18).
   The driver reports the numbers of private declarations and auxiliaries (23 and 14) and does not pin them; the same
   39 names are the roots of the nanoda check.
3. **Exclusions.** In the two modules the same scan rejects the whole words `sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe` and `implemented_by` and the strings `#eval`, `#reduce`, `#compile`, `run_cmd`,
   `run_elab`, `run_meta`, `builtin_initialize` and `set_option` anywhere in the text, comments included; it passed
   in the run of record (`focused_run/focused_run_output.txt`). The kernel audit of the 39 constants finds no axiom
   dependency outside `propext`, `Classical.choice` and `Quot.sound` (27 rows list all three, 12 rows `propext` and
   `Quot.sound` only), and the nanoda check admits exactly these three as axioms of the export.
4. **Preservation.** The session hashed every tracked file of the parent commit (9,982 paths, among them its 822
   paths ending in `.lean`, every earlier report and every earlier evidence folder), the 9,261 tracked files of the
   113 inherited archive directories and the author's 1,514 untracked files before the work, and re-hashed all
   three lists after each phase and before the placement: unchanged each time, with no status entry under the 113
   directories (`orchestrator_checks/check_after_phase*_output.txt` and
   `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
   files that the commission names: as far as they are tracked paths of the parent, they lie in the list of 9,982,
   of which 1,321 lie under `docs/m6_*`. The comparison of the commit's tree with the parent's by path, mode and
   blob is made by the session after the commit and reported to the author; it cannot be in this folder.
5. **No stage evaluation.** None of the four new Lean files of the repository holds `#eval` or `#reduce`.
   The session's search of 00:39:57 lists the scratch folders it read, the subagent's scratch folder among them (35
   files ending in `.lean`, none with such a line). In those folders exactly three files ending in `.lean` hold such
   a line: copies written by the session's sample of the checker as inputs of the Python checker's text scan (the
   literal `(2 : Nat) + 2`, no stage), which refused each (cases U7, U8 and V2); no Lean process was given one of
   them (`orchestrator_checks/no_eval_check_output.txt`). That search did not read the 184 source files of the
   nanoda snapshot (step 1 of that check refuses a source in which a line begins with such a command) or folders
   made after it; it is repeated before the placement, and
   `orchestrator_checks/no_eval_check_before_placement_output.txt` lists what that run read and found. The driver's
   `KernelAudit.lean` and the subagent's inventory file each hold one `run_cmd`, the inherited drivers' way of
   reading the compiled environment: it runs the audit's own program over the declarations and evaluates no stage.
6. **What the kernel checks, and what it does not.** The kernel checks the two theorems and the 37 other constants of
   the two modules, with everything they depend on. It does not check the report: sections 4 and 5 of the report
   describe the two proofs in prose, and the only mechanical checks of that prose test citations, not deductions
   (`orchestrator_checks/cite_check_output.txt` and `orchestrator_checks/decl_cite_check_output.txt`, the session's,
   and the subagent's own under `subagent/report/`). The scope statements of the report's section 6 that are not
   conclusions of the two theorems rest on existing theorems (the session's examples C8 and C9 of item 7 close two of
   them). The session checked the two Lean theorems against the commission's two contracts; it did not re-derive the
   paper argument of `docs/m2_lower_row_separation_equality_case_report.md` §5, which the commission names as the
   proof guide.

## Failures and deviations, by party

- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 6
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): seven
  messages with more than one tool call (one in Phase 2 with two Edit calls on a scratch script; four in Phase 4,
  two with two Read calls each on the session's input files and two with two Edit calls each on its scratch
  template; one in Phase 5 and one in Phase 6, each with an Edit of a scratch script and a Bash call); one
  error-flagged tool result, in Phase 6 (03:27:32: a display command ended with exit code 127; by the subagent's
  hand-back it had named `cat` at a path where it is not), and no call that the harness refused; eleven
  commands that name a repository path in relative form (the five run commands of items 1 to 5, in Phase 3, where
  the brief allowed the scripts' documented form; four that only append log text, two in Phase 1, one in Phase 3
  and one in Phase 6; one state check of Phase 1 whose filter names the module directory; and one command of Phase
  6 that used the path of this folder's `subagent/` as a match string over its own staging map); one
  `python3 --version` without `-I` in Phase 2, which the Phase 2 brief prescribed in that form and which runs no
  script; no command without the leading `cd`, none with a second `cd`, no git mutation, no network command, no
  `rm`; two compactions of its context, in Phase 4 and in Phase 6 (the marks in its record are stamped 01:05:12
  and 03:22:21). Its three Write or Edit calls outside its scratch folder are on the two module files it was to
  write. Its own logs under `subagent/logs/` list its breaches and failed commands, among them some that these
  audits do not count. They list the same seven messages with more than one tool call; the two Read pairs of
  Phase 4 were entered on the session's finding (its conduct log, 02:32:10). They count the relative forms by
  another rule; section 9 of the report gives both counts as they stood when it was written. The placed copies of
  its logs end at 03:42:49, before its hand-back of Phase 6; what it logged after that is in its hand-backs.
- **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them:
  the list of Lean files for its declaration-locating tool was at first too wide and took in copies inside
  evidence archives, against its own rule, though nothing of such a file was displayed (item 2); a draft of a brief
  asked for "the one place where classical reasoning enters" where there are six (item 12, corrected before the
  brief was frozen); its listing of its own Lean processes missed two of seven until it was patched (item 14); a
  display command read its list of all archive files where its own rule names the tracked list (item 17); two of
  its own checks had defects that it found on reading their outputs again (items 22 and 23); the subagent's
  reading of Phase 5 showed four false sentences and fourteen inexact ones in the first versions of this README and
  of the commit message, all corrected before the placement (item 28); and its reading of Phase 6 had fifteen
  findings on the second versions and on the texts beside them, one of them material: the session's listing of
  what it places left out files that this README cites (item 33). The subagent's later readings, of changed
  passages only, are in its hand-backs from Phase 6b on; the first had one finding, on the session's review of the
  report's third version (item 36). The session's decisions on every finding of these readings are in
  `process/session_decisions_on_readings.txt`.
- **Decisions of the session that the commission's text does not settle:** the two modules in one new sibling
  directory and the names of the two theorems; that the second theorem keeps the hypothesis `u < v` (item 1 of the
  section above); the generated auxiliary whose name is not private, left as Lean made it (item 2 of the section
  above); a new focused driver under `scripts/plateau_south_support_side/`, modelled on the previous milestone's and
  counted among the commission's "focused evidence"; the reading of "outside every archive" as outside every
  inherited archive, so that the accepted verifier's run of record went into this folder; and the destinations of
  the four focused runs in scratch folders outside the repository, with byte copies placed here.

## Not in this folder

The export and the two mutated exports of the nanoda check and its control fixtures (their digests are in
`nanoda/manifests/exports_and_fixtures.sha256`); compiled files; the tampered copies of the controls and of the
session's sample; the session's state-check script, which holds the patterns by which it filters the author's
untracked entries, and its three baseline lists (the tracked list can be rebuilt from the parent commit; the digest
of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of the author's untracked
files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt` lists, each with its
reason. Among them: its status outputs, which name untracked files of the author; the inputs of
its controls and the files of the development destination (digest listings stand for them); the full listings of
its four `shasum -c` runs (summaries stand for them); the drafts and superseded templates of the report; and its
earlier staging trees.
