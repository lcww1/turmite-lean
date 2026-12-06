# Evidence — M2: lower-row separation, kernel-checked; the equality case v = u + ρ + 2, on paper

This folder belongs to the commit that adds it, on the branch
`lean/m2-lower-row-separation-equality-case-2026-12-06`, whose parent is
`487ffcd11f38bab625d25d65bd7c666d5d6701fd`. The commission is recorded verbatim in
`docs/m2_lower_row_separation_equality_case_instruction_verbatim.md`; the report is
`docs/m2_lower_row_separation_equality_case_report.md`. This README was written by the orchestrating session (Claude
Fable 5.2). It is the evidence manifest in words: the sources and their hashes, the commands that were run and their
results, who made each part, and what the checks do and do not show. `MANIFEST.sha256` beside it lists every file of
the milestone except itself: sha256, size in bytes, repository-relative path. Times are GMT on 2026-12-06.

## What the milestone adds

Two public theorems, with two private helpers and one auxiliary that Lean generated, in one new module,
`TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean`, kernel-checked by the pinned Lean 4.34.1.

- `topRight_cell_not_connected_lower_support`: for odd return indices `u < v` of the blank trajectory with
  `BlankReturnDataEq u v`, and for a PRESCRIBED cell `c` that is top-right in the half-open walk footprint between
  the return times of `u` and `v` (it lies in the footprint, no cell of the footprint lies above it and none to its
  right in its row): for every cell `y` in a row ≤ −1, every side `b` of `y` with `labelDifference u v ⟨y, b⟩ = 1`
  and every side `s` of `c`, the half-edges `⟨c, s⟩` and `⟨y, b⟩` are not curve-connected in the tiling of the stage
  field at `u`. It has no ρ and no `FirstSinglePass`, `SinglePass` or failed-slide hypothesis.
- `singlePass_support_side`: a cell `y` with `SinglePass u v ρ y` has a side `b` with
  `labelDifference u v ⟨y, b⟩ = 1`.

With the existing public theorem `topRight_cell_ne_first_contact` the first proves the commission's statement
contract; the second answers the commission's sentence on the support side and is not needed for the contract. The
whole contract, in the commission's notation, is closed in a Lean file that the session wrote before the module
existed (`orchestrator_checks/conform_orch.lean.txt`). The theorems are CONDITIONAL: they say nothing about whether
a pair with their hypotheses exists.

The report also holds two parts that are NOT kernel-checked: a paper corollary for the equality case
v = u + ρ + 2 (its section 5), conditional on that equality and on an earlier note's paper premise, and two
replacement passages for the parent audit `docs/m2_top_right_first_contact_shared_base_curve_audit.md` (its
section 6); the audit itself is unchanged. In the commission's words: "Existence of an actual pair, sharing for a
prescribed upper contact, and the general same-side case remain open. The argument supplies no base anchor,
terminal-pair exclusion or identification c★ = x."

A separate focused driver for the new declarations is added under `scripts/plateau_lower_row_separation/` (five
files). No existing file is changed: the accepted verifier `scripts/verify_parity.sh`, the F2/F3 driver
`scripts/plateau_slide_failure/` and the top-right-cell driver `scripts/plateau_top_right_cell/` are byte-identical
to the parent commit.

## Sources and their hashes

The seven files that were in place before the runs of record, as they are committed (lines, bytes, sha256):

| file | lines | bytes | sha256 |
|---|---|---|---|
| `docs/m2_lower_row_separation_equality_case_instruction_verbatim.md` | 62 | 12,447 | `6912325395e2c439d632f73900a5f85367447f6b80adf1f8b5818ebcf78b4e03` |
| `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean` | 164 | 12,445 | `b22d39e34bb106c2319cf2d593f03914e8ced3af2d47efeabc820d6be6d857df` |
| `scripts/plateau_lower_row_separation/KernelAudit.lean` | 81 | 5,454 | `9da54d28c4c18aea6ca328f4a7cbd765deb85cd474b499ba1a95abcfa6a10f31` |
| `scripts/plateau_lower_row_separation/TheoremStatements.lean` | 7 | 514 | `e2276e17c5d08357d9dc9d995556130cee290e5d8f1ed9455cb77f8888f08305` |
| `scripts/plateau_lower_row_separation/check_outputs.py` | 527 | 29,277 | `fbaf252c42816e3a7daf3ceba1400fb11c8ffe9d8a426b8fc83c86f781ca939f` |
| `scripts/plateau_lower_row_separation/expected_theorem_statements.txt` | 43 | 2,879 | `4981a0b6644f0e9155545b2ead58384c76c7b293e08bbb1a86862904c2206db8` |
| `scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` | 510 | 35,046 | `aeb95456f14cd8c222e696bcbfe5f03beee11e8977074831d49841925bf5011a` |

The module did not change after the session's nanoda check (12:18 to 12:21): at 13:16:40, after the runs of record,
the 180 source files of that check's isolated snapshot were byte-identical to the working tree
(`nanoda/step_outputs/root_and_source_checks_on_record_output.txt`). The module and the five driver files were
frozen before the runs of record (their digests are in `process/briefs/brief_phase3.md`) and re-hashed by the
session at 13:23:58, after the runs: unchanged (`process/briefs/brief_phase4.md` gives that listing). The snapshot
is listed with hashes in
`nanoda/manifests/snapshot.sha256`; its export (13,124,886 bytes, sha256
`0f224a03e2713dc7c85c42d069dd402545aa5707c97f64c9273e207e9fc9fed3`) is not committed, and its hash is in
`nanoda/manifests/exports_and_fixtures.sha256`.

## Commands and results

Items 1 to 5 were run from the repository root; the nanoda check of item 6 ran on its isolated snapshot in a
scratch folder (`nanoda/README.md`). All ran on the M2. Each command of items 1 to 5 was started under
`nice -n 19`; the scripts of item 6 start each Lean, exporter and nanoda process under `nice -n 19`
(`nanoda/scripts/common.py`, `nanoda/scripts/s02_build.py`). No two of these commands ran at the same time:
the session's listing from its copy of the subagent's record
(`orchestrator_checks/subagent_process_commands_output.txt`) shows fifteen Bash commands of the subagent that start
Lake, Lean, the verifier or a focused driver, seventeen starts in all, each start with `nice -n 19` in front, and each
command ended before the next began. Five of the fifteen were background calls (the repository build and the four
runs below); the listing takes the stamp of the completion notice as the end of such a call. One of the fifteen
belongs to its controls and starts the new driver three times (C15, C16 and C19); the driver refused each time
(`subagent/controls/results.txt`). The listing reads the subagent's Bash commands: a process started inside a script
file would not be seen by it. The session's listing of its own commands
(`orchestrator_checks/my_process_commands_output.txt`) shows seven that start Lean, Lake, the exporter or nanoda,
none in the background, each ended before the next began; the first of them also runs `lake env lean --version`. By
the stamps of the two records no command of one list falls inside a command of the other: the session's ran before
the subagent was launched (11:48), between the hand-back of its first phase and the start of its Phase 1b (12:17),
during its Phase 1b (12:18 to 12:21), a phase of text only in which, by the session's script audit of its record, it
ran no command with lean or lake as a command word, and after the runs of record, before its next phase was sent
(13:17).
Where a path is written `<scratch>`, the run's destination or capture file lay in a scratch folder outside the
repository, and byte copies are placed here. The four destinations were fresh: before the runs the subagent's
listings show that the new evidence folder and the three scratch destinations did not exist and that their scratch
parent was empty (`subagent/runs_of_record/p3_freshness.txt`); the new driver refuses a destination that exists
(control C15 in `subagent/controls/results.txt`).

1. **The accepted verifier, once** (the subagent's run, 13:07:37 to 13:11:19, exit 0, last line
   `verify_parity: PASS`):
   `EVIDENCE=docs/m2_lower_row_separation_equality_case_evidence nice -n 19 sh scripts/verify_parity.sh`.
   It wrote the fourteen files beside this README into this folder, which did not exist before; its captured output
   is `verify_parity_output.txt` (98,805 bytes, 1,182 lines). All fourteen are byte-identical to the same-named files
   at the root of `docs/m2_top_right_cell_first_contact_evidence/` as blobs of the parent commit, and the captured
   output equals that folder's `verify_parity_output.txt` (`orchestrator_checks/outputs_identity_check_output.txt`;
   the subagent's own comparison is under `subagent/`). The run also rewrote six tracked
   `scripts/*/TheoremStatements.lean` files with unchanged bytes. By modification times it wrote no other file
   outside `.git` and `.lake` and none under `.lake`; the check does not look inside `.git`
   (`orchestrator_checks/record_run_writes_check_output_run1.txt`).
2. **The F2/F3 focused driver, once** (the subagent's run, 13:12:23 to 13:12:37, exit 0, last line
   `verify_plateau_slide_failure: PASS`):
   `EVIDENCE=<scratch>/focused_f2_f3 nice -n 19 sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`.
   Its five outputs are placed in `focused_f2_f3/`, its captured output and its start and end files in
   `focused_f2_f3_run/`. All five are byte-identical to the same-named files of
   `docs/m2_top_right_cell_first_contact_evidence/focused_f2_f3/` as blobs of the parent commit.
3. **The top-right-cell focused driver, once** (the subagent's run, 13:13:03 to 13:13:12, exit 0, last line
   `verify_plateau_top_right_cell: PASS`):
   `EVIDENCE=<scratch>/focused_top_right_cell nice -n 19 sh
   scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh` (one line).
   Its five outputs are placed in `focused_top_right_cell/`, its captured output and its start and end files in
   `focused_top_right_cell_run/`. All five are byte-identical to the same-named files of
   `docs/m2_top_right_cell_first_contact_evidence/focused/` as blobs of the parent commit.
4. **The new focused driver, once** (the subagent's run, 13:13:35 to 13:13:42, exit 0, last line
   `verify_plateau_lower_row_separation: PASS`):
   `EVIDENCE=<scratch>/focused_lower_row_separation nice -n 19 sh
   scripts/plateau_lower_row_separation/verify_plateau_lower_row_separation.sh` (one line).
   Its five outputs — the new theorems' checks, recorded apart from the inherited ones — are the toolchain record,
   the kernel dependency audit of every constant that the new module defines (the transcript), the identity stream
   with exact kernel identities and dependencies, the table of kinds and defining modules, and the captured
   signatures; they are placed in `focused/`, the run's captured output and its start and end files in
   `focused_run/`. The audit finds 5 constants, all theorems: the 2 public theorems, 2 private helpers and 1
   auxiliary that Lean generated (`topRight_cell_not_connected_lower_support._proof_1_1`), all defined by
   `TopRightCell`; only `propext`, `Classical.choice` and `Quot.sound` occur as axiom dependencies; the captured
   signatures equal `scripts/plateau_lower_row_separation/expected_theorem_statements.txt` byte for byte.
   By modification times the three focused runs of items 2 to 4 wrote no file in the repository outside `.git`
   (none outside `.git` and `.lake`, none under `.lake`); the check does not look inside `.git`
   (`orchestrator_checks/record_run_writes_check_output_runs2to4.txt`).
5. **The session's statement checks.** `orchestrator_checks/targets_fixed.lean.txt` (the two propositions, fixed
   before the first brief) and `orchestrator_checks/conform_orch.lean.txt`, each elaborated once with
   `nice -n 19 lake env lean <file>` (11:48:48 to 11:48:51 and 12:17:14 to 12:17:18, both exit 0). The second holds
   eight `example`s, all accepted: the two fixed propositions closed verbatim by the two theorems; the commission's
   WHOLE contract in the commission's notation (`TopRight`, `t`, `F`, `T`, `δ` as local abbreviations), closed by
   the existing `topRight_cell_ne_first_contact` and the new theorem for the same cell; that contract at ρ = 4; the
   contract with `4 ≤ ρ` and `¬ BlankReturnDataEq (u + 2) (v + 2)` as further hypotheses, neither used; the
   separation at the boundary rows `c.2 = 0` and `y.2 = -1`, closed by the first new theorem alone; the support
   side from `SinglePass`; and the two new theorems together. To re-run one of them, copy the `.lean.txt` file to a
   name ending in `.lean` outside `docs/` and elaborate it.
   The subagent's own conformance file (seven `example`s under the labels (i) to (v); elaborated 12:08:12 to
   12:08:15, exit 0, by its steps log) and its output are `subagent/phase1/conform.lean.txt` and `conform_out.txt`.
6. **The session's exporter and nanoda check** (12:18:33 to 12:21:21; commands and scripts in `nanoda/`):
   `Checked 3310 declarations with no errors`; its 5 export roots, its inventory, the new driver's audit and the
   subagent's inventory of its first phase (`subagent/phase1/inventory_out.txt`, written before the roots file:
   `nanoda/step_outputs/roots_vs_phase1_inventory_output.txt`) name the same 5 constants.
   `nanoda/README.md` gives method, controls and limits. It is independent of Lean's kernel in implementation; it is
   not an independent party's check. After the runs of record the session also compared, with one `lean --run`
   process of the pinned binary (13:17:11 to 13:17:19, exit 0: `nanoda/step_outputs/olean_compare_times.txt`), the
   compiled module of the repository's build with the one of its own fresh build: 5 constants in both, all 5 with
   identical type, value and remaining data. The two compiled files differ as bytes
   (`orchestrator_checks/olean_bytes_compare_output.txt`).

The subagent's builds, by its steps log (`subagent/logs/steps_log.txt`; the captured outputs are under
`subagent/phase1/`): a first compilation of the module with `lake env lean` (12:03:38 to 12:03:41, exit 0); the
explicit module build `lake build TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` (12:04:16 to
12:04:18, exit 0, `Build completed successfully (181 jobs).`); a last explicit compilation of the module as it is
committed (12:04:37 to 12:04:39, exit 0); and the repository build `lake build` (started 12:04:52, exit 0,
`Build completed successfully (35 jobs).`). That each of the four was started under `nice -n 19` is the session's
listing of the subagent's commands (above); the steps log says it for three of them and is silent on the module
build. The repository build's output has two lines, that one and the exit line, and names no module. The
repository's root file `TurmiteLean.lean` has no occurrence of `Highways` (the session's count), and the default
target of the Lake file is `TurmiteLean`. What compiles the new module is therefore the explicit module build, the
two explicit compilations, the focused driver and the session's fresh build of the nanoda check.

## Who did what

- **The author** issued the commission as one pasted text.
- **The subagent** (Claude Opus 5.5, one agent for the whole milestone, briefed phase by phase) wrote the module, the
  five driver files and the report, ran the builds, the driver's development run and controls and the four runs
  above, and read the session's note and texts. Its files are under `subagent/` and `process/subagent_staging/`; the
  captured outputs and the start and end files of its four runs are in `verify_parity_output.txt`, `parity_run/`,
  `focused_f2_f3_run/`, `focused_top_right_cell_run/` and `focused_run/`.
- **The orchestrating session** fixed the two statements before the first brief, wrote the briefs, read the module
  in full and the driver as a difference against its model, wrote its own note on the paper parts before the
  subagent's text on them existed and read the subagent's text against it, ran its own checks (above and below),
  created the branch, placed the verbatim record, wrote this README, `nanoda/README.md`, the manifest and the commit
  message, and placed the files of this folder other than the fourteen. It wrote no part of the module, of the
  driver or of the report; its Lean files are the statement checks of item 5 and the helper programs of the nanoda
  check (`nanoda/scripts/`), and its findings on the report's versions are among the inputs of the briefs.

## The parts of this folder

- **The fourteen files beside this README** (`toolchain.txt`, six pairs `*kernel_axiom_audit.txt` /
  `*theorem_statements.txt`, `plateau_terminal_sliding_kernel_identities.txt`): item 1 above.
- **`focused/`, `focused_run/`**: item 4, the new theorems' own evidence. **`focused_f2_f3/`,
  `focused_f2_f3_run/`**: item 2. **`focused_top_right_cell/`, `focused_top_right_cell_run/`**: item 3.
  **`parity_run/`**: the start and end files of item 1.
- **`nanoda/`**: item 6.
- **`orchestrator_checks/`** holds the session's other checks:
  the state check after each phase (`check_after_phase*_output.txt`) and before the placement
  (`check_before_final_placement_output.txt`) and the digest of the private baseline list
  (`untracked_list_digest.txt`); the fixed statements and their conformance (`targets_fixed.lean.txt`,
  `targets_fixed_out.txt`, `conform_orch.lean.txt`, `conform_orch_out.txt`, `pp_compare_output.txt`, the two
  `signatures_vs_targets_output_*.txt`); the comparison of the driver with its model
  (`driver_vs_model_output.txt`); the session's sample of the driver's checker (`my_checker_sample_lrs.py`,
  `my_checker_sample_output_1.txt`) and its own run of the checker on the run of record
  (`my_checker_run_on_record_output.txt`); the checks of the four runs (`outputs_identity_check_output.txt`, the two
  `record_run_writes_check_output_*.txt`); the byte comparison of the two compiled module files
  (`olean_bytes_compare_output.txt`); the listing, from the session's copy of the subagent's record, of the
  subagent's commands that start Lake, Lean, the verifier or a focused driver
  (`subagent_process_commands_output.txt`) and the like listing of the session's own commands
  (`my_process_commands_output.txt`); the listing of the session's commands that name its nanoda work folder
  (`my_nanoda_folder_calls_output.txt`); the subagent's commands that name a repository path in relative form, by
  phase (`relative_paths_by_phase_output.txt`); the text of the one tool result of the subagent's record that the
  harness refused (`error_results_phase4_output.txt`); the compaction marks in the session's copies of the subagent's
  record, beside the stamps of the messages that started or resumed it, of its hand-back calls and of the tool calls
  on either side of each mark (`subagent_compaction_marks_output.txt`); the searches for `#eval` and `#reduce`
  (`no_eval_check_output.txt` and, before the placement, `no_eval_check_before_placement_output.txt`); the session's
  own note on the paper parts, written before the subagent's text on them existed (`session_note_lrs.md`), and its
  findings on the subagent's first text (`findings_on_paper_v1.md`); the session's citation check of the report
  (`cite_check_output.txt`) and its mechanical check of the report's text (`main_text_check_output.txt` for the
  report as placed, `main_text_check_output_v*.txt` for earlier versions); and the checks of the subagent's staging
  trees (`check_subagent_stage_*_output.txt`). The scripts that made these outputs are in this folder or in
  `process/`; the state-check script is not placed (last section).
- **`process/`** holds how the work went:
  the briefs with their input files (`briefs/`; among them the session's figures and their addenda, its reviews of the
  report's first three versions and the versions of this README, of `nanoda/README.md` and of the commit message that
  the subagent read), the session's messages to the subagent (`messages_to_subagent.txt`), its clock
  (`orchestrator_clock.txt`), its script audits of the subagent's record (`orchestrator_transcript_audits.txt`), its
  own failure list (`my_failures.txt`), its decisions on the subagent's readings of its texts
  (`session_decisions_on_readings.txt`), the bodies of the subagent's hand-backs from its stop in Phase 4 on, taken
  by script from the session's record (`subagent_handback_*.txt`: from that stop on they are where its findings on
  the session's texts and its decisions on the session's findings stand), the subagent's records of its staging
  (`subagent_staging/`: its list of the files it did not place, with reasons, its map and its manifest), the scripts
  the session used and the commit message (`commit_message.txt`). These files end with the placement. After it the
  subagent's check of the placed tree had two findings, one on a sentence of the commit message and one on a sentence
  of this README's last section. The session then changed that sentence of the commit message (now its fifth version)
  and three passages of this README (now its seventh version: the sentence found, this passage and one clause of the
  bullet on the subagent below) and wrote `MANIFEST.sha256` anew. No other file of this folder was changed or added
  after the placement, so `briefs/` holds neither of these two versions. The subagent's check of the placed tree, its
  reading of these changes, the commit and the session's checks after it are reported to the author and cannot be in
  this folder.
- **`subagent/`** holds
  the subagent's logs (`logs/`: its steps, clock, conduct and failures; each placed copy is closed by a line that
  says where it ends), the build and compile logs, conformance files, inventory and source scan of its first phase
  (`phase1/`), its first text on the paper parts, written before it saw the session's note, with its drafts and its
  quotation check (`phase1b_paper/`), the driver's development (`driver_development/`: the generator, the
  replacement list, the differences against the model, the development run), the controls (`controls/`), the tables
  and notes of its four runs (`runs_of_record/`), across `phase4/` and the folders of the later phases its staging
  scripts, the digests of its state checks, from `phase5/` on its checks of the file names in the session's texts
  and, in `phase6b/`, its differences between the second and third versions of two of the session's texts (this
  README and the commit message), and under `report/` how the report was built (the assembler and the last
  version's template, the claims script and list, the quotation and word-count checks, the earlier versions that
  the session's reviews cite by line, the differences between versions, and its comparison of sections 5 and 6 of
  the second and third versions). In three places a file whose name ends in `_summary.txt` stands for the full
  listing of one of its `shasum -c` runs over the tracked list, which is not placed.

## What the checks show, and their limits

1. **The statements prove the commissioned contract.** The commission fixes the contract, not the statements; the
   two statements are the session's. The session wrote the two propositions before the first brief and
   elaborated them against the baseline sources; each is closed, verbatim, by the subagent's theorem of the agreed
   name; the commission's contract in the commission's own notation is closed by the existing theorem and the new
   one; the printed types equal the printed targets; and the signatures that the focused driver captured equal the
   targets after the normalisation that `signatures_vs_targets_lrs.py` states. The driver pins those signatures byte
   for byte to `scripts/plateau_lower_row_separation/expected_theorem_statements.txt`; this pin trusts the expected
   file, which is fixed by the commit and by the session's comparison with its targets. The commission says "Publish
   a theorem"; two public theorems, the second for its sentence "Show how SinglePass supplies some support side at y
   from its mask conjunct.", are the session's decision.
2. **The public surface is the two theorems.** The driver's source scan rejects, outside comments and string
   literals, the declaration and command words on its list (`def`, `abbrev`, `instance`, `structure`, `inductive`,
   `class`, `opaque`, `notation`, `macro`, `syntax`, `elab`, `attribute` and the others that the head of
   `check_outputs.py` lists) and every public theorem whose name is not one of the two targets' short names. It is a
   lexical test against lists, not a Lean parser: a command on none of its lists is not recognised by it. A constant
   that such a command declared would still be audited by defining module, and check W9 admits, besides the targets,
   only private declarations of the namespace (theorems, or definitions, which it would report: it reports none) and
   constants whose name extends one of these by exactly one component of the shape `_proof_i_j`. One such auxiliary
   exists here and its name is NOT private (`topRight_cell_not_connected_lower_support._proof_1_1`): Lean generated
   it, the session accepted it, and it is audited, exported and checked like the other four. The session's sample
   of the checker (62 cases, 61 as wanted) found one limit of the scan, inherited from the model driver: it passes a
   public theorem of a target's short name inside a nested namespace (case U10); the audit record of such a
   declaration is refused (case N5). The subagent's controls show a second limit: the scan passes a copy of the
   module in which one target is private (control C17a); the checker refuses the outputs that such a module would
   give (W10 and W4: controls C17b and C17c, `subagent/controls/results.txt`). The driver reports the numbers of
   private declarations and auxiliaries (2 and 1) and does not pin them; the same 5 names are the roots of the
   nanoda check.
3. **Exclusions.** In the module the same scan rejects the whole words `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe` and `implemented_by` and the strings `#eval`, `#reduce`, `#compile`, `run_cmd`, `run_elab`, `run_meta`,
   `builtin_initialize` and `set_option` anywhere in the text, comments included; it passed in the run of record
   (`focused_run/focused_run_output.txt`). The kernel audit of the 5 constants finds no axiom dependency outside
   `propext`, `Classical.choice` and `Quot.sound`, and the nanoda check admits exactly these three as axioms of the
   export.
4. **Preservation.** The session hashed every tracked file of the parent commit (9,510 paths, among them its 819
   paths ending in `.lean`, the parent audit, every earlier report and every earlier evidence folder), the 8,797
   tracked files of the 112 inherited archive directories and the author's 1,514 untracked files before the work,
   and re-hashed all three lists after each phase and before the placement: unchanged each time, with no status
   entry under the 112 directories (`orchestrator_checks/check_after_phase*_output.txt` and
   `orchestrator_checks/check_before_final_placement_output.txt`). The session did not single out the frozen M6
   files that the commission names: they are tracked paths of the parent (1,321 lie under `docs/m6_*`) and so lie in
   the list of 9,510. The comparison of the commit's tree with the parent's by path, mode and blob is made by the
   session after the commit and reported to the author; it cannot be in this folder.
5. **No stage evaluation.** None of the three new Lean files of the repository holds `#eval` or `#reduce`.
   The session's search of 13:17:31 lists the scratch folders it read, the subagent's scratch folder among them (15
   files ending in `.lean`, none with such a line). In those folders exactly three files ending in `.lean` hold such
   a line: copies written by the session's sample of the checker as inputs of the Python checker's text scan (the
   literal `(2 : Nat) + 2`, no stage), which refused each (cases U7, U8 and V2); no Lean process was given one of
   them (`orchestrator_checks/no_eval_check_output.txt`). That search did not read the 180 source files of the
   nanoda snapshot (step 1 of that check refuses a source in which a line begins with such a command) or folders
   made after it; it is repeated before the placement, and
   `orchestrator_checks/no_eval_check_before_placement_output.txt` lists what that run read and found.
6. **What is not kernel-checked.** Sections 5 and 6 of the report are paper texts. The corollary of section 5 rests
   on the hypotheses of an admissible pair (odd u < v, `BlankReturnDataEq u v`, `FirstSinglePass u v ρ`) with the
   equality v = u + ρ + 2, on the new theorem `topRight_cell_not_connected_lower_support` (kernel-checked),
   on statements of existing declarations that were read and not re-proved, on new paper deductions, and on the
   paper premise of an EARLIER note (`docs/m2_rho_ge_four_audit_corrections_note.md`, its §1) — δ(q★) = 1 for the
   south half-edge of the top-right cell, with that cell's mask membership and south–west arc — which this
   milestone cites and does not re-derive; the report states under which hypotheses that premise was written.
   The only mechanical checks of those paper steps test citations, not deductions. They are the quotation checks
   (`orchestrator_checks/cite_check_output.txt`, the session's, and the subagent's own under `subagent/report/`),
   which test that each quoted clause stands in the named line, and the session's check of 36 declaration citations of
   sections 4, 5 and 6 in the report's first version (the number it checked, not a count of all), each for whether the
   cited line holds the named declaration; that check is reported in
   `process/briefs/phase5/session_review_of_main_text_v1.txt`, and its output was displayed and not kept as a file.
   Two further mechanical checks read no step: they show only that the text of sections 5 and 6 did not change from
   the report's second version on. They are the subagent's comparison of those sections in the second and third
   versions and its difference between the third and fourth versions (under `subagent/report/`), and the digests of
   the session's own extracts (`process/briefs/phase6b/session_review_of_main_text_v3.txt` for the second and third
   versions, item S'' of `process/briefs/phase6c/session_figures_addendum_4.txt` for the fourth). Beyond
   these the folder holds readings by the two parties, which are not proofs: the session's own note on these parts
   (`orchestrator_checks/session_note_lrs.md`), its findings on the subagent's first text
   (`orchestrator_checks/findings_on_paper_v1.md`), its reviews of the report's first and second versions
   (`process/briefs/phase5/session_review_of_main_text_v1.txt` and
   `process/briefs/phase6/session_review_of_main_text_v2.txt`, which reads the new sentence of the report's 6.2
   against the parent audit) and the subagent's findings on the session's note
   (`process/subagent_handback_phase4_stop.txt`).

## Failures and deviations, by party

- **The harness** refused one tool call of the subagent: at 13:31:05, in Phase 4, its Write of a file for its
  findings on the session's note, with the text "Subagents should return findings as text, not write report files.
  Include this content in your final response instead." (`orchestrator_checks/error_results_phase4_output.txt`). The
  subagent stopped, did not retry and returned the content in its hand-back
  (`process/subagent_handback_phase4_stop.txt`). The session accepted the content as delivered, withdrew the two
  files it had asked for and asked for no file of that kind afterwards: from then on the subagent's findings on the
  session's texts and its decisions on the session's findings came back as text in its hand-backs
  (`process/briefs/brief_phase4b.md`).
- **The subagent**, by the session's script audits of its record up to the hand-back of Phase 5
  (`process/orchestrator_transcript_audits.txt`, which continues to the last hand-back before the placement): three
  messages with more than one tool call, all Edit calls on files of its scratch folder (five in Phase 1b, two in
  Phase 4b, two in Phase 5); three error-flagged tool results (the refused Write above; one Bash call at 14:26:51
  in Phase 4b; one at 15:21:20 in Phase 5); six commands that name a repository path in relative form (two log
  lines in Phase 1; the four run commands of Phase 3, which the brief excepted); one `python3 --version` without
  `-I` in Phase 2, which runs no script; no command without the leading `cd`, none with a second `cd`, no git
  mutation, no network command, no `rm`. From there to the hand-back of Phase 6d the same audits add two error-flagged
  results (an Edit that changed nothing, 15:54:43, in Phase 6; a Bash call at 17:01:35 in Phase 6d) and two messages
  with two tool calls each (two Write calls in Phase 6c; an Edit and a Bash call in Phase 6d; every Write and Edit on
  a file of its scratch folder), and nothing else of these kinds; for Phase 6e, the last before the placement, the
  audits file and the subagent's hand-back of that phase are the record. Its own logs under `subagent/logs/` list its
  breaches and failed commands, among them some that these audits do not count; section 9 of the report sets the two
  side by side up to Phase 5. The placed logs end at 16:11:09, in Phase 6b; what the subagent reported later stands in
  its hand-backs.
- **The subagent's compactions.** By the marks in the session's copies of the subagent's record
  (`orchestrator_checks/subagent_compaction_marks_output.txt`) its context was compacted twice up to its hand-back of
  Phase 6c: at 13:52:05, in Phase 4b, and at 16:24:50, in Phase 6c, after the session's message for that phase had
  reached it (16:22:52) and before its first tool call of the phase (16:25:36). Its hand-back of Phase 6c
  (`process/subagent_handback_phase6c.txt`, items 0 and 6) dates the second compaction into Phase 6b, before its
  hand-back of that phase (16:11:51), and on that ground calls two statements of that hand-back false: its "No
  compaction" and its "None of any kind" for failures, breaches and harness displays. The record contradicts this: the
  copy taken after the Phase 6b hand-back holds one mark only, and in the later copy no tool call lies between that
  hand-back and the second mark. The session put this to the subagent, with the listing, in the brief of Phase 6d
  (`process/briefs/phase6d/brief_lrs_phase6d.md`). In its hand-back of that phase
  (`process/subagent_handback_phase6d.txt`, item 0) the subagent accepts the dating by the stamps, lists the sentences
  of its Phase 6c hand-back that it withdraws, and says that the two statements of its Phase 6b hand-back stand.
- **The session**: `process/my_failures.txt` lists its own failures, slips and corrections in order. Among them: a
  read-only search with a wildcard over the top-level Lean files, against its own rule (item 2); a wrong sentence
  about its own note in its findings file, found by the subagent (items 9 and 17); a display command that a
  built-in check of the harness refused (item 18); a sentence of its figures that said more than was true and
  that the report's first version took over (item 21); and a word limit for the report that it stated in two ways
  that do not agree (item 25).
- **Decisions of the session that the commission's text does not settle:** two public theorems, where the
  commission says "Publish a theorem" (item 1 above); the first of them for a prescribed top-right cell, which the
  commission allows ("A public theorem for a prescribed top-right cell is equally suitable."); the generated
  auxiliary, whose name is not private, left as Lean made it (item 2 above); a new focused driver under
  `scripts/plateau_lower_row_separation/`, modelled on the previous milestone's; the destinations of the three
  focused runs in a scratch folder outside the repository, with byte copies placed here; and, after the harness's
  refusal, the acceptance of the subagent's findings as text.

## Not in this folder

The export and the two mutated exports of the nanoda check and its control fixtures (their digests are in
`nanoda/manifests/exports_and_fixtures.sha256`); compiled files; the tampered copies of the controls and of the
session's sample; the session's state-check script, which holds the patterns by which it filters the author's
untracked entries, and its three baseline lists (the tracked list can be rebuilt from the parent commit; the digest
of the private list is in `orchestrator_checks/untracked_list_digest.txt`); the names of the author's untracked
files. Of the subagent's scratch files, those that `process/subagent_staging/left_out.txt` lists, each with its
reason. Among them: its status outputs, which name untracked files of the author; the inputs of its controls and the
files of the development destination (digest listings stand for them). Also not here, and not named by that list: the
files the subagent made after its staging tree was fixed (16:11:09), among them its later logs, its differences of the
session's later texts, the digests of its later state checks, the files of its check of the placed tree and further
status outputs, which name untracked files of the author; what matters of them stands in its hand-backs, of which
those up to Phase 6e are in `process/`.
