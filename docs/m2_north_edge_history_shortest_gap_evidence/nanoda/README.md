# Focused exporter and nanoda check of the two north-edge history modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-10, one Lean, exporter or
nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for the comparison of
compiled module files, inside the session's shell script). The eight steps ran as one chain, TWICE
(`step_outputs/s01_to_s08_run_command.txt` holds the two commands):

- a first run between 23:02:53 and 23:05:35 GMT, on the two modules as the subagent first handed them back
  (`step_outputs/s01_to_s08_first_run_on_the_bytes_of_handback_1_output.txt`);
- THE RUN OF RECORD between 23:16:35 and 23:19:15 GMT, on the final bytes, which are the committed ones
  (`step_outputs/s01_to_s08_run_of_record_output.txt`). Between the two runs the subagent made three edits of
  documentation comments on the session's instruction (the report states them); no statement and no
  proof changed. The two runs' exports have the same sha256, and their result lines agree apart from times.

Every figure below is the run of record's, and the files of this folder other than the first run's output are its
files. Each step started after the exit of the one before it. Each chain ran while the subagent was idle: the first
after its first hand-back and before the session's next message to it (hand-back stamped 23:01:24 GMT in the copy
of its record; the session's next message 23:10:36), the run of record after its hand-back of the documentation
edits and before the session's next message (23:14:53; 23:21:06). Later checks are placed here too: the comparison
of the roots with the subagent's own inventory (23:30:20 and 23:46:52), the row-by-row comparison with the
declarations table of the focused driver's development output (23:38:30) and of its run of record
(23:54:53), the root and source check against the driver's development output (23:38:30) and against its
run of record (23:54:53 GMT) and the comparison of compiled module files (23:56:56 to 23:57:03 GMT). Those are text
comparisons that start no Lean process, except the comparison of compiled module files, which ran while the
subagent was idle,
after its hand-back of Phase 3 (stamped 23:53:00 GMT in the copy of its record) and before the session's next message
to it (2026-12-11 00:07:14 GMT). The session's process calls are set beside the subagent's working windows in
`../orchestrator_checks/cross_overlap_output.txt`.

The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
exporter); the check is NOT independent of this session, which also fixed the statements and directed the work,
nor of Lean's elaborator and of the exporter: the reviewed lean4export writes the export from the environment that
Lean compiled. It
covers the new declarations and their dependency closure, exported from an isolated snapshot of the final sources
and checked by the pinned nanoda with controls; the export roots are reconciled with inventories made by other files
than this check's — the subagent's own, first made before this check ran and blind to it, and the focused driver's,
which was not blind to this check's counts. It covers nothing else.

## Result

**nanoda: `Checked 3698 declarations with no errors`** (exit 0, empty standard error).

- The 3,698 declarations are the complete dependency closure of the 18 constants that the two modules
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/ColumnHistory.lean` and
  `TurmiteLean/Highways/PlateauNorthEdgeHistory/GapThreeCriterion.lean` define. By defining module (step 8): those 18
  (all theorems; 16 with private names); 5 constants of the all-gap-sharing module `VisitCriterion` (the other
  module of that milestone, `NextLapSharing`, is not in the import closure); 53 of the two first-contact-visit-count
  modules (`ShortestGap` 22, `VisitCount` 31); 28 of the plateau first-contact modules (`Bounds` 6, `Contact` 12,
  `LocalLaws` 5, `StoppedShadow` 5); 7 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two modules of
  the end-strip milestone in the closure (the class "plateau end-strip modules" of the summary); 24 of the
  top-right-cell module (`PlateauTopRightCell.FirstContact`); 5 of the lower-row-separation module
  (`PlateauLowerRowSeparation.TopRightCell`); 27 of the south-support-side module
  `PlateauSouthSupportSide.SouthSide` (none of that milestone's other module, `SharedBaseCurve`, which is in the
  import closure); 1,130 constants of other modules of this project (the library); and 2,401 constants of Lean's
  core library. By kind: 2,121 theorems, 1,175 definitions, 119 inductive types, 154 constructors, 121 recursors, 4
  quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3698 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: TWO mutation controls, one for each public theorem. In each, ONE record of
  the export is changed (the theorem is given its own statement expression as its body) and nothing else (one
  line of 516,154 differs, in the body index only). Each mutated export was rejected with exit 101 on the same
  assertion:
  a type error found by the checker. The unmutated export's sha256 was the same after each. The file
  `step_outputs/s01_to_s08_run_of_record_output.txt` (the lines after each `s07` mark) and `controls/` hold these
  figures:

  | public theorem | mutated line | wall time |
  |---|---|---|
  | `topRight_cell_even_and_south_history_eq_north_history` | 487,834 | 0.997 s |
  | `topRight_cell_visit_iff_north_history_odd_of_gap_three` | 516,154 | 0.949 s |

  The second wall time equals that of the main check (step 4 below). It is no copy: each figure is the `wall_s` of
  its own log, `logs/control-mutated-topRight_cell_visit_iff_north_history_odd_of_gap_three.json.txt` and
  `logs/focused-check.json.txt`.

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 18 (`coverage/source-declarations.jsonl.txt`), all theorems, no definition. `ColumnHistory`
  defines 10: the public theorem `topRight_cell_even_and_south_history_eq_north_history`, six private helper
  theorems and three auxiliary theorems that Lean generated under a private helper's name
  (`south_history_eq_north_history_of_even._proof_1_1`, `topRight_cell_unique._proof_1_1` and
  `topRight_cell_unique._proof_1_2`). `GapThreeCriterion` defines 8: the public theorem
  `topRight_cell_visit_iff_north_history_odd_of_gap_three`, four private helper theorems and three auxiliary
  theorems that Lean generated under a private helper's name (`south_history_one_of_visit._proof_1_1`,
  `south_history_zero_of_not_visit._proof_1_1` and `south_history_zero_of_not_visit._proof_1_2`). All 18 are safe
  and all 18 are export roots (`coverage/focused-roots.txt`).
- **Closure of each public theorem** (`coverage/focused-summary.json`):
  `topRight_cell_even_and_south_history_eq_north_history` 3,573 declarations, with 10 of the 18 new constants among
  them; `topRight_cell_visit_iff_north_history_odd_of_gap_three` 3,698, the whole export, with all 18: its proof
  applies the first theorem.
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_north_edge_history/`) lists, with its own Lean file, every constant whose defining module has
  the prefix `TurmiteLean.Highways.PlateauNorthEdgeHistory`. The names of its audit transcript in the run of record
  are the same 18 as the export roots (`step_outputs/extra_root_and_source_checks_on_record_output.txt`), and the
  defining module and the kind in each of the 18 rows of its declarations table equal this check's inventory
  (`step_outputs/rows_vs_inventory_output_record.txt`: 0 differing rows). The driver was written after this check,
  and its brief gave the counts (see "Order of the work").
- **Agreement with the subagent's own inventory.** The subagent listed the modules' constants with its own Lean
  file in its first phase (`../subagent/phase1/inventory_out.txt`, last modified 22:56:20 GMT, before this check's
  first run began at 23:02:53) and again after its documentation edits (`../subagent/phase1/inventory_out_2.txt`,
  23:13:14; the two outputs differ in their last line alone, which holds the time). The session compared each with
  the run of record's inventory by script: 18 names on each side, equal as sets, the same kind and defining module
  for every name (`step_outputs/inventory_compare_output_phase1.txt` and
  `step_outputs/inventory_compare_output.txt`). The first of the two was made blind to this check; the second was
  made after the session had told the subagent this check's count of 18.
- **Excluded compiler helpers: none.** The modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 196 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 196 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the two snapshot files that are not tracked at the baseline are
  the modules of this milestone (`ColumnHistory.lean`, sha256 `ab44878d…74c2`; `GapThreeCriterion.lean`, sha256
  `705758a9…b0b6`). Checked at 23:38:30 GMT and again at 23:54:53 GMT, after the eight runs of record
  (`step_outputs/extra_root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The two module files that Lake built in the repository and the
  two of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (23:56:56 to 23:57:03 GMT). The program reads the files with `Lean.readModuleData`; it imports the `Lean`
  library only, loads no module of the project into an environment and computes no stage. Each pair of files defines
  the same constants with identical types, values and remaining data — `ColumnHistory` 10 of 10,
  `GapThreeCriterion` 8 of 8 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`). The two files of each pair
  differ as bytes (194,472 against 194,424 bytes and 193,328 against 193,280;
  `../orchestrator_checks/olean_bytes_compare_output.txt`): the comparison is of their constants, not of the files.
- **Export hash.** 28,212,748 bytes, 516,154 lines, 486,216 expression records, sha256
  `af4cc15c562bd445b7832abe4ff7b9a33369e7cc6571594544fa600cbfe14c5e` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 196-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 78 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.
- The check is of the two theorems as stated. Whether a pair of returns with their hypotheses exists is no part of
  it; neither is whether either conjunct of the first theorem's conclusion could fail without its hypotheses, nor
  whether either side of the second theorem's equivalence holds at any pair; and neither is any statement of the
  report that is not a Lean declaration — among them the report's two corrections to the paper audit, which are
  prose supported by cited declarations.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the eleven earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence`, `docs/m2_plateau_mask_arcs_slide_failure_evidence`,
  `docs/m2_top_right_cell_first_contact_evidence`, `docs/m2_lower_row_separation_equality_case_evidence`,
  `docs/m2_south_support_side_shared_base_curve_evidence`,
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence` and
  `docs/m2_all_gap_visit_criterion_next_lap_sharing_evidence`. None of them was rerun in this milestone. The
  list of the session's own recorded tool calls whose input names a path in one of these `nanoda/` folders, or the
  committed record of the reviewed audit, is `../orchestrator_checks/my_nanoda_folder_calls_output.txt`:
  each listed call is a Write or an edit of a text of the session that names such a path (this README, its drafts
  and the values filled into them), a command that displays or searches one of those texts, or the one
  `git ls-tree --name-only` query of 23:45:54 GMT on the README path of the previous milestone's folder (a query
  for a name; no content). No listed call displays the content of a file of one of these folders.
  None of them can cover the declarations of this milestone, which did not exist then. Of the Codex record, this
  check uses only the committed manifests named under "Method", against which it pins the three executables
  (lean4export, nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 196 modules (twice) and the check of 3,698
  declarations (twice). The 5 constants of `VisitCriterion`, the 53 of the first-contact-visit-count modules, the 28
  first-contact constants, the 7 of `Shadow`, the 24 of the top-right-cell module, the 5 of the
  lower-row-separation module, the 27 of `SouthSide`, the 1,130 library constants and the 2,401 core constants were
  checked here as dependencies of the new roots; whether an earlier check covered each of these constants was not
  examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts_neh.py`) from
the driver of the previous Lean milestone (the all-gap visit criterion), which the session took from its scratch
files of that milestone; the adaptation adds one class of defining modules, the previous milestone's two modules, so
that records they define are counted by name (this closure holds 5, all of `VisitCriterion`). The scripts placed
here are those of the run of record. The copy of the script folder that the first run used differs from them in one
line, the name of the workspace folder. Of the reviewed audit's own scripts, eleven are
hashed against the committed manifest at step 1, and one of the eleven, the comparator, is run unmodified at step 6;
the session's scripts start none of the other ten (the head of `scripts/common.py` says that the driver never runs a
script of the reviewed audit directory: that sentence does not hold for the comparator). The two reviewed
executables and the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). Files of this folder therefore hold
absolute paths of the machine on which the check ran (the repository, the session's scratch workspace, the review
directory, the toolchain directory): 25 of its 91 files as staged in a trial of 2026-12-11 — the six of `configs/`,
ten of `logs/`, `manifests/tools.sha256`, five of `scripts/` and three of `step_outputs/`. They are kept as the run
wrote them. The session's privacy counts were taken on that trial tree in six classes (exact paths of the
author's untracked files; exact names of the author's untracked entries; paths under a directory entry of the
author's; the subagent's agent id; strings shaped like an e-mail address; pasted-content tags that carry an id):
none of the six occurs (`../orchestrator_checks/privacy_counts_nanoda_trial_output.txt`); an absolute path is not
one of those classes. All are pinned against the manifests
COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
checked at step 1 and again at the end of step 6 (`manifests/tools.sha256` and the lines of the two steps in
`step_outputs/s01_to_s08_run_of_record_output.txt`). No toolchain or dependency was updated. Times below are those
that the chain's own command wrote into that output file, one before each step; wall times are those of the steps'
own lines.

1. **Snapshot** (`s01_snapshot.py`, 23:16:35): the two modules of the working tree and their import closure inside
   `TurmiteLean` — 196 modules: the two new ones, 1 all-gap-sharing module (`VisitCriterion`), the 2
   first-contact-visit-count modules, the 2 south-support-side modules, the lower-row-separation module, the
   top-right-cell module, the four plateau first-contact modules, 2 plateau end-strip modules, 1 plateau-reduction
   module, 7 growth-clock modules and 173 other library modules; no plateau terminal-sliding module; import root
   `TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion`, which imports `ColumnHistory`,
   `PlateauAllGapSharing.VisitCriterion` and `PlateauFirstContactVisitCount.ShortestGap`
   (`coverage/module-imports.json`). One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure
   (`coverage/closed-modules-in-closure.txt`): its bytes were copied, hashed and compiled like every other file and
   were displayed by no tool call of the session (by its listing of its own record,
   `../orchestrator_checks/my_closed_modules_and_writes_output.txt`: no Read call names a closed module, and its
   Bash commands that hold such a name hold it in a search pattern, in a script constant or in text); the
   session's script audits of the subagent's record count no read
   of a closed module (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). A
   source is refused if, outside comments, a line begins (after white space) with one of `#eval`, `#reduce`,
   `#compile`, `run_cmd`, `initialize`, `builtin_initialize`; none does. This is a test of line beginnings against
   that list only: the list lacks `run_elab` and `run_meta`, and a command placed after another on one line is not
   seen. For the new modules the focused driver's scan tests more (the head of
   `scripts/plateau_north_edge_history/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 23:16:36–23:18:52), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 196 modules, 136.1 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, 23:18:52–23:18:59): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, 23:18:59–23:19:01): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two
   worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted
   axiom a hard error, permit-all disabled. Export 1.428 s, check 0.949 s (the wall times of the step's lines).
5. **Index** (`s05_index.py`, 23:19:01–23:19:03): the export's bytes are parsed independently of nanoda: every
   record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports
   and with a body, nanoda's count = number of records (`coverage/focused-summary.json`). In that summary the fields
   `other_project_constants` (1,182) and `external` (2,498) split the non-new records by a NAME prefix, which puts
   the 97 constants of earlier project modules that have private names among the external ones; the exact split is
   step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, 23:19:03–23:19:08): the reviewed `Compare.lean`, run
   unmodified, matches all 3,698 records of the unchanged export against the freshly built objects (5.22 s); then
   the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, run once for each public theorem, 23:19:11–23:19:15, after
   step 8 in the chain's order): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`,
   23:19:08–23:19:11): Lean lists the 10,222 constants that the project's modules of the closure define, each with
   its module; every record of the export is placed by it (`coverage/defining-modules-summary.json`,
   `coverage/defining-modules-of-export.tsv`). No record with a `TurmiteLean` name lacks a project module, and no
   record defined by a project module lacks a `TurmiteLean` name.

Four kinds of check followed the eight steps: the comparison of the roots with the subagent's two inventory outputs
(`scripts/inventory_compare_neh.py`, 23:30:20 on the second and 23:46:52 on the first, the outputs named above); the
row-by-row comparison with the driver's declarations table (`scripts/rows_vs_inventory_neh.py`, on the development
output at 23:38:30, `step_outputs/rows_vs_inventory_output_development.txt`, and on the run of record at
23:54:53, `step_outputs/rows_vs_inventory_output_record.txt`); the root and source check
(`scripts/extra_checks_neh.py`) against the focused driver's development output at 23:38:30
(`step_outputs/extra_root_and_source_checks_on_development_output.txt`) and against its run of record at
23:54:53 GMT (`step_outputs/extra_root_and_source_checks_on_record_output.txt`); and the comparison
of compiled module files (`scripts/olean_compare_neh.lean.txt`, run with the pinned `lean --run` by
`scripts/run_olean_compare_neh.sh.txt`, 23:56:56 to 23:57:03 GMT, `step_outputs/olean_compare_times.txt`).
`coverage/focused-pretty.txt` is nanoda's own rendering of the two public theorems from the export.

## Order of the work, stated plainly

The first run of this check came after the subagent's first hand-back of the two modules; the run of record came
after its hand-back of the three documentation edits, on the bytes that are committed (they were not changed
afterwards: the root and source check after the runs of record compares every snapshot file with the working tree).
Both came before the focused driver existed (its directory was created at 23:25:57 GMT by its birth time) and before
the runs of record. The session told the subagent this inventory's counts (18; 10 in `ColumnHistory`, 8 in
`GapThreeCriterion`; 16 with a private name) in the brief of the driver phase, sent at 23:21:06, and the count 18 in
the brief of the documentation edits, sent at 23:10:36, so the driver's inventory was not produced blind to this
one; the subagent's first inventory output (22:56:20) preceded this check.

## Failures and reruns

None in the eight steps of either run: the logs of the run of record hold one run per label (ten labels: the
inventory, the export, the check, the read-back, the split by defining module, the three fixtures and the two
mutation controls), each exiting 0 except the four negative controls (the ill-typed fixture, the forbidden-axiom
fixture and the two mutation controls), with their expected codes. The chain ran twice, as stated at the head: the
second run is not a rerun after a failure but the run on the final bytes. The root and source check and the row
comparison ran twice by design (development output, run of record). The session's failures outside this check are
listed in `../process/my_failures.txt`.
