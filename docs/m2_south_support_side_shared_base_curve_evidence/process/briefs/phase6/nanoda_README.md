# Focused exporter and nanoda check of the two south-support-side modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-06 and 2026-12-07, one
Lean, exporter or nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for
the comparison of compiled module files, by the session's command): step 1 in a call of 23:56:29–23:56:31 GMT and
steps 2 to 8 as one chain between 23:56:43 and 23:59:22 GMT on 2026-12-06, each step started after the exit of the
one before it, on the two modules as the subagent handed them back after the correction of one docstring paragraph
and as they are committed; then, on 2026-12-07, the root and source check against the focused driver's development
output (00:30:10) and against its run of record (00:39:57), the comparison of compiled module files
(00:40:25–00:40:33), the comparison of the roots with the subagent's two inventories (00:43:56) and the row-by-row
comparison with the run of record's declarations table (00:44:35). Steps 1 to 8 and the comparison of compiled
module files ran while the subagent was idle, after a hand-back of its and before the session's next message to it;
the other checks named here are text comparisons that start no Lean process. The checker is independent of Lean's
own kernel in implementation (nanoda, a separate checker, fed by a separate exporter); the check is NOT independent
of this session, which also fixed the statements and directed the work. It covers the new declarations and their
dependency closure, exported from an isolated snapshot of the final sources and checked by the pinned nanoda with
controls; the export roots are reconciled with inventories made by other files than this check's — the subagent's
own two, made before this check, and the focused driver's, made after it and not blind to its counts. It covers
nothing else.

## Result

**nanoda: `Checked 3514 declarations with no errors`** (exit 0, empty standard error).

- The 3,514 declarations are the complete dependency closure of the 39 constants that the two modules
  `TurmiteLean/Highways/PlateauSouthSupportSide/SouthSide.lean` and
  `TurmiteLean/Highways/PlateauSouthSupportSide/SharedBaseCurve.lean` define. By defining module (step 8): those 39
  (all theorems; 36 with private names); 24 constants of the plateau first-contact modules (`Bounds` 6, `Contact`
  10, `LocalLaws` 5, `StoppedShadow` 3); 7 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two
  modules of the end-strip milestone in the closure (the class "plateau end-strip modules" of the summary); 24 of
  the top-right-cell module (`PlateauTopRightCell.FirstContact`); 4 of the lower-row-separation module
  (`PlateauLowerRowSeparation.TopRightCell`); 1,093 constants of other modules of this project (the library); and
  2,323 constants of Lean's core library. By kind: 1,971 theorems, 1,162 definitions, 112 inductive types, 147
  constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3514 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: TWO mutation controls, one for each public theorem. In each, ONE record of
  the export is changed — the theorem is given its own statement expression as its body — and nothing else (one line
  of 480,045 differs, in the body index only): line 474,222 for `topRight_cell_south_support_side`, line 480,045 for
  `topRight_cell_shared_base_curve`. Each mutated export was rejected with exit 101 on the same assertion (0.906 s
  and 1.05 s of wall time): a type error found by the checker. The unmutated export's sha256 was the same after each
  (`step_outputs/s07_output_topRight_cell_south_support_side.txt` and
  `step_outputs/s07_output_topRight_cell_shared_base_curve.txt` hold each of these figures).

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 39 (`coverage/source-declarations.jsonl.txt`), all theorems, no definition. `SouthSide` defines
  27: the public theorem `topRight_cell_south_support_side`, 16 private helper theorems and 10 auxiliary theorems
  that Lean generated under private helpers' names. `SharedBaseCurve` defines 12: the public theorem
  `topRight_cell_shared_base_curve`, 7 private helper theorems, 3 auxiliary theorems that Lean generated under
  private helpers' names and 1 that Lean generated under the public theorem's name,
  `topRight_cell_shared_base_curve._proof_1_1`, whose name is not private. All 39 are safe and all 39 are export
  roots (`coverage/focused-roots.txt`).
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_south_support_side/`) lists, with its own Lean file, every constant whose defining module has
  the prefix `TurmiteLean.Highways.PlateauSouthSupportSide`. The names of its audit transcript in the run of record
  are the same 39 as the export roots (`step_outputs/root_and_source_checks_on_record_output.txt`), and the defining
  module and the kind in each of the 39 rows of its declarations table equal this check's inventory
  (`step_outputs/rows_vs_inventory_output_record.txt`: 0 differing rows). The driver was written after this check,
  and its brief gave the counts (see "Order of the work").
- **Agreement with the subagent's own inventories.** The subagent listed the modules' constants with its own Lean
  file in its first phase and again after the docstring correction, both before this check ran
  (`../subagent/phase1b/inventory_out_2.txt`, last modified 23:53:47 GMT, and its first-phase output, last modified
  23:31:44; this check's roots file was written at 23:59:06); the session compared the name lists by script: 39
  names on each side, equal as sets, for each of the two (`step_outputs/roots_vs_phase1_inventory_output.txt`).
- **Excluded compiler helpers: none.** The modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 184 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 184 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the two snapshot files that are not tracked at the baseline are
  the modules of this milestone (`SouthSide.lean`, sha256 `5e921324…319f`; `SharedBaseCurve.lean`, sha256
  `f8cfb56f…6d22`). Checked at 00:39:57 GMT, after the five runs of record
  (`step_outputs/root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The two module files that Lake built in the repository and the
  two of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (00:40:25–00:40:33). The program reads the files with `Lean.readModuleData`; it imports the `Lean` library only,
  loads no module of the project into an environment and computes no stage. Each pair of files defines the same
  constants with identical types, values and remaining data — `SouthSide` 27 of 27, `SharedBaseCurve` 12 of 12
  (`step_outputs/olean_compare_lake_vs_fresh_out.txt`). The files differ as bytes
  (`../orchestrator_checks/olean_bytes_compare_output.txt`); the comparison is of their constants.
- **Export hash.** 26,425,726 bytes, 480,045 lines, 451,190 expression records, sha256
  `fe9bb095bbcb4058844f536d52aa17241061c9211e0fadf0a34ac716cf5e6813` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 184-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 71 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.
- The check is of the two theorems as stated. Whether a pair of returns with their hypotheses exists is no part of
  it, and neither is any statement of the report that is not a Lean declaration.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the eight earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence`, `docs/m2_plateau_mask_arcs_slide_failure_evidence`,
  `docs/m2_top_right_cell_first_contact_evidence` and `docs/m2_lower_row_separation_equality_case_evidence`. None of
  them was rerun in this milestone. The list of the session's own recorded tool calls whose input names a path in one
  of these folders, or the committed record of the reviewed audit, is
  `../orchestrator_checks/my_nanoda_folder_calls_output.txt`: it holds only calls that write the session's own texts,
  in which those paths are named, and none that reads or lists a file of these folders. The list sees a path only
  where a call's input names it; one display command of the session printed, from its list of archive files, eight
  repository paths ending in `nanoda/README.md` and opened none of them (`../process/my_failures.txt`, item 17). None
  of them can cover the declarations of this milestone, which did not exist then. Of the Codex record, this check uses
  only the committed manifests named under "Method", against which it pins the three executables (lean4export,
  nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 184 modules and the check of 3,514
  declarations. The 24 first-contact constants, the 7 of `Shadow`, the 24 of the top-right-cell module, the 4 of
  the lower-row-separation module, the 1,093 library constants and the 2,323 core constants were checked here as
  dependencies of the new roots; whether an earlier check covered each of these constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts_ssc.py`) from
the driver of the previous Lean milestone (lower-row separation), which the session took from its scratch files of
that milestone; the adaptation adds two classes of defining modules, the previous milestone's module and the
top-right-cell module, so that the records they define are counted by name. Of the reviewed audit's own scripts,
eleven are hashed against the committed manifest at step 1, and one of the eleven, the comparator, is run unmodified
at step 6; the session's scripts start none of the other ten (the head of `scripts/common.py` says that the driver
never runs a script of the reviewed audit directory: that sentence does not hold for the comparator). The two
reviewed executables and the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). All are pinned against the manifests
COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
checked at step 1 and again at the end of step 6 (`step_outputs/s01_output.txt`, `step_outputs/s06_output.txt`,
`manifests/tools.sha256`). No toolchain or dependency was updated. Times below are the start and end lines that the
chain's own command wrote (`step_outputs/s02_to_s08_chain_times.txt`) and, for step 1, the stamps of the session's
call; wall times are those of the step outputs.

1. **Snapshot** (`s01_snapshot.py`, in a call of 23:56:29–23:56:31): the two modules of the working tree and their
   import closure inside `TurmiteLean` — 184 modules: the two new ones, the lower-row-separation module, the
   top-right-cell module, the four plateau first-contact modules, 2 plateau end-strip modules, 1 plateau-reduction
   module, 7 growth-clock modules and 166 other library modules; no plateau terminal-sliding module; import root
   `TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve`, which imports `SouthSide`
   (`coverage/module-imports.json`). One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure
   (`coverage/closed-modules-in-closure.txt`): its bytes were copied, hashed and compiled like every other file and
   were displayed by no tool call of the session; the session's script audits of the subagent's record count no
   read of a closed module (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each
   phase). A source is refused if, outside comments, a line begins (after white space) with one of `#eval`,
   `#reduce`, `#compile`, `run_cmd`, `initialize`, `builtin_initialize`; none does. This is a test of line
   beginnings against that list only: the list lacks `run_elab` and `run_meta`, and a command placed after another
   on one line is not seen. For the new modules the focused driver's scan tests more (the head of
   `scripts/plateau_south_support_side/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 23:56:43–23:58:59), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 184 modules, 136.0 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`; steps 3 to 5 ran between
   23:58:59 and 23:59:10): see "Root coverage".
4. **Export and check** (`s04_export_check.py`): the unpatched reviewed lean4export writes the roots with their
   complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two worker threads,
   32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted axiom a hard
   error, permit-all disabled. Export 1.47 s, check 0.923 s (the wall times of the step output).
5. **Index** (`s05_index.py`): the export's bytes are parsed independently of nanoda: every record with its kind
   and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing dependency, export = closure
   of the roots, axioms within the three, every root present with the kind Lean reports and with a body, nanoda's
   count = number of records (`coverage/focused-summary.json`). The closure of
   `topRight_cell_south_support_side` alone is 3,484 declarations (27 of the 39 new constants among them), that of
   `topRight_cell_shared_base_curve` is all 3,514. In that summary the fields `other_project_constants` (1,126) and
   `external` (2,349) split the non-new records by a NAME prefix, which puts the 26 constants of earlier project
   modules that have private names among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, 23:59:10–23:59:15): the reviewed `Compare.lean`, run
   unmodified, matches all 3,514 records of the unchanged export against the freshly built objects (5.108 s); then
   the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, run once for each public theorem, 23:59:15–23:59:19):
   described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`,
   23:59:19–23:59:22): Lean lists the 10,025 constants that the project's modules of the closure define, each with
   its module; every record of the export is placed by it (`coverage/defining-modules-summary.json`,
   `coverage/defining-modules-of-export.tsv`). No record with a `TurmiteLean` name lacks a project module, and no
   record defined by a project module lacks a `TurmiteLean` name.

Four checks followed the eight steps: the root and source check (`scripts/extra_checks_ssc.py`), first against the
focused driver's development output (`step_outputs/root_and_source_checks_on_development_output.txt`, 00:30:10),
then against its run of record at 00:39:57 (`step_outputs/root_and_source_checks_on_record_output.txt`); the
comparison of compiled module files (`scripts/olean_compare_ssc.lean.txt`, run with the pinned `lean --run`,
00:40:25–00:40:33, `step_outputs/olean_compare_times.txt`); the comparison of the roots with the subagent's two
inventories (`scripts/roots_vs_phase1_inventory_ssc.py`, output
`step_outputs/roots_vs_phase1_inventory_output.txt`, 00:43:56); and the row-by-row comparison with the run of
record's declarations table (`scripts/rows_vs_inventory_ssc.py`, output
`step_outputs/rows_vs_inventory_output_record.txt`, 00:44:35). `coverage/focused-pretty.txt` is nanoda's own
rendering of the two public theorems from the export.

## Order of the work, stated plainly

This check ran BEFORE the focused driver existed and before the runs of record, on the two modules as they stood
after the subagent's correction of one docstring paragraph (they were not changed afterwards: the root and source
check after the runs of record compares every snapshot file with the working tree). The session told the subagent
this inventory's counts (39; 27 in `SouthSide`, 12 in `SharedBaseCurve`) in the brief of the driver phase, so the
driver's inventory was not produced blind to this one; the subagent's own two inventories preceded this check.

## Failures and reruns

None in the eight steps: the logs hold one run per label (ten labels: the inventory, the export, the check, the
read-back, the split by defining module, the three fixtures and the two mutation controls), each exiting 0 except
the four negative controls (the ill-typed fixture, the forbidden-axiom fixture and the two mutation controls), with
their expected codes. The root and source check ran twice by design (development output, run of record). The
session's failures outside this check are listed in `../process/my_failures.txt`.
