# Focused exporter and nanoda check of the two all-gap sharing modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-09, one Lean, exporter or
nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for the comparison of
compiled module files, inside the session's shell script). The eight steps ran as one chain, ONCE, between 23:24:37
and 23:27:15 GMT, on the two modules as the subagent first handed them back. Those bytes were not changed afterwards
and are the committed ones, so this one run is the run of record; there is no separate development run
(`step_outputs/s01_to_s08_run_command.txt` holds the command). Each step started after the exit of the one before
it. The chain ran while the subagent was idle, after its first hand-back and before the session's next message to
it (hand-back stamped 23:22:11 GMT in the copy of its record; the session's next message 23:29:26). Later checks are
placed here too: the row-by-row comparison with the declarations table of the focused driver's development output
(23:46:46) and of its run of record (2026-12-10 00:00:32), the comparison of the roots with the subagent's own
inventory (23:46:47), the root and source check against the driver's development output and against its run of
record (both 2026-12-10 00:00:32) and the comparison of compiled module files (2026-12-10 00:01:00 to 00:01:07).
Those are text comparisons that start no Lean process, except the comparison of compiled module files, which ran
while the subagent was idle, after its third hand-back (stamped 23:58:44).

The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
exporter); the check is NOT independent of this session, which also fixed the statements and directed the work. It
covers the new declarations and their dependency closure, exported from an isolated snapshot of the final sources
and checked by the pinned nanoda with controls; the export roots are reconciled with inventories made by other files
than this check's — the subagent's own, made before this check ran and blind to it, and the focused driver's, which
was not blind to this check's counts. It covers nothing else.

## Result

**nanoda: `Checked 3518 declarations with no errors`** (exit 0, empty standard error).

- The 3,518 declarations are the complete dependency closure of the 14 constants that the two modules
  `TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean` and
  `TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean` define. By defining module (step 8): those 14
  (all theorems; 12 with private names); 26 constants of the plateau first-contact modules (`Bounds` 6, `Contact`
  10, `LocalLaws` 5, `StoppedShadow` 5); 7 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two
  modules of the end-strip milestone in the closure (the class "plateau end-strip modules" of the summary); 24 of
  the top-right-cell module (`PlateauTopRightCell.FirstContact`); 4 of the lower-row-separation module
  (`PlateauLowerRowSeparation.TopRightCell`); 27 of the south-support-side module
  `PlateauSouthSupportSide.SouthSide`; none of the previous milestone's two modules
  (`PlateauFirstContactVisitCount`), which are not in the import closure; 1,093 constants of other modules of this
  project (the library); and 2,323 constants of Lean's core library. By kind: 1,975 theorems, 1,162 definitions, 112
  inductive types, 147 constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3518 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: TWO mutation controls, one for each public theorem. In each, ONE record of
  the export is changed — the theorem is given its own statement expression as its body — and nothing else (one line
  of 479,018 differs, in the body index only). Each mutated export was rejected with exit 101 on the same assertion:
  a type error found by the checker. The unmutated export's sha256 was the same after each. The file
  `step_outputs/s01_to_s08_run_of_record_output.txt` (the lines after each `s07` mark) and `controls/` hold these
  figures:

  | public theorem | mutated line | wall time |
  |---|---|---|
  | `topRight_cell_shares_iff_visit` | 476,866 | 0.864 s |
  | `topRight_cell_shares_of_onGamma_succ` | 479,018 | 0.868 s |

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 14 (`coverage/source-declarations.jsonl.txt`), all theorems, no definition. `VisitCriterion`
  defines 5: the public theorem `topRight_cell_shares_iff_visit`, three private helper theorems and one auxiliary
  theorem that Lean generated under a private helper's name (`witness_of_visit._proof_1_1`). `NextLapSharing`
  defines 9: the public theorem `topRight_cell_shares_of_onGamma_succ`, six private helper theorems and two
  auxiliary theorems that Lean generated under a private helper's name (`component_tile_agree._proof_1_1` and
  `component_tile_agree._proof_1_2`). All 14 are safe and all 14 are export roots (`coverage/focused-roots.txt`).
- **Closure of each public theorem** (`coverage/focused-summary.json`): `topRight_cell_shares_iff_visit` 3,503
  declarations, with 5 of the 14 new constants among them; `topRight_cell_shares_of_onGamma_succ` 3,518, the whole
  export, with all 14: its proof applies the first theorem.
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_all_gap_sharing/`) lists, with its own Lean file, every constant whose defining module has the
  prefix `TurmiteLean.Highways.PlateauAllGapSharing`. The names of its audit transcript in the run of record are the
  same 14 as the export roots (`step_outputs/extra_root_and_source_checks_on_record_output.txt`), and the defining
  module and the kind in each of the 14 rows of its declarations table equal this check's inventory
  (`step_outputs/rows_vs_inventory_output_record.txt`: 0 differing rows). The driver was written after this check,
  and its brief gave the counts and the names (see "Order of the work").
- **Agreement with the subagent's own inventory.** The subagent listed the modules' constants with its own Lean
  file in its first phase (`../subagent/phase1/inventory_out_2.txt`, last modified 23:16:05 GMT, before this check's
  run began at 23:24:37; the roots file of this check was written at 23:27:00). The session compared the name lists
  by script: 14 names on each side, equal as sets, the same kind and defining module for every name
  (`step_outputs/roots_vs_subagent_inventory_output_phase1.txt`). That inventory was made blind to this check.
- **Excluded compiler helpers: none.** The modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 185 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 185 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the two snapshot files that are not tracked at the baseline are
  the modules of this milestone (`VisitCriterion.lean`, sha256 `283c75cb…c0c7`; `NextLapSharing.lean`, sha256
  `5719caa3…5e30`). Checked at 2026-12-10 00:00:32 GMT, after the seven runs of record
  (`step_outputs/extra_root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The two module files that Lake built in the repository and the
  two of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (2026-12-10 00:01:00 to 00:01:07). The program reads the files with `Lean.readModuleData`; it imports the `Lean`
  library only, loads no module of the project into an environment and computes no stage. Each pair of files defines
  the same constants with identical types, values and remaining data — `VisitCriterion` 5 of 5, `NextLapSharing` 9
  of 9 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`). The two files of each pair differ as bytes (103,880
  against 103,832 bytes and 126,704 against 126,656; `../orchestrator_checks/olean_bytes_compare_output.txt`): the
  comparison is of their constants, not of the files.
- **Export hash.** 26,381,781 bytes, 479,018 lines, 450,121 expression records, sha256
  `e7974f146523738cb24a7a74382ade88f1e1047dd9539c39536a14f76210da8b` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 185-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 72 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.
- The check is of the two theorems as stated. Whether a pair of returns with their hypotheses exists is no part of
  it; neither is whether either side of the equivalence, or the premise of the implication, holds at any pair; and
  neither is any statement of the report that is not a Lean declaration.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the ten earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence`, `docs/m2_plateau_mask_arcs_slide_failure_evidence`,
  `docs/m2_top_right_cell_first_contact_evidence`, `docs/m2_lower_row_separation_equality_case_evidence`,
  `docs/m2_south_support_side_shared_base_curve_evidence` and
  `docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence`. None of them was rerun in this milestone. The
  list of the session's own recorded tool calls whose input names a path in one of these `nanoda/` folders, or the
  committed record of the reviewed audit, is `../orchestrator_checks/my_nanoda_folder_calls_output.txt`:
  each listed call is a Write or an edit of a text of the session that names such a path (its figures for the report
  brief, this README and its drafts), or a command that displays one of those texts. No listed call displays the
  content of a file of one of these folders.
  None of them can cover the declarations of this milestone, which did not exist then. Of the Codex record, this
  check uses only the committed manifests named under "Method", against which it pins the three executables
  (lean4export, nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 185 modules and the check of 3,518
  declarations. The 26 first-contact constants, the 7 of `Shadow`, the 24 of the top-right-cell module, the 4 of
  the lower-row-separation module, the 27 of `SouthSide`, the 1,093 library constants and the 2,323 core constants
  were checked here as dependencies of the new roots; whether an earlier check covered each of these constants was
  not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts_agv.py`) from
the driver of the previous Lean milestone (first-contact visit counts), which the session took from its scratch
files of that milestone; the adaptation adds one class of defining modules, the previous milestone's two modules, so
that records they define would be counted by name (this closure holds none). The scripts placed here are those of
the run. A second copy of the script folder, for a development workspace, was generated and never run; it differs
from the run copy in one line, the name of the workspace folder. Of the reviewed audit's own scripts, eleven are
hashed against the committed manifest at step 1, and one of the eleven, the comparator, is run unmodified at step 6;
the session's scripts start none of the other ten (the head of `scripts/common.py` says that the driver never runs a
script of the reviewed audit directory: that sentence does not hold for the comparator). The two reviewed
executables and the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). Files of this folder therefore hold
absolute paths of the machine on which the check ran (the repository, the session's scratch workspace, the review
directory, the toolchain directory): 25 of its 89 files as staged in a trial of 2026-12-10 — the six of `configs/`,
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

1. **Snapshot** (`s01_snapshot.py`, 23:24:37): the two modules of the working tree and their import closure inside
   `TurmiteLean` — 185 modules: the two new ones, the south-support-side module `SouthSide`, the lower-row-separation
   module, the top-right-cell module, the four plateau first-contact modules, 2 plateau end-strip modules, 1
   plateau-reduction module, 7 growth-clock modules and 166 other library modules; no plateau terminal-sliding
   module and no module of the previous milestone's directory `PlateauFirstContactVisitCount`; import root
   `TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing`, which imports `VisitCriterion` alone
   (`coverage/module-imports.json`). One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure
   (`coverage/closed-modules-in-closure.txt`): its bytes were copied, hashed and compiled like every other file and
   were displayed by no tool call of the session; the session's script audits of the subagent's record count no read
   of a closed module (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). A
   source is refused if, outside comments, a line begins (after white space) with one of `#eval`, `#reduce`,
   `#compile`, `run_cmd`, `initialize`, `builtin_initialize`; none does. This is a test of line beginnings against
   that list only: the list lacks `run_elab` and `run_meta`, and a command placed after another on one line is not
   seen. For the new modules the focused driver's scan tests more (the head of
   `scripts/plateau_all_gap_sharing/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 23:24:37–23:26:53), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 185 modules, 135.9 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, 23:26:53–23:27:00): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, 23:27:00–23:27:02): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two
   worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted
   axiom a hard error, permit-all disabled. Export 1.465 s, check 0.842 s (the wall times of the step's lines).
5. **Index** (`s05_index.py`, 23:27:02–23:27:04): the export's bytes are parsed independently of nanoda: every
   record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports
   and with a body, nanoda's count = number of records (`coverage/focused-summary.json`). In that summary the fields
   `other_project_constants` (1,129) and `external` (2,375) split the non-new records by a NAME prefix, which puts
   the 52 constants of earlier project modules that have private names among the external ones; the exact split is
   step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, 23:27:04–23:27:09): the reviewed `Compare.lean`, run
   unmodified, matches all 3,518 records of the unchanged export against the freshly built objects (5.08 s); then
   the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, run once for each public theorem, 23:27:11–23:27:15, after
   step 8 in the chain's order): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`,
   23:27:09–23:27:11): Lean lists the 10,027 constants that the project's modules of the closure define, each with
   its module; every record of the export is placed by it (`coverage/defining-modules-summary.json`,
   `coverage/defining-modules-of-export.tsv`). No record with a `TurmiteLean` name lacks a project module, and no
   record defined by a project module lacks a `TurmiteLean` name.

Four kinds of check followed the eight steps: the row-by-row comparison with the driver's declarations table
(`scripts/rows_vs_inventory_agv.py`, on the development output at 23:46:46,
`step_outputs/rows_vs_inventory_output_development.txt`, and on the run of record at 2026-12-10 00:00:32,
`step_outputs/rows_vs_inventory_output_record.txt`); the comparison of the roots with the subagent's inventory
(`scripts/roots_vs_subagent_inventory_agv.py`, 23:46:47, the output named above); the root and source check
(`scripts/extra_checks_agv.py`) against the focused driver's development output
(`step_outputs/extra_root_and_source_checks_on_development_output.txt`) and against its run of record
(`step_outputs/extra_root_and_source_checks_on_record_output.txt`), both at 2026-12-10 00:00:32; and the comparison
of compiled module files (`scripts/olean_compare_agv.lean.txt`, run with the pinned `lean --run` by
`scripts/run_olean_compare_agv.sh.txt`, 2026-12-10 00:01:00 to 00:01:07, `step_outputs/olean_compare_times.txt`).
`coverage/focused-pretty.txt` is nanoda's own rendering of the two public theorems from the export.

## Order of the work, stated plainly

The run of this check came after the subagent's first hand-back of the two modules, on the bytes that are committed
(they were not changed afterwards: the root and source check after the runs of record compares every snapshot file
with the working tree), before the focused driver existed and before the runs of record. The session told the
subagent this inventory's counts and names (14; 5 in `VisitCriterion`, 9 in `NextLapSharing`) in the brief of the
driver phase, sent at 23:29:26, so the driver's inventory was not produced blind to this one; the subagent's own
inventory preceded this check.

## Failures and reruns

None in the eight steps: the logs hold one run per label (ten labels: the inventory, the export, the check, the
read-back, the split by defining module, the three fixtures and the two mutation controls), each exiting 0 except
the four negative controls (the ill-typed fixture, the forbidden-axiom fixture and the two mutation controls), with
their expected codes. The chain ran once. The root and source check and the row comparison ran twice by design
(development output, run of record). The session's failures outside this check are listed in
`../process/my_failures.txt`.
