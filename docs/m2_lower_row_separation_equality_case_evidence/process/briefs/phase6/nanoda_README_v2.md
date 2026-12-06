# Focused exporter and nanoda check of the lower-row-separation module

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-06, one Lean, exporter or
nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for the comparison
of compiled module files, by the session's command): steps 1 to 8 between 12:18:33 and 12:21:21 GMT, on the module
as the subagent handed it back after its first phase and as it is committed; the root and source check against the
focused driver's development output (13:05:23) and against its run of record (13:16:40); and the comparison of
compiled module files (13:17:11–13:17:19). Steps 1 to 8 ran while the subagent worked on a phase in which it wrote
text only: the session's script audit of the subagent's record counts no command with `lean` or `lake` as a command
word in that phase (`../process/orchestrator_transcript_audits.txt`); the later checks ran while the subagent was
idle, after a hand-back of its and before the session's next message to it. The checker is independent of Lean's own
kernel in implementation (nanoda, a separate checker, fed by a separate exporter); the check is NOT independent of
this session, which also fixed the statements and directed the work. It covers the new declarations and their
dependency closure, exported from an isolated snapshot of the final sources and checked by the pinned nanoda with
controls; the export roots are reconciled with two inventories made by other files than this check's — the
subagent's own of its first phase, made before this check, and the focused driver's, made after it and not blind to
its counts. It covers nothing else.

## Result

**nanoda: `Checked 3310 declarations with no errors`** (exit 0, empty standard error).

- The 3,310 declarations are the complete dependency closure of the 5 constants that the module
  `TurmiteLean/Highways/PlateauLowerRowSeparation/TopRightCell.lean` defines. By defining module (step 8): those 5
  (all theorems; 2 with private names); 3 constants of the plateau first-contact modules (`Bounds` 2, `Contact` 1);
  2 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two modules of the end-strip milestone in the
  closure (the class "plateau end-strip modules" of the summary); 994 constants of other modules of this project
  (the library); and 2,306 constants of Lean's core library. By kind: 1,775 theorems, 1,154 definitions, 112
  inductive types, 147 constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3310 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: TWO mutation controls, one for each public theorem. In each, ONE record of
  the export is changed — the theorem is given its own statement expression as its body — and nothing else (one line
  of 255,751 differs, in the body index only): line 255,751 for `topRight_cell_not_connected_lower_support`, line
  173,635 for `singlePass_support_side`. Each mutated export was rejected with exit 101 on the same assertion (0.458 s
  and 0.572 s of wall time): a type error found by the checker. The unmutated export's sha256 was the same after each
  (`step_outputs/s07a_output.txt` and `step_outputs/s07b_output.txt` hold each of these figures).

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is the new
  module: 5 (`coverage/source-declarations.jsonl.txt`) — the 2 public theorems fixed before the work
  (`topRight_cell_not_connected_lower_support`, `singlePass_support_side`), 2 private helper theorems
  (`not_meetsLine_of_labelDifference_eq_one`, `origin_mem_walkFootprint`) and 1 auxiliary theorem that Lean
  generated, `topRight_cell_not_connected_lower_support._proof_1_1`, whose name is not private; no definition. All 5
  are safe and all 5 are export roots (`coverage/focused-roots.txt`).
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_lower_row_separation/`) lists, with its own Lean file, every constant whose defining module has
  the prefix `TurmiteLean.Highways.PlateauLowerRowSeparation`. The names of its audit transcript in the run of record
  are the same 5 as the export roots (`step_outputs/root_and_source_checks_on_record_output.txt`). The driver was
  written after this check, and its brief gave the counts (see "Order of the work").
- **Agreement with the subagent's own inventory.** The subagent listed the module's constants with its own Lean
  file in its first phase, before this check ran (`../subagent/phase1/inventory_out.txt`, last modified 12:09:34
  GMT; this check's roots file was written at 12:21:03); the session compared the two name lists by script: 5 names
  on each side, equal as sets (`step_outputs/roots_vs_phase1_inventory_output.txt`).
- **Excluded compiler helpers: none.** The module defines no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 180 source files: the new module and its import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 180 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the one snapshot file that is not tracked at the baseline is the
  module of this milestone (`TopRightCell.lean`, sha256 `b22d39e3…57df`). Checked at 13:16:40 GMT, after the
  four runs of record (`step_outputs/root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The module file that Lake built in the repository and the module
  file of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (13:17:11–13:17:19). The program reads the two files with `Lean.readModuleData`; it imports the `Lean` library
  only, loads neither module into an environment and computes no stage. The two files
  define the same constants with identical types, values and remaining data — 5 of 5
  (`step_outputs/olean_compare_lake_vs_fresh_out.txt`). They differ as bytes
  (`../orchestrator_checks/olean_bytes_compare_output.txt`); the comparison is of their constants.
- **Export hash.** 13,124,886 bytes, 255,751 lines, 233,573 expression records, sha256
  `0f224a03e2713dc7c85c42d069dd402545aa5707c97f64c9273e207e9fc9fed3` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 180-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 59 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.
- The paper parts of this milestone (the corollary of the report's section 5 and the replacement passages of its
  section 6) are not Lean declarations and are no part of this check.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the seven earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence`, `docs/m2_plateau_mask_arcs_slide_failure_evidence` and
  `docs/m2_top_right_cell_first_contact_evidence`. None of them was rerun in this milestone. In this
  milestone the session listed the top-level entries of the last of these `nanoda/` folders with `git ls-tree` (one
  command that ran, after one that failed to start) and opened no file in any of them: the list of its own recorded
  tool calls that name such a path is `../orchestrator_checks/my_nanoda_folder_calls_output.txt`. None
  of them can cover the declarations of this milestone, which did not exist then. Of the Codex record, this check
  uses only the committed manifests named under "Method", against which it pins the three executables (lean4export,
  nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 180 modules and the check of 3,310
  declarations. The 3 first-contact constants, the 2 of `Shadow`, the 994 library constants and the 2,306 core
  constants were checked here as dependencies of the new roots; whether an earlier check covered each of these
  constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts_lrs.py`) from
the driver of the previous Lean milestone (the top-right footprint cell and first contact), which the session took
from its scratch files of that milestone. Of the reviewed audit's own scripts, eleven are hashed against the
committed manifest at step 1, and one of the eleven, the comparator, is run unmodified at step 6; the session's
scripts start none of the other ten (the head of `scripts/common.py` says that the driver never runs a script of the
reviewed audit directory: that sentence does not hold for the comparator). The two reviewed executables and the
comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). All are pinned against the manifests
COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
checked at step 1 and again at the end of step 6 (`step_outputs/s01_output.txt`, `step_outputs/s06_output.txt`,
`manifests/tools.sha256`). No toolchain or dependency was updated. Times below are the session's clock readings
around a step, or the start and end lines that the step's own command wrote (the three `step_outputs/s*_times.txt`
files); wall times are those of the step outputs.

1. **Snapshot** (`s01_snapshot.py`, at 12:18:33): the module of the working tree and its import closure inside
   `TurmiteLean` — 180 modules: the new one, the four plateau first-contact modules, 2 plateau end-strip modules,
   1 plateau-reduction module, 7 growth-clock modules and 165 other library modules; no plateau terminal-sliding
   module and no module of the previous Lean milestone (`PlateauTopRightCell`); import root
   `TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell` (`coverage/module-imports.json`). One closed module,
   `TurmiteLean.Parity.ReplayTraversal`, lies in the closure (`coverage/closed-modules-in-closure.txt`): its bytes
   were copied, hashed and compiled like every other file and were displayed by no tool call of the session; the
   session's script audits of the subagent's record count no read of a closed module
   (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). A source is refused
   if, outside comments, a line begins (after white space) with one of `#eval`, `#reduce`, `#compile`, `run_cmd`,
   `initialize`, `builtin_initialize`; none does. This is a test of line beginnings against that list only: the list
   lacks `run_elab` and `run_meta`, and a command placed after another on one line is not seen. For the new module
   the focused driver's scan tests more (the head of `scripts/plateau_lower_row_separation/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 12:18:40–12:20:50), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 180 modules, 129.8 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`; steps 3 to 5 ran between
   12:20:56 and 12:21:05): see "Root coverage".
4. **Export and check** (`s04_export_check.py`): the unpatched reviewed lean4export writes the roots with their
   complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two worker threads,
   32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted axiom a hard
   error, permit-all disabled. Export 1.057 s, check 0.455 s (the wall times of the step output).
5. **Index** (`s05_index.py`): the export's bytes are parsed independently of nanoda: every record with its kind
   and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing dependency, export = closure
   of the roots, axioms within the three, every root present with the kind Lean reports and with a body, nanoda's
   count = number of records (`coverage/focused-summary.json`). The closure of
   `topRight_cell_not_connected_lower_support` alone is 3,306 declarations (4 of the 5 new constants among them),
   that of `singlePass_support_side` alone 2,641 (1 of the 5); the two together are all 3,310. In that summary the
   fields `other_project_constants` (998) and `external` (2,307) split the non-new records by a NAME prefix, which
   puts the one project constant with a private name among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`; steps 6 to 8 ran between 12:21:13 and 12:21:21): the
   reviewed `Compare.lean`, run unmodified, matches all 3,310 records of the unchanged export against the freshly
   built objects (3.716 s); then the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, run once for each public theorem): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`): Lean lists the
   9,944 constants that the project's modules of the closure define, each with its module; every record of the
   export is placed by it (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`). No
   record with a `TurmiteLean` name lacks a project module, and no record defined by a project module lacks a
   `TurmiteLean` name.

Three checks followed the eight steps: the comparison of the roots with the subagent's inventory of its first phase
(`scripts/` holds no copy of that script: it is `../orchestrator_checks/roots_vs_phase1_inventory_lrs.py`; output
`step_outputs/roots_vs_phase1_inventory_output.txt`, 13:03:48); the root and source check
(`scripts/extra_checks_lrs.py`), first against the focused driver's development output
(`step_outputs/root_and_source_checks_on_development_output.txt`, 13:05:23), then against its run of record at
13:16:40 (`step_outputs/root_and_source_checks_on_record_output.txt`); and the comparison of compiled
module files (`scripts/olean_compare_lrs.lean.txt`, run with the pinned `lean --run`, 13:17:11–13:17:19,
`step_outputs/olean_compare_times.txt`). `coverage/focused-pretty.txt` is nanoda's own rendering of the two public
theorems from the export.

## Order of the work, stated plainly

This check ran BEFORE the focused driver existed and before the runs of record, on the module as the subagent handed
it back after its first phase (it was not changed afterwards: the root and source check after the runs of record
compares every snapshot file with the working tree). The session told the subagent this inventory's counts (5;
2 public, 2 private, 1 auxiliary) in the brief of the driver phase, so the driver's inventory was not produced
blind to this one; the subagent's own inventory of its first phase preceded this check.

## Failures and reruns

None in the eight steps: the logs hold one run per label (ten labels: the inventory, the export, the check, the
read-back, the split by defining module, the three fixtures and the two mutation controls), each exiting 0 except
the four negative controls (the ill-typed fixture, the forbidden-axiom fixture and the two mutation controls), with
their expected codes. The root and source check ran twice by design (development output, run of
record). The session's failures outside this check are listed in `../process/my_failures.txt`.
