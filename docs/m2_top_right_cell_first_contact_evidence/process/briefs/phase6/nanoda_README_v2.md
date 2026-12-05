# Focused exporter and nanoda check of the top-right-cell module

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-05, one Lean, exporter or
nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for the comparison
of compiled module files, by the session's command), while the subagent was idle: steps 1 to 8 between 16:21:13 and
16:24:02 GMT (after the subagent's first phase, on the module as it is committed), the root and source check against
the focused driver's development output (output written 16:46:16) and against its run of record (17:01:48), and the
comparison of compiled module files (17:02:55–17:03:03). The checker is independent of Lean's own kernel in
implementation (nanoda, a separate checker, fed by a separate exporter); the check is NOT independent of this
session, which also fixed the statement and directed the work. It covers the new declarations and their dependency
closure, exported from an isolated snapshot of the final sources and checked by the pinned nanoda with controls; the
export roots are reconciled with two inventories made by other files than this check's — the subagent's own of its
first phase, made before this check, and the focused driver's, made after it and not blind to its counts. It covers
nothing else.

## Result

**nanoda: `Checked 3421 declarations with no errors`** (exit 0, empty standard error).

- The 3,421 declarations are the complete dependency closure of the 24 constants that the module
  `TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean` defines. By defining module (step 8): those 24 (all
  theorems; 23 with private names); 15 constants of the plateau first-contact modules (`Bounds` 6, `LocalLaws` 5,
  `Contact` 2, `StoppedShadow` 2); 6 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two modules of
  the end-strip milestone in the closure (the class "plateau end-strip modules" of the summary); 1,054 constants of
  other modules of this project (the library); and 2,322 constants of Lean's core library. By kind: 1,879 theorems,
  1,161 definitions, 112 inductive types, 147 constructors, 114 recursors, 4 quotient primitives, 1 opaque constant,
  3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3421 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: one mutation control, for the public theorem
  `topRight_cell_ne_first_contact`. ONE record of the export is changed — the theorem is given its own statement
  expression as its body — and nothing else (one line of 460,078 differs, line 460,078, in the body index only). The
  mutated export was rejected with exit 101 on the same assertion in 0.793 s of wall time: a type error found by the
  checker. The unmutated export's sha256 was the same afterwards (`step_outputs/s07_output.txt` holds each of these
  figures).

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is the new
  module: 24 (`coverage/source-declarations.jsonl.txt`) — the 1 public theorem fixed before the work
  (`topRight_cell_ne_first_contact`), 8 private helper theorems (`blank_returnTime_mono`,
  `departureCount_split_returns`, `departureCount_pos_of_symbol_ne`, `lap_visit_departure_pos`,
  `topRight_footprint_witness`, `singlePass_later_lap`, `singlePass_two_departures`, `one_departure_ne_singlePass`)
  and 15 auxiliary theorems that Lean generated, named `<a theorem's name>._proof_1_k` (2 under
  `departureCount_split_returns`, 1 under `lap_visit_departure_pos`, 1 under `one_departure_ne_singlePass`, 2 under
  `singlePass_later_lap`, 9 under `singlePass_two_departures`); no definition. All 24 are safe and all 24 are export
  roots (`coverage/focused-roots.txt`).
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_top_right_cell/`) lists, with its own Lean file, every constant whose defining module has the
  prefix `TurmiteLean.Highways.PlateauTopRightCell`. The names of its audit transcript in the run of record are the
  same 24 as the export roots (`step_outputs/root_and_source_checks_on_record_output.txt`). The driver was written
  after this check, and its brief gave the counts (see "Order of the work").
- **Agreement with the subagent's own inventory.** The subagent listed the module's constants with its own Lean
  file in its first phase, before this check ran (the list is the output of its second run,
  `../subagent/phase1/inventory_out_run2.txt`; its first run failed and is kept beside it); the session compared the
  two name lists by script: 24 names on each side, equal as sets
  (`step_outputs/roots_vs_phase1_inventory_output.txt`).
- **Excluded compiler helpers: none.** The module defines no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 181 source files: the new module and its import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 181 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the one snapshot file that is not tracked at the baseline is the
  module of this milestone (`FirstContact.lean`, sha256 `ae0c51e0…fb64`). Checked at 17:01:48 GMT, after the three
  runs of record (`step_outputs/root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The module file that Lake built in the repository and the module
  file of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (17:02:55–17:03:03). The program reads the two files with `Lean.readModuleData`; it imports the `Lean` library
  only, loads neither module into an environment and computes no stage. The two files define the same constants
  with identical types, values and remaining data — 24 of 24 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`).
  They differ as bytes (`../orchestrator_checks/olean_bytes_compare_output.txt`); the comparison is of their
  constants.
- **Export hash.** 25,408,257 bytes, 460,078 lines, 431,812 expression records, sha256
  `f2210aede5c23f2075064e7068d6e5f76d09dbcad8ae2a9011630948c5536e1d` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 181-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 64 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the six earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence` and `docs/m2_plateau_mask_arcs_slide_failure_evidence`. By the
  programme's notes, earlier sessions ran those six; this session reran none of them. In their `nanoda/` folders it
  listed entries with `git ls-tree` and, by a search of its own recorded tool calls, opened no file. None of them
  can cover the declarations of this milestone, which did not exist then. Of the Codex record, this check uses only
  the committed manifests named under "Method", against which it pins the three executables (lean4export,
  nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 181 modules and the check of 3,421
  declarations. The 15 first-contact constants, the 6 of `Shadow`, the 1,054 library constants and the 2,322 core
  constants were checked here again as dependencies of the new roots; whether an earlier check covered each of these
  constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts.py`) from the
driver of the previous Lean milestone (the plateau mask arcs and slide failure), which the session took from the
scratch archive of that milestone. Of the reviewed audit's own scripts, eleven are hashed against the committed
manifest at step 1, and one of the eleven, the comparator, is run unmodified at step 6; the session's scripts start
none of the other ten (the head of `scripts/common.py` says that the driver never runs a script of the reviewed
audit directory: that sentence does not hold for the comparator). The two reviewed executables and the comparator
were executed in place from the author's review directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`;
the pinned `lean` was executed from the elan toolchain directory of `leanprover/lean4:v4.34.1` (`scripts/common.py`
holds the paths). All are pinned against the manifests COMMITTED in this repository
(`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export `17da1e16…`,
nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review directory's
`scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures; checked at step
1 and again at the end of step 6 (`step_outputs/s01_output.txt`, `step_outputs/s06_output.txt`,
`manifests/tools.sha256`). No toolchain or dependency was updated. Times below are the session's clock readings
around a step, or the start and end lines that the step's own command wrote (the three `step_outputs/s*_times.txt`
files); wall times are those of the step outputs.

1. **Snapshot** (`s01_snapshot.py`, at 16:21:13): the module of the working tree and its import closure inside
   `TurmiteLean` — 181 modules: the new one, the four plateau first-contact modules, 2 plateau end-strip modules,
   1 plateau-reduction module, 7 growth-clock modules and 166 other library modules; no plateau terminal-sliding
   module; import root `TurmiteLean.Highways.PlateauTopRightCell.FirstContact` (`coverage/module-imports.json`). One
   closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure
   (`coverage/closed-modules-in-closure.txt`): its bytes were copied, hashed and compiled like every other file and
   were displayed by no tool call of the session; the session's script audits of the subagent's record count no read
   of a closed module (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase).
   A source is refused if, outside comments, a line begins (after white space) with one of `#eval`, `#reduce`,
   `#compile`, `run_cmd`, `initialize`, `builtin_initialize`; none does. This is a test of line beginnings against
   that list only: the list lacks `run_elab` and `run_meta`, and a command placed after another on one line is not
   seen. For the new module the focused driver's scan tests more (the head of
   `scripts/plateau_top_right_cell/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 16:21:19–16:23:29), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 181 modules, 130.3 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`; steps 3 to 5 ran between
   16:23:36 and 16:23:46): see "Root coverage".
4. **Export and check** (`s04_export_check.py`): the unpatched reviewed lean4export writes the roots with their
   complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two worker threads,
   32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted axiom a hard
   error, permit-all disabled. Export 1.409 s, check 0.81 s (the wall times of the step output).
5. **Index** (`s05_index.py`): the export's bytes are parsed independently of nanoda: every record with its kind
   and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing dependency, export = closure
   of the roots, axioms within the three, every root present with the kind Lean reports and with a body, nanoda's
   count = number of records (`coverage/focused-summary.json`; the closure of the public theorem alone is all 3,421
   declarations). In that summary the fields `other_project_constants` (1,074) and `external` (2,323) split the
   non-new records by a NAME prefix, which puts the one project constant with a private name among the external
   ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`; steps 6 to 8 ran between 16:23:53 and 16:24:02): the
   reviewed `Compare.lean`, run unmodified, matches all 3,421 records of the unchanged export against the freshly
   built objects (5.142 s); then the three reviewed fixtures (`controls/results.json`).
7. **Mutation control** (`s07_mutation_control.py`): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`): Lean lists the
   9,981 constants that the project's modules of the closure define, each with its module; every record of the
   export is placed by it (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`). No
   record with a `TurmiteLean` name lacks a project module, and no record defined by a project module lacks a
   `TurmiteLean` name.

Three checks followed the eight steps: the root and source check (`scripts/extra_checks_trf.py`), first against the
focused driver's development output (`step_outputs/root_and_source_checks_on_development_output.txt`, written
16:46:16), then against its run of record at 17:01:48 (`step_outputs/root_and_source_checks_on_record_output.txt`);
the comparison of compiled module files (`scripts/olean_compare_trf.lean.txt`, run with the pinned `lean --run`,
17:02:55–17:03:03, `step_outputs/olean_compare_times.txt`); and the comparison of the roots with the subagent's
inventory of its first phase (`step_outputs/roots_vs_phase1_inventory_output.txt`). `coverage/focused-pretty.txt`
is nanoda's own rendering of the public theorem from the export.

## Order of the work, stated plainly

This check ran BEFORE the focused driver existed and before the runs of record, on the module as the subagent handed
it back after its first phase (it was not changed afterwards: the root and source check after the runs of record
compares every snapshot file with the working tree). The session told the subagent this inventory's counts (24;
1 public, 8 private, 15 auxiliaries) in the brief of the driver phase, so the driver's inventory was not produced
blind to this one; the subagent's own inventory of its first phase preceded this check.

## Failures and reruns

None in the eight steps: the logs hold one run per label, each exiting 0 except the controls, with their expected
codes. The root and source check ran twice by design (development output, run of record). The session's failures
outside this check are listed in `../process/my_failures.txt`.
