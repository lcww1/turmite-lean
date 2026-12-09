# Focused exporter and nanoda check of the two first-contact visit-count modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-09, one Lean, exporter or
nanoda process at a time, each under `nice -n 19` (started so by the helper of the scripts and, for the comparison of
compiled module files, by the session's command). The eight steps ran as one chain, twice: a development run
between 17:11:58 and 17:14:45 GMT on the two modules as the subagent first handed them back, and the RUN OF RECORD
between 17:33:18 and 17:36:07 GMT on the two modules as they are committed (the subagent changed docstring text only
between the two, in two short phases; `step_outputs/s01_to_s08_run_command.txt` holds both commands). Everything
that the eight-step chain produced and that is placed in this directory is of its run of record, except the one
output file that is named as the development run's; the later checks named below, two of which read the focused
driver's development output, are placed here too. Each step
started after the exit of the one before it. Both chains ran while the subagent was idle, after a hand-back of its
and before the session's next message to it (hand-backs stamped 17:09:12 and 17:32:18 GMT in the copies of its
record; the session's next messages 17:16:46 and 17:37:28). Then: the root and source check against the focused
driver's development output (17:52:58) and against its run of record (18:14:33), the comparison of compiled module
files (18:15:27 to 18:15:35), the comparison of the roots with the subagent's three inventories (17:40:01 and
18:02:56) and the row-by-row comparison with the declarations table of the driver's development output (17:52:57)
and of its run of record (18:14:33). Those are text comparisons that start no Lean process, except the comparison
of compiled module files, which ran while the subagent was idle.

The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
exporter); the check is NOT independent of this session, which also fixed the statements and directed the work. It
covers the new declarations and their dependency closure, exported from an isolated snapshot of the final sources
and checked by the pinned nanoda with controls; the export roots are reconciled with inventories made by other files
than this check's — the subagent's own first one, made before this check ran and blind to it, its two later ones and
the focused driver's, which were not blind to this check's counts. It covers nothing else.

## Result

**nanoda: `Checked 3605 declarations with no errors`** (exit 0, empty standard error).

- The 3,605 declarations are the complete dependency closure of the 64 constants that the two modules
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/VisitCount.lean` and
  `TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean` define. By defining module (step 8): those 64
  (all theorems; 42 with private names); 26 constants of the plateau first-contact modules (`Bounds` 6, `Contact`
  12, `LocalLaws` 5, `StoppedShadow` 3); 7 of `TurmiteLean.Highways.PlateauSeparation.Shadow`, one of the two
  modules of the end-strip milestone in the closure (the class "plateau end-strip modules" of the summary); 24 of
  the top-right-cell module (`PlateauTopRightCell.FirstContact`); 5 of the lower-row-separation module
  (`PlateauLowerRowSeparation.TopRightCell`); 27 of the south-support-side module
  `PlateauSouthSupportSide.SouthSide` (and none of `PlateauSouthSupportSide.SharedBaseCurve`, which `ShortestGap`
  imports: no constant that it defines is in the closure); 1,094 constants of other modules of this project (the
  library); and 2,358 constants of Lean's core library. By kind: 2,040 theorems, 1,163 definitions, 119 inductive
  types, 154 constructors, 121 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3605 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: EIGHT mutation controls, one for each public theorem. In each, ONE record of
  the export is changed — the theorem is given its own statement expression as its body — and nothing else (one line
  of 500,512 differs, in the body index only). Each mutated export was rejected with exit 101 on the same assertion:
  a type error found by the checker. The unmutated export's sha256 was the same after each. The files
  `step_outputs/s01_to_s08_run_of_record_output.txt` (the lines after each `s07` mark) and `controls/` hold these
  figures:

  | public theorem | mutated line | wall time |
  |---|---|---|
  | `firstContact_later_visits_pos` | 263,502 | 1.049 s |
  | `firstContact_later_visits_mod_four` | 289,234 | 1.052 s |
  | `firstContact_four_le_later_visits_of_not_exchanged` | 289,623 | 1.051 s |
  | `firstContact_exchanged_of_gap_three` | 291,329 | 0.982 s |
  | `firstContact_later_counts_of_gap_four_of_not_exchanged` | 296,439 | 0.969 s |
  | `topRight_cell_shares_iff_onGamma_succ` | 499,788 | 0.871 s |
  | `topRight_cell_not_shares_iff_onGamma_succ_succ` | 500,479 | 0.871 s |
  | `topRight_cell_onGamma_succ_xor_succ_succ` | 500,512 | 0.871 s |

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 64 (`coverage/source-declarations.jsonl.txt`), all theorems, no definition. `VisitCount` defines
  42: the five public theorems, 16 private helper theorems, 14 auxiliary theorems that Lean generated under public
  theorems' names (nine under `firstContact_later_counts_of_gap_four_of_not_exchanged`, two each under
  `firstContact_later_visits_pos` and `firstContact_exchanged_of_gap_three`, one under
  `firstContact_four_le_later_visits_of_not_exchanged`; their names end in `._proof_1_<n>` and are not private) and
  7 that Lean generated under private helpers' names. `ShortestGap` defines 22: the three public theorems, 12
  private helper theorems and 7 auxiliary theorems that Lean generated under private helpers' names. All 64 are safe
  and all 64 are export roots (`coverage/focused-roots.txt`).
- **Closure of each public theorem** (`coverage/focused-summary.json`): `firstContact_later_visits_pos` 3,360
  declarations; `firstContact_later_visits_mod_four` 3,448; `firstContact_four_le_later_visits_of_not_exchanged`
  3,472; `firstContact_exchanged_of_gap_three` 3,480; `firstContact_later_counts_of_gap_four_of_not_exchanged`
  3,488; `topRight_cell_shares_iff_onGamma_succ` 3,589; `topRight_cell_not_shares_iff_onGamma_succ_succ` 3,593;
  `topRight_cell_onGamma_succ_xor_succ_succ` 3,488, with only 4 of the 64 new constants among them (it is proved from
  one private helper, not through the two equivalences). No single public theorem has all 3,605 in its closure; the
  64 roots together do.
- **Agreement with the focused driver's defining-module audit.** The focused driver
  (`scripts/plateau_first_contact_visit_count/`) lists, with its own Lean file, every constant whose defining module
  has the prefix `TurmiteLean.Highways.PlateauFirstContactVisitCount`. The names of its audit transcript in the run
  of record are the same 64 as the export roots
  (`step_outputs/extra_root_and_source_checks_on_record_output.txt`), and the defining module and the kind in each
  of the 64 rows of its declarations table equal this check's inventory
  (`step_outputs/rows_vs_inventory_output_record.txt`: 0 differing rows). The driver was written
  after this check, and its brief gave the counts (see "Order of the work").
- **Agreement with the subagent's own inventories.** The subagent listed the modules' constants with its own Lean
  file three times: in its first phase (`../subagent/phase1/inventory_out.txt`, last modified 17:02:22 GMT, before
  this check's first run began at 17:11:58), after its first docstring correction (last modified 17:21:56) and
  after its second (`../subagent/phase1c/inventory_out_1c.txt`, last modified 17:30:50; the roots file of the run of
  record was written at 17:35:39). The session compared the name lists by script: 64 names on each side, equal as
  sets, the same kind and defining module for every name, for each of the three
  (`step_outputs/roots_vs_subagent_inventory_output_phase1.txt`, `…_phase1b.txt`, `…_phase1c.txt`). Only the first
  of the three was made blind to this check: the session's message of 17:16:46 told the subagent this check's counts.
- **Excluded compiler helpers: none.** The modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 186 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 186 equal the working-tree files; no tracked file under
  `TurmiteLean` differs from the baseline commit; the two snapshot files that are not tracked at the baseline are
  the modules of this milestone (`VisitCount.lean`, sha256 `778ca1ab…af24`; `ShortestGap.lean`, sha256
  `54ed2379…4731`). Checked at 18:14:33 GMT, after the six runs of record
  (`step_outputs/extra_root_and_source_checks_on_record_output.txt`).
- **Repository build against this check's build.** The two module files that Lake built in the repository and the
  two of this check's fresh build were compared as data by a scratch program run with the pinned `lean --run`
  (18:15:27 to 18:15:35). The program reads the files with `Lean.readModuleData`; it imports the `Lean` library only,
  loads no module of the project into an environment and computes no stage. Each pair of files defines the same
  constants with identical types, values and remaining data — `VisitCount` 42 of 42, `ShortestGap` 22 of 22
  (`step_outputs/olean_compare_lake_vs_fresh_out.txt`). The two files of each pair differ as bytes (674,448 against
  674,400 bytes and 364,424 against 364,376; `../orchestrator_checks/olean_bytes_compare_output.txt`): the comparison
  is of their constants, not of the files.
- **Export hash.** 27,440,370 bytes, 500,512 lines, 471,235 expression records, sha256
  `5b47d0827130c26d2957cca4f40ea53c2718054e6320cf6bb4e133a24e937831` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed). The development run's export had the same size and the same sha256: the bytes
  that changed between the two runs are docstring text, which the export does not carry.

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 186-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 72 of the project's modules define at least one
  of them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.
- The check is of the eight theorems as stated. Whether a pair of returns with their hypotheses exists is no part of
  it, and neither is any statement of the report that is not a Lean declaration.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the nine earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence`,
  `docs/m2_plateau_terminal_sliding_evidence`, `docs/m2_plateau_mask_arcs_slide_failure_evidence`,
  `docs/m2_top_right_cell_first_contact_evidence`, `docs/m2_lower_row_separation_equality_case_evidence` and
  `docs/m2_south_support_side_shared_base_curve_evidence`. None of them was rerun in this milestone. The list of the
  session's own recorded tool calls whose input names a path in one of these `nanoda/` folders, or the committed
  record of the reviewed audit, is `../orchestrator_checks/my_nanoda_folder_calls_output.txt`:
  each listed call is a Write or an edit of a text of the session that names such a path (its figures for the report
  brief, this README and its drafts, its scripts), a command that runs that listing or displays one of those texts, or
  the one command of 18:10:16 that piped the previous milestone's committed nanoda README, as a blob of 45687bc3, into
  `wc` (its line and byte counts; no content displayed). No listed call displays the content of a file of one of these
  folders. None of them can cover the declarations of this milestone, which did not exist
  then. Of the Codex record, this check uses only the committed manifests named under "Method", against which it
  pins the three executables (lean4export, nanoda_bin and the pinned `lean`), the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 186 modules and the check of 3,605
  declarations. The 26 first-contact constants, the 7 of `Shadow`, the 24 of the top-right-cell module, the 5 of
  the lower-row-separation module, the 27 of `SouthSide`, the 1,094 library constants and the 2,358 core constants
  were checked here as dependencies of the new roots; whether an earlier check covered each of these constants was
  not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts_fcv.py`) from
the driver of the previous Lean milestone (the south support side), which the session took from its scratch files of
that milestone; the adaptation adds one class of defining modules, the previous milestone's two modules, so that the
records they define are counted by name. The scripts placed here are those of the run of record; the development
run's differed in one line, the name of the workspace folder. Of the reviewed audit's own scripts, eleven are hashed
against the committed manifest at step 1, and one of the eleven, the comparator, is run unmodified at step 6; the
session's scripts start none of the other ten (the head of `scripts/common.py` says that the driver never runs a
script of the reviewed audit directory: that sentence does not hold for the comparator). The two reviewed
executables and the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`; the pinned `lean` was executed from the elan toolchain
directory of `leanprover/lean4:v4.34.1` (`scripts/common.py` holds the paths). All are pinned against the manifests
COMMITTED in this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`):
lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, the comparator (the review
directory's `scripts/Compare.lean`, `63a85ba0…`; pinned by digest, not placed here), the three control fixtures;
checked at step 1 and again at the end of step 6 (`manifests/tools.sha256` and the lines of the two steps in
`step_outputs/s01_to_s08_run_of_record_output.txt`). No toolchain or dependency was updated. Times below are those
that the chain's own command wrote into that output file, one before each step; wall times are those of the steps'
own lines.

1. **Snapshot** (`s01_snapshot.py`, 17:33:18): the two modules of the working tree and their import closure inside
   `TurmiteLean` — 186 modules: the two new ones, the two south-support-side modules, the lower-row-separation
   module, the top-right-cell module, the four plateau first-contact modules, 2 plateau end-strip modules, 1
   plateau-reduction module, 7 growth-clock modules and 166 other library modules; no plateau terminal-sliding
   module; import root `TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap`, which imports `VisitCount`
   and `PlateauSouthSupportSide.SharedBaseCurve` (`coverage/module-imports.json`). One closed module,
   `TurmiteLean.Parity.ReplayTraversal`, lies in the closure (`coverage/closed-modules-in-closure.txt`): its bytes
   were copied, hashed and compiled like every other file and were displayed by no tool call of the session; the
   session's script audits of the subagent's record count no read of a closed module
   (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). A source is refused
   if, outside comments, a line begins (after white space) with one of `#eval`, `#reduce`, `#compile`, `run_cmd`,
   `initialize`, `builtin_initialize`; none does. This is a test of line beginnings against that list only: the list
   lacks `run_elab` and `run_meta`, and a command placed after another on one line is not seen. For the new modules
   the focused driver's scan tests more (the head of `scripts/plateau_first_contact_visit_count/check_outputs.py`).
2. **Fresh build** (`s02_build.py`, 17:33:19–17:35:33), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 186 modules, 134.3 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, 17:35:33–17:35:39): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, 17:35:39–17:35:42): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two
   worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted
   axiom a hard error, permit-all disabled. Export 1.464 s, check 0.871 s (the wall times of the step's lines).
5. **Index** (`s05_index.py`, 17:35:42–17:35:43): the export's bytes are parsed independently of nanoda: every
   record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports
   and with a body, nanoda's count = number of records (`coverage/focused-summary.json`). In that summary the fields
   `other_project_constants` (1,131) and `external` (2,410) split the non-new records by a NAME prefix, which puts
   the 52 constants of earlier project modules that have private names among the external ones; the exact split is
   step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, 17:35:43–17:35:49): the reviewed `Compare.lean`, run
   unmodified, matches all 3,605 records of the unchanged export against the freshly built objects (5.11 s); then
   the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, run once for each public theorem, 17:35:51–17:36:07, after
   step 8 in the chain's order): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`,
   17:35:49–17:35:51): Lean lists the 10,089 constants that the project's modules of the closure define, each with
   its module; every record of the export is placed by it (`coverage/defining-modules-summary.json`,
   `coverage/defining-modules-of-export.tsv`). No record with a `TurmiteLean` name lacks a project module, and no
   record defined by a project module lacks a `TurmiteLean` name.

Four kinds of check followed the eight steps: the root and source check (`scripts/extra_checks_fcv.py`), first
against the focused driver's development output
(`step_outputs/extra_root_and_source_checks_on_development_output.txt`, 17:52:58), then against its run of record at
18:14:33 (`step_outputs/extra_root_and_source_checks_on_record_output.txt`); the comparison of compiled
module files (`scripts/olean_compare_fcv.lean.txt`, run with the pinned `lean --run`, 18:15:27 to 18:15:35,
`step_outputs/olean_compare_times.txt`); the comparison of the roots with the subagent's three inventories
(`scripts/roots_vs_subagent_inventory_fcv.py`, the three outputs named above, 17:40:01 for the third inventory and
18:02:56 for the first two); and the row-by-row comparison with the driver's declarations table
(`scripts/rows_vs_inventory_fcv.py`, on the development output at 17:52:57,
`step_outputs/rows_vs_inventory_output_development.txt`, and on the run of record at 18:14:33,
`step_outputs/rows_vs_inventory_output_record.txt`). `coverage/focused-pretty.txt` is nanoda's own rendering of the
eight public theorems from the export.

## Order of the work, stated plainly

The development run of this check came after the subagent's first hand-back of the two modules and before the
focused driver existed. The run of record came after the subagent's two docstring corrections, on the bytes that
are committed (they were not changed afterwards: the root and source check after the runs of record compares every
snapshot file with the working tree), still before the focused driver existed and before the runs of record. The
session told the subagent this inventory's counts (64; 42 in `VisitCount`, 22 in `ShortestGap`) in its message of
17:16:46 and again in the brief of the driver phase, so the subagent's second and third inventories and the driver's
inventory were not produced blind to this one; the subagent's first inventory preceded this check.

## Failures and reruns

None in the eight steps of either run: the logs of the run of record hold one run per label (sixteen labels: the
inventory, the export, the check, the read-back, the split by defining module, the three fixtures and the eight
mutation controls), each exiting 0 except the ten negative controls (the ill-typed fixture, the forbidden-axiom
fixture and the eight mutation controls), with their expected codes. The chain ran twice by design (development
bytes, final bytes), and so did the root and source check and the row comparison (development output, run of
record). The session's failures outside this check are listed in `../process/my_failures.txt`.
