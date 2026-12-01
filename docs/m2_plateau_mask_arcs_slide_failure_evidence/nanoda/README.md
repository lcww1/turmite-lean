# Focused exporter and nanoda check of the plateau slide-failure modules (F2 and F3)

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2 on 2026-12-01, one process at a time
under `nice -n 19`, while the subagent was idle: steps 1 to 8 between 20:02:51 and 20:07:34 GMT (after the subagent's
first phase, on the two modules as they are committed), the comparison of compiled module files at 20:30:36, and the
root and source check at 21:02:22 (after both runs of record). The checker is independent of Lean's own
kernel in implementation (nanoda, a separate checker, fed by a separate exporter); the check is NOT independent of
this session, which also fixed the statements and directed the work. It covers what the commission asks for — the
new safe declarations and their dependency closure, exported from an isolated snapshot of the final sources, with the
export roots reconciled with the inventory, checked by the pinned nanoda with controls — and nothing else.

## Result

**nanoda: `Checked 3521 declarations with no errors`** (exit 0, empty standard error).

- The 3,521 declarations are the complete dependency closure of the 18 constants that the two modules under
  `TurmiteLean/Highways/PlateauSlideFailure` define. By defining module (step 8): those 18 (all theorems; 6 with
  private names); 34 constants of the plateau terminal-sliding modules (`ShiftedData` 15, `Witnesses` 12, `Slide` 4,
  `Terminal` 3); 24 of the plateau first-contact modules (`Contact` 12, `StoppedShadow` 6, `LocalLaws` 5, `Bounds`
  1); 20 of the plateau end-strip module `Shadow`; 1,103 constants of other modules of this project (the library);
  and 2,322 constants of Lean's core library. By kind: 1,969 theorems, 1,171 definitions, 112 inductive types, 147
  constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3521 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a tour or a trajectory, and none fails by a time limit)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: three mutation controls, one for each of the three public theorems. In each,
  ONE record of the export is changed — the theorem is given its own statement expression as its body — and nothing
  else (one line of 297,010 differs, in the body index only). Each mutated export was rejected with exit 101 on the
  same assertion, in under a second: `returnMask_arcs_before_firstSinglePass` (line 263,539),
  `two_step_slide_fails_iff` (line 277,170), `two_step_slide_fails_iff_of_lt` (line 297,010). The unmutated export's
  sha256 was the same after each. The rejections are type errors found by the checker, not time-outs: each check ran
  under a limit of 600 seconds and ended in under one.

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 18 (`coverage/source-declarations.jsonl.txt`) — the 3 public theorems fixed before the work
  (`returnMask_arcs_before_firstSinglePass`, `two_step_slide_fails_iff`, `two_step_slide_fails_iff_of_lt`), 3 private
  helper theorems (`originIter_zero_of_even`, `companion_history_label`, `changeMask_other_arc_eq_one`, all in
  `MaskArcs`) and 12 auxiliary theorems that Lean generated, named `<a theorem's name>._proof_1_k` (4 under the first
  public theorem, 5 under the second, 3 under the private `companion_history_label`); no definition. By module:
  `MaskArcs` 11, `SlideFailure` 7. All 18 are safe and all 18 are export roots (`coverage/focused-roots.txt`).
- **Agreement with the focused driver's defining-module audit.** The root list equals the name list of
  `../focused/plateau_slide_failure_kernel_axiom_audit.txt` — the kernel dependency audit that the focused driver
  (`scripts/plateau_slide_failure/`) makes by defining module from the repository's own build, in its run of record:
  18 names on each side, equal as sets, and equal to the inventory. Every root is a record of the export with the
  kind Lean reports and with a body (`step_outputs/root_and_source_checks.txt`).
- **Excluded compiler helpers: none.** The two modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 185 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 185 equal the working-tree files; the 183 that are tracked do not
  differ from the baseline commit; the two new ones are the modules of this milestone (`MaskArcs.lean` `b482ba4d…`,
  `SlideFailure.lean` `c3048b6e…`), checked at 21:02:22 GMT, after both runs of record
  (`step_outputs/root_and_source_checks.txt`).
- **Repository build against this check's build.** The module files that Lake built in the repository and the module
  files of this check's fresh build were compared as data (nothing imported or evaluated): they define the same
  constants with identical types, values and remaining data — `MaskArcs` 11 of 11, `SlideFailure` 7 of 7
  (`step_outputs/olean_compare_lake_vs_fresh_out.txt`).
- **Export hash.** 15,198,073 bytes, 297,010 lines, 273,644 expression records, sha256
  `7e6dc905eee05f288bd2c5ae6d5a8dfd766e927ef24d572ab8639a7ae8e54e9a` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 185-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 70 of the 185 modules define at least one of
  them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the five earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence`, `docs/m2_plateau_first_single_pass_evidence` and
  `docs/m2_plateau_terminal_sliding_evidence`. The last two were run by this same session on 2026-11-27 and
  2026-11-28, as its notes record; the other three it knows from the notes of the earlier session that ran them. It
  reproduced none of them now, and none of them covers the declarations of this milestone. Of the Codex record, this
  check uses only the committed manifests named under "Method", against which it pins the two executables, the
  comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 185 modules and the check of 3,521
  declarations. The 34 terminal-sliding, 24 first-contact and 20 end-strip constants, the 1,103 library constants and
  the 2,322 core constants were checked here again as dependencies of the new roots; whether an earlier check covered
  each of these constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts.py`) from the
driver of the previous theorem milestone (the plateau terminal sliding), which the session took from its own scratch
archive of that milestone; the reviewed audit's own scripts were not run. The two reviewed executables and the
comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the manifests COMMITTED in this
repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export
`17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, `scripts/Compare.lean` `63a85ba0…`, the three
control fixtures; checked before the run and again after step 6 (`manifests/tools.sha256`). No toolchain or
dependency was updated. Times below are the session's clock readings around a step, or the start and end lines that
the step's own command wrote (`step_outputs/step_times.txt`); wall times are those of the step outputs.

1. **Snapshot** (`s01_snapshot.py`, at 20:02:51): the two modules of the working tree and their
   import closure inside `TurmiteLean` — 185 modules: the 2 new ones, the four plateau terminal-sliding modules, the
   four plateau first-contact modules, 2 plateau end-strip modules, 1 plateau-reduction module, 7 growth-clock
   modules and 165 other library modules; import roots `TurmiteLean.Highways.PlateauSlideFailure.MaskArcs` and
   `TurmiteLean.Highways.PlateauSlideFailure.SlideFailure` (`coverage/module-imports.json`). `MaskArcs` reaches 180
   modules (through `PlateauFirstContact.Bounds`, which brings in the plateau geometry and the growth clock),
   `SlideFailure` 168 (through `PlateauTerminalSliding.Terminal`); neither imports the other. One closed module,
   `TurmiteLean.Parity.ReplayTraversal`, lies in the closure (`coverage/closed-modules-in-closure.txt`): its bytes
   were copied, hashed and compiled like every other file and were displayed by no tool call of the session; the
   session's script audits of the subagent's record count no read of a closed module
   (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). Sources are refused if
   they contain a command that runs code at build time (`#eval`, `#reduce`, `#compile`, `run_cmd`, `initialize`);
   none does.
2. **Fresh build** (`s02_build.py`, 20:03:26–20:05:37), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 185 modules, 130.4 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, output written 20:06:14):
   see "Root coverage".
4. **Export and check** (`s04_export_check.py`, 20:06:30–20:06:32): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two
   worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted
   axiom a hard error, permit-all disabled. Export 1.16 s, check 0.63 s (the wall times of the step output).
5. **Index** (`s05_index.py`, output written 20:07:14): the export's bytes are parsed independently of nanoda:
   every record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports
   and with a body, nanoda's count = number of records (`coverage/focused-summary.json`, which also gives the closure
   of each of the three public theorems: `returnMask_arcs_before_firstSinglePass` 3,338 declarations,
   `two_step_slide_fails_iff` 3,398, `two_step_slide_fails_iff_of_lt` 3,490). In that summary the fields
   `other_project_constants` (1,180) and `external` (2,323) split the non-new records by a NAME prefix, which puts
   the one project constant with a private name among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, from 20:07:23): the reviewed `Compare.lean`, run
   unmodified, matches all 3,521 records of the unchanged export against the freshly built objects (4.11 s); then
   the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, once per theorem, between 20:07:23 and 20:07:34): described
   under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`, ending 20:07:34):
   Lean lists the 10,053 constants that the project's modules of the closure define, each with its module; every
   record of the export is placed by it (`coverage/defining-modules-summary.json`,
   `coverage/defining-modules-of-export.tsv`). No record with a `TurmiteLean` name lacks a project module, and no
   record defined by a project module lacks a `TurmiteLean` name.

Two checks followed the eight steps: the comparison of compiled module files (`scripts/olean_compare_psf.lean.txt`,
20:30:36–20:30:43) and the root and source check (`scripts/extra_checks_psf.py`): first against the focused driver's
development output at 20:28:02 (`step_outputs/root_and_source_checks_on_development_output.txt`), then against its
run of record at 21:02:22 (`step_outputs/root_and_source_checks.txt`). `coverage/focused-pretty.txt` is nanoda's
own rendering of the three public theorems from the export.

## Order of the work, stated plainly

This check ran BEFORE the focused driver existed and before the accepted verifier's run of record, on the two modules
as the subagent handed them back (they were not changed afterwards: the root and source check after the runs of
record compares every snapshot file with the working tree). The session told the subagent the inventory's counts
(18; 3 public, 3 private, 12 auxiliaries; 11 and 7) in the brief of the driver phase, so the driver's inventory was
not produced blind to this one; the two were compared by the session's script, name by name.

## Failures and reruns

None in the eight steps: the logs hold one run per label (step 7 one per theorem), each exiting 0 except the
controls, with their expected codes. The root and source check ran twice by design (development output, run of
record); the comparison of compiled module files ran once.
