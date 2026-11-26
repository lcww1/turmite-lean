# Focused nanoda audit of the plateau end-strip modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, 2026-11-26 21:59–22:02 GMT, one
process at a time under `nice -n 19`, while the subagent was idle (between its second and third phases); a comparison
of compiled module files followed at 22:02:24, and one read-only check after the verifier's run of record, at
22:29:42. It is NOT an independent audit: the session that ran it also
fixed the statements and directed the work. It covers what the commission asks for — every new safe declaration and
its complete dependency closure, from an isolated snapshot built from the final sources — and nothing else. Times are
the session's clock readings (`date -u`, GMT) taken by its commands around each step.

## Result

**nanoda: `Checked 3795 declarations with no errors`** (exit 0, empty standard error).

- The 3,795 declarations are the complete dependency closure of the 101 constants that the three modules under
  `TurmiteLean/Highways/PlateauSeparation` define. By defining module (step 8): those 101 (99 theorems, 2
  definitions; none private), 37 constants of the plateau-reduction module `Geometry`, 132 constants of seven
  growth-clock modules, 1,132 constants of other modules of this project (the library), and 2,393 constants of Lean's
  core library. By kind: 2,189 theorems, 1,216 definitions, 115 inductive types, 150 constructors, 117 recursors,
  4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3795 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a tour or a trajectory, and none fails by a time limit)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this audit's own export: four mutation controls, one for each principal theorem. In each, ONE record
  of the export is changed — the theorem is given its own statement expression as its body — and nothing else (one
  line of 350,105 differs, in the body index only). Each mutated export was rejected with exit 101 on the same
  assertion, within about a second: `visited_shadow` (line 328,344), `end_strip_records_ne` (line 329,741),
  `end_strip_isolated` (line 341,729), `infinitely_many_isolated_odd_returns` (line 347,950). The unmutated export's
  sha256 was the same after each. The rejections are type errors found by the checker, not time-outs: each check ran
  under a limit of 600 seconds and ended in about one.

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  three new modules: 101 (`coverage/source-declarations.jsonl.txt`) — 37 public named declarations (2 definitions,
  35 theorems: the 32 fixed before the work and 3 helpers) and 64 auxiliary theorems that Lean generated under
  public names (`_proof_`); no private constant. By module: `Shadow` 29, `EndStrip` 48, `Infinitude` 24. All 101 are
  safe and all 101 are export roots (`coverage/focused-roots.txt`).
- **Agreement with the verifier's defining-module audit.** The root list equals the name list of the repository
  verifier's `plateau_separation_kernel_axiom_audit.txt` — the kernel dependency audit that the verifier makes by
  defining module from the repository's own build, private and generated constants included: 101 names on each
  side, equal as sets, and equal to the inventory. Every root is a record of the export with the kind Lean reports
  and with a body (`step_outputs/root_and_source_checks.txt`).
- **Excluded compiler helpers: none.** The three modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The audit built a snapshot of 173 source files: the three new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 173 equal the working-tree files; the 170 that are tracked do not
  differ from the baseline commit; the three new ones are the modules of this milestone (`Shadow.lean`
  `55333f5d…`, `EndStrip.lean` `c31a0151…`, `Infinitude.lean` `2d38be29…`), checked after the verifier's run of
  record (`step_outputs/root_and_source_checks.txt`).
- **Repository build against the audit's build.** The module files that Lake built in the repository and the module
  files of this audit's fresh build were compared as data (nothing imported or evaluated): they define the same
  constants with identical types, values and remaining data — `Shadow` 29 of 29, `EndStrip` 48 of 48, `Infinitude`
  24 of 24 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`).
- **Export hash.** 17,826,678 bytes, 350,105 lines, 325,263 expression records, sha256
  `40b95cc715f0592f208db4307b4839dfeccfe683ee2eb7eacf1432ccbbc76c32` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 173-module closure are not part of this audit. Within the closure, only the
  new constants and those they depend on are in the export: 73 of the 173 modules define at least one record of it
  (`coverage/defining-modules-summary.json`).
- No M5 build was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited, not rerun.** (1) The nanoda audit of the library at `d16bdf03` made by a Codex audit session (18,350
  declarations checked; its 93 compiler-generated `._unsafe_rec` partial helpers were not checked), with its
  separate Codex review (both recorded in `docs/m6_nanoda_audit_record.md`); neither Claude party took part in the
  audit or in the review, or reproduced their proof checks. (2) The focused audits of the two earlier Lean milestones of this series, run by this same session
  (`docs/m2_growth_clock_integration_evidence/nanoda/`: 3,766 declarations;
  `docs/m2_plateau_reduction_evidence/nanoda/`: 3,685 declarations). (3) The independent Codex reviews of those two
  milestones, known to this session through the author's statements in the commissions and, for the review of the
  plateau reduction, also through its `RESULT.json`, which the session read during the paper audit that preceded this
  milestone; neither Claude party took part in them or reproduced their checks. None of these covers the declarations
  of this milestone.
- **Reproduced now.** Everything in this directory: a fresh build of the 173 modules and the check of 3,795
  declarations. The 37 plateau-reduction constants, the 132 growth-clock constants, the 1,132 library constants and
  the 2,393 core constants were checked here again as dependencies of the new roots; that part overlaps with the
  earlier audits and does not extend them.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements from the previous milestone's driver (which
goes back to a driver written after reading the reviewed audit's scripts as text); the reviewed scripts themselves
were not run. The two reviewed executables and the comparator were executed in place from the author's review
directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the manifests COMMITTED in
this repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export
`17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, `scripts/Compare.lean` `63a85ba0…`, the three
control fixtures (`manifests/exports_and_fixtures.sha256`, equal to the committed `exports.sha256`); the tools were
checked before the run and again after it (`manifests/tools.sha256`). No toolchain or dependency was updated.

1. **Snapshot** (`s01_snapshot.py`, 21:59:17): the three modules of the working tree and their import closure
   inside `TurmiteLean` — 173 modules: the 3 new ones, the plateau-reduction module `Geometry`, 7 growth-clock
   modules (`AreaClock`, `FourLeftFourRight`, `GrowthClock`, `TourStarts`, `VisitedBridge`, `WordWalker`,
   `ZeroTours`) and 162 library modules; import root `TurmiteLean.Highways.PlateauSeparation.Infinitude`
   (`coverage/module-imports.json`). One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure:
   its bytes were copied, hashed and compiled like every other file and were displayed to nobody
   (`coverage/closed-modules-in-closure.txt`). Sources are refused if a line begins with `#eval`, `#reduce`,
   `#compile`, `run_cmd`, `initialize` or `builtin_initialize`; none does.
2. **Fresh build** (`s02_build.py`, 21:59:25–22:01:25), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 173 modules, 119.7 s, every
   exit code 0, no warning or error line (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`,
   `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, 22:01:33–22:01:40): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, to 22:01:42): the unpatched reviewed lean4export writes the roots
   with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two worker
   threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted axiom
   a hard error, permit-all disabled. Export 1.2 s, check 0.9 s.
5. **Index** (`s05_index.py`, 22:01:49–22:01:50): the export's bytes are parsed independently of nanoda: every
   record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports
   and with a body, nanoda's count = number of records (`coverage/focused-summary.json`, which also gives the
   closure of each of the four principal theorems: `visited_shadow` 3,325 declarations, `end_strip_records_ne`
   3,708, `end_strip_isolated` 3,718, `infinitely_many_isolated_odd_returns` 3,760). In that summary the fields
   `other_project_constants` (1,280) and `external` (2,414) split the non-new records by a NAME prefix, which puts
   the 21 project constants with private names among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, to 22:01:54): the reviewed `Compare.lean`, run
   unmodified, matches all 3,795 records of the unchanged export against the freshly built objects; then the three
   reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, once per principal theorem, 22:02:03–22:02:10): described under
   Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`, to 22:02:12): Lean
   lists the 9,861 constants that the project's modules of the closure define, each with its module; every record of
   the export is placed by it (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`).
   No record whose name begins `TurmiteLean.` or `_private.TurmiteLean.` lacks a project module, and every record
   defined by a project module has such a name.

`coverage/focused-pretty.txt` is nanoda's own rendering of the four principal theorems from the export.

## Failures and reruns

None in the eight steps: each step was carried out once (step 7 as four runs of its script, one per principal
theorem), and every run exited 0 (the controls with their expected non-zero codes).
