# Focused exporter and nanoda check of the plateau first-contact modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, 2026-11-27 15:36–15:39 GMT, one
process at a time under `nice -n 19`, while the subagent was idle (between its first and second phases); a comparison
of compiled module files followed at 15:39:51 GMT, and one read-only check after the verifier's run of record, at
16:13:01 GMT. It is NOT an independent check: the session that ran it also fixed the statements and directed
the work. It covers what the commission asks for — a focused check, with the pinned exporter and nanoda, of every new
safe declaration and its complete dependency closure, from an isolated snapshot built from the final sources — and
nothing else.

## Result

**nanoda: `Checked 3778 declarations with no errors`** (exit 0, empty standard error).

- The 3,778 declarations are the complete dependency closure of the 61 constants that the four modules under
  `TurmiteLean/Highways/PlateauFirstContact` define. By defining module (step 8): those 61 (59 theorems, 2
  definitions; none private), 17 constants of the plateau end-strip modules (`Shadow` 16, `EndStrip` 1), 36 constants
  of the plateau-reduction module `Geometry`, 132 constants of seven growth-clock modules, 1,140 constants of other
  modules of this project (the library), and 2,392 constants of Lean's core library. By kind: 2,170 theorems, 1,218
  definitions, 115 inductive types, 150 constructors, 117 recursors, 4 quotient primitives, 1 opaque constant, 3
  axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3778 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a tour or a trajectory, and none fails by a time limit)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: eight mutation controls, one for each of eight theorems chosen by the session
  as principal. In each, ONE record of the export is changed — the theorem is given its own statement expression as
  its body — and nothing else (one line of 347,638 differs, in the body index only). Each mutated export was rejected
  with exit 101 on the same assertion, in under a second: `lapSymbols_toggleOn_iff` (line 346,437),
  `rotorOf_lapSymbols_toggleOn_ne_iff` (line 342,739), `no_double_pass_of_H1` (line 322,920),
  `first_single_pass_shadow` (line 345,055), `label_shadow_upto` (line 326,570), `gap_bound` (line 328,382),
  `margin_bound` (line 333,500), `first_single_pass_contact` (line 344,844). The unmutated export's sha256 was the
  same after each. The rejections are type errors found by the checker, not time-outs: each check ran under a limit
  of 600 seconds and ended in under one.

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  four new modules: 61 (`coverage/source-declarations.jsonl.txt`) — 45 public named declarations (2 definitions, 43
  theorems: the 30 fixed before the work and 13 helpers) and 16 auxiliary theorems that Lean generated under public
  names (`_proof_`); no private constant. By module: `LocalLaws` 10, `Contact` 14, `StoppedShadow` 11, `Bounds` 26.
  All 61 are safe and all 61 are export roots (`coverage/focused-roots.txt`).
- **Agreement with the verifier's defining-module audit.** The root list equals the name list of the repository
  verifier's `plateau_first_contact_kernel_axiom_audit.txt` — the kernel dependency audit that the verifier makes by
  defining module from the repository's own build, private and generated constants included: 61 names on each side,
  equal as sets, and equal to the inventory. Every root is a record of the export with the kind Lean reports and with a
  body (`step_outputs/root_and_source_checks.txt`).
- **Excluded compiler helpers: none.** The four modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 179 source files: the four new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 179 equal the working-tree files; the 175 that are tracked do not
  differ from the baseline commit; the four new ones are the modules of this milestone (`LocalLaws.lean`
  `122c92e2…`, `Contact.lean` `850bacfa…`, `StoppedShadow.lean` `97fe2fb2…`, `Bounds.lean` `48e0abf5…`), checked after
  the verifier's run of record (`step_outputs/root_and_source_checks.txt`).
- **Repository build against this check's build.** The module files that Lake built in the repository and the module
  files of this check's fresh build were compared as data (nothing imported or evaluated): they define the same
  constants with identical types, values and remaining data — `LocalLaws` 10 of 10, `Contact` 14 of 14,
  `StoppedShadow` 11 of 11, `Bounds` 26 of 26 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`).
- **Export hash.** 17,690,026 bytes, 347,638 lines, 322,839 expression records, sha256
  `3d19c9b38b062fd6f58af074f151dd028c3b9ae31b92f771e26ad4f7a08c67d9` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 179-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 79 of the 179 modules define at least one of
  them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited and not rerun; of them this session opened only the committed manifests named under "Method".** The nanoda
  audit of the library at `d16bdf03` made by a Codex audit session, as `docs/m6_nanoda_audit_record.md` records it, and
  the focused checks of the three earlier Lean milestones of this series, kept under `nanoda/` in
  `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence` and
  `docs/m2_plateau_end_strip_evidence`. This session knows them from the notes of the earlier session that ran those
  three checks and from the driver it left; it reproduced none of them, and none of them covers the declarations of this
  milestone. Of the Codex record, this check uses only the committed manifests named under "Method", against which it
  pins the two executables, the comparator and the three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 179 modules and the check of 3,778
  declarations. The 17 plateau end-strip constants, the 36 plateau-reduction constants, the 132 growth-clock
  constants, the 1,140 library constants and the 2,392 core constants were checked here again as dependencies of the
  new roots; whether an earlier check covered each of these constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts.py`) from the
driver of the previous Lean milestone, which this session took from the scratch archive kept with its notes; the
reviewed audit's own scripts were not run. The two reviewed executables and the comparator were executed in place
from the author's review directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the
manifests COMMITTED in this repository
(`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export `17da1e16…`,
nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, `scripts/Compare.lean` `63a85ba0…`, the three control
fixtures; checked before the run and again after step 6 (`manifests/tools.sha256`). No toolchain or dependency was
updated. Times below: the build's are the session's clock readings before and after the step
(`../process/orchestrator_clock.txt`, entry 7); the others are start stamps from `logs/*.json.txt`, an end time being
the start plus the wall time recorded there.

1. **Snapshot** (`s01_snapshot.py`, before the build): the four modules of the working tree and their import closure
   inside `TurmiteLean` — 179 modules: the 4 new ones, the plateau end-strip modules `Shadow` and `EndStrip`, the
   plateau-reduction module `Geometry`, 7 growth-clock modules (`AreaClock`, `FourLeftFourRight`, `GrowthClock`,
   `TourStarts`, `VisitedBridge`, `WordWalker`, `ZeroTours`) and 165 library modules; import root
   `TurmiteLean.Highways.PlateauFirstContact.Bounds` (`coverage/module-imports.json`). One closed module,
   `TurmiteLean.Parity.ReplayTraversal`, lies in the closure (`coverage/closed-modules-in-closure.txt`): its bytes were
   copied, hashed and compiled like every other file and were displayed by no tool call of the session; the session's
   script audits of the subagent's record found no read of a closed module
   (`../process/orchestrator_transcript_audits.txt`, the line "closed modules" of each phase). Sources are refused if
   they contain a command that runs code at build time (`#eval`, `#reduce`, `#compile`, `run_cmd`, `initialize`); none
   does.
2. **Fresh build** (`s02_build.py`, 15:36:41–15:38:42), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 179 modules, 121.4 s, every
   exit code 0, no warning or error line (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`,
   `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, from 15:38:50): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, to 15:38:58): the unpatched reviewed lean4export writes the roots
   with their complete dependencies from the fresh objects. nanoda's policy (`configs/focused.json`): two worker
   threads, 32 MiB stacks, the Nat and String literal extensions, exactly three permitted axioms, unpermitted axiom
   a hard error, permit-all disabled. Export 1.21 s, check 0.85 s (the wall times of the step output).
5. **Index** (`s05_index.py`, between the check and the read-back): the export's bytes are parsed independently of
   nanoda: every record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing
   dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean reports and
   with a body, nanoda's count = number of records (`coverage/focused-summary.json`, which also gives the closure of
   each of the eight theorems of the mutation controls: `lapSymbols_toggleOn_iff` 1,666 declarations,
   `rotorOf_lapSymbols_toggleOn_ne_iff` 1,668, `no_double_pass_of_H1` 652, `first_single_pass_shadow` 3,425,
   `label_shadow_upto` 3,307, `gap_bound` 3,400, `margin_bound` 3,681, `first_single_pass_contact` 3,764). In that
   summary the fields `other_project_constants` (1,304) and `external` (2,413) split the non-new records by a NAME
   prefix, which puts the 21 project constants with private names among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, to 15:39:11): the reviewed `Compare.lean`, run
   unmodified, matches all 3,778 records of the unchanged export against the freshly built objects; then the three
   reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, once per theorem, 15:39:21–15:39:33): described under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`, to 15:39:36): Lean
   lists the 9,939 constants that the project's modules of the closure define, each with its module; every record of
   the export is placed by it (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`).
   No record with a `TurmiteLean` name lacks a project module, and no record defined by a project module lacks a
   `TurmiteLean` name.

`coverage/focused-pretty.txt` is nanoda's own rendering of the eight theorems from the export.

## Failures and reruns

None in the eight steps: the logs hold one run per label (step 7 one per theorem), each exiting 0 except the
controls, with their expected codes; the two later checks also ran once each.
