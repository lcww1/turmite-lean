# Focused nanoda audit of the plateau-reduction modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, 2026-11-25 20:58–21:02 GMT (two
further light steps at 21:24), one process at a time under `nice -n 19`, while the subagent was idle. It is NOT an
independent audit: the session that ran it also fixed the statements and directed the work. It covers what the
commission asks for — the new declarations and their complete mathematical dependency closure — and nothing else.

## Result

**nanoda: `Checked 3685 declarations with no errors`** (exit 0, empty standard error).

- The 3,685 declarations are the complete dependency closure of the 106 constants that the three modules under
  `TurmiteLean/Highways/Plateau` define. By defining module (step 8): those 106 (97 theorems, 9 definitions; 3 of
  them private), 288 constants of the nine growth-clock modules, 848 constants of other modules of this project
  (the library), and 2,443 constants of Lean's core library. By kind: 2,108 theorems, 1,196 definitions,
  112 inductive types, 147 constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly
  these, as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3685 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`
- Controls, same binary and policy: the reviewed audit's three fixtures gave exit 0 (`Checked 4 declarations with
  no errors`), exit 101 (ill-typed body: the definitional-equality assertion) and exit 1 (`export file declares
  unpermitted axiom "AuditControl.forbidden"`), as in the reviewed audit. One control beyond it: this audit's own
  export with ONE record changed — the theorem `TurmiteLean.Highways.Plateau.zeroGap_lt` given its own statement as
  body (line 354,149; one line of 355,955 differs) — was rejected with exit 101 on the same assertion. No control
  computes a stage, a tour or a trajectory.

## Root coverage, and source and export correspondence

- **Roots.** Lean lists every constant whose defining module is one of the three new modules: 106
  (`coverage/source-declarations.jsonl.txt`): 62 public named declarations (7 definitions, 55 theorems), 41
  auxiliary constants under public names (39 `_proof_` theorems, 2 `match_` definitions) and 3 private constants.
  All 106 are safe and all 106 are export roots (`coverage/focused-roots.txt`). The root list equals the name list
  of the repository verifier's `plateau_kernel_axiom_audit.txt` (106 names, equal sets), and every root is a record
  of the export with the kind Lean reports and with a body (`step_outputs/root_and_source_checks.txt`).
- **Excluded compiler helpers: none.** The three modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
  (The two `._unsafe_rec` helpers of the growth-clock modules, excluded in the previous audit, are not constants of
  these modules and no selected constant uses them.)
- **Sources.** The audit built a snapshot of 167 source files: the three new modules and their import closure
  inside `TurmiteLean` (`manifests/snapshot.sha256`). All 167 equal the working-tree files; the 164 that are
  tracked do not differ from the baseline commit; the three new ones are the modules of this milestone
  (`Geometry.lean` `4a5af720…`, `Exponential.lean` `f11d052d…`, `Polynomial.lean` `3ab408f6…`).
- **Repository build against the audit's build.** The module files that Lake built for the verifier and the module
  files of this audit's fresh build differ as bytes but define the same constants with identical types, values and
  remaining data — 106 of 106 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`; the modules are read as data,
  nothing is imported or evaluated).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 167-module closure are not part of this audit. Within the closure, only
  the constants that the new declarations depend on are in the export: 62 of the 167 modules define at least one of
  them (`coverage/defining-modules-summary.json`).
- No M5 build was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited, not rerun.** (1) The nanoda audit of the library at `d16bdf03` made by a Codex audit session (18,350
  declarations checked; its 93 compiler-generated `._unsafe_rec` partial helpers were not checked), with its
  separate Codex review (`docs/m6_nanoda_audit_record.md`); neither Claude party took part in it or reproduced its
  proof checks. (2) The focused audit of the nine growth-clock modules in the previous milestone
  (`docs/m2_growth_clock_integration_evidence/nanoda/`), run by this same session: 3,766 declarations. (3) An
  independent Codex review of that integration, known to this session only through the author's statement in the
  commission of this milestone (a fresh build of the 60-module closure, all 419 kernel-audit records matched, a
  byte-identical fresh export, nanoda checking of 3,766 declarations); neither Claude party took part in it or has
  seen its material. None of the three covers the declarations of this milestone.
- **Reproduced now.** Everything in this directory: a fresh build of the 167 modules and the check of 3,685
  declarations. The 288 growth-clock constants, the 848 library constants and the 2,443 core constants were checked
  here again as dependencies of the new roots; that part overlaps with the earlier audits and does not extend them.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted from the previous milestone's driver (which was written after
reading the reviewed audit's scripts as text); the reviewed scripts themselves were not run. The two reviewed
executables and the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the manifests COMMITTED in this
repository (`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export
`17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`, `scripts/Compare.lean` `63a85ba0…`, the three
control fixtures; checked before the run and again after it (`manifests/tools.sha256`).

1. **Snapshot** (`s01_snapshot.py`, 20:58:17): the three modules of the working tree and their import closure
   inside `TurmiteLean` — 167 modules: the 3 new ones, the 9 growth-clock modules and 155 library modules; import
   roots `TurmiteLean.Highways.Plateau.Exponential` and `TurmiteLean.Highways.Plateau.Polynomial`
   (`coverage/module-imports.json`). One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in the closure
   (it is imported by the chain of `EqualVisitedDuration`): its bytes were copied, hashed and compiled like every
   other file and were displayed to nobody (`coverage/closed-modules-in-closure.txt`). Sources are refused if they
   contain a command that runs code at build time (`#eval`, `#reduce`, `#compile`, `run_cmd`, `initialize`); none
   does.
2. **Fresh build** (`s02_build.py`, 20:58:29–21:00:28): each module as `lean -j1 -R . -o <object> <source>` in the
   snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 167 modules, 118.1 s, every exit
   code 0, no warning or error line (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`,
   `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, 21:00:40): see "Root coverage".
4. **Export and check** (`s04_export_check.py`, 21:01:12–21:01:14): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects: 17,980,530 bytes, 355,955 lines, 331,798
   expression records, sha256 `98b1485d156bcf046be4d249c958b201c638792a2802c9bfd9e435088cf8d4d4`
   (`manifests/exports_and_fixtures.sha256`; the export itself is not committed). nanoda's policy
   (`configs/focused.json`): two worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly
   three permitted axioms, unpermitted axiom a hard error, permit-all disabled. Export 1.2 s, check 1.0 s.
5. **Index** (`s05_index.py`, 21:01:21): the export's bytes are parsed independently of nanoda: every record with
   its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no missing dependency, export =
   closure of the roots, axioms within the three, every root present with the kind Lean reports and with a body,
   nanoda's count = number of records (`coverage/focused-summary.json`, which also gives the closure of each of
   the 42 principal declarations: the 7 definitions and the 35 theorems fixed before the work). In that summary the fields
   `other_project_constants` (1,042) and `external` (2,537) split the non-new records by a NAME prefix, which puts
   the 94 project constants with private names among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, 21:01:30–21:01:35): the reviewed `Compare.lean`, run
   unmodified, matches all 3,685 records of the unchanged export against the freshly built objects; then the three
   reviewed fixtures (`controls/results.json`).
7. **Mutation control** (`s07_mutation_control.py`, 21:01:35–21:01:36): described under Result.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`, 21:24:36–21:24:44,
   added after the seven steps; it changes nothing they produced): Lean lists the 9,735 constants that the
   project's modules of the closure define, each with its module; every record of the export is placed by it
   (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`). No record with a
   `TurmiteLean` name lacks a project module, and no record defined by a project module lacks a `TurmiteLean` name.

`coverage/focused-pretty.txt` is nanoda's own rendering of the 42 principal declarations from the export.

## A correction to the previous milestone's README (an error of this session)

`docs/m2_growth_clock_integration_evidence/nanoda/README.md` says that the 3,766 declarations of that audit are
the 417 new constants, "805 other constants of this project" and "2,544 constants of Lean's core library". Those
two figures came from the same name-prefix test as step 5's fields here, and it put ONE library constant with a
private name among the core constants. Counted from that audit's own lists (its inventory by defining module for
the 417, the record names for the rest), the split is 417, 806 and 2,543. The same figures stand again in its line 47 ("The 805 library constants and 2,544 core constants"). The
one constant is `_private.TurmiteLean.Parity.FiniteSupport.0.TurmiteLean.Parity.dedup.match_1.splitter`. The total
of 3,766 and every check of that audit are unaffected; the committed file is not changed.

## Failures and reruns

None in the eight steps: each ran once and exited 0 (the controls with their expected non-zero codes).
