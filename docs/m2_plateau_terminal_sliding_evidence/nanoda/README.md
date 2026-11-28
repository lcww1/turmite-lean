# Focused exporter and nanoda check of the plateau terminal-sliding modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, 2026-11-28 00:05:39–00:08:28 GMT, one
process at a time under `nice -n 19`, while the subagent was idle (between its second and third phases, after the
verifier's run of record). It is NOT an independent check: the session that ran it also fixed the statements and
directed the work. It is the check that the commission asks for: with the pinned exporter and nanoda, every new safe
declaration and its complete dependency closure, from an isolated snapshot of the final sources, with the roots
reconciled with the verifier's audit, the results bound to source and export hashes, the established axiom policy,
and positive and negative controls. It checks no declaration outside that closure.

## Result

**nanoda: `Checked 3554 declarations with no errors`** (exit 0, empty standard error).

- The 3,554 declarations are the complete dependency closure of the 96 constants that the four modules under
  `TurmiteLean/Highways/PlateauTerminalSliding` define. By defining module (step 8): those 96 (all theorems; none
  private), 26 constants of the plateau first-contact modules (`Contact` 12, `LocalLaws` 7, `StoppedShadow` 7), 20
  constants of the plateau end-strip module `Shadow`, 1,088 constants of other modules of this project (the library),
  and 2,324 constants of Lean's core library. By kind: 2,008 theorems, 1,165 definitions, 112 inductive types, 147
  constructors, 114 recursors, 4 quotient primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3554 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`

## Controls (positive and negative; none computes a stage, a tour or a trajectory, and none fails by a time limit)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real export
  itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: eight mutation controls, one for each of eight theorems chosen by the session
  as principal. In each, ONE record of the export is changed — the theorem is given its own statement expression as
  its body — and nothing else (one line of 317,594 differs, in the body index only). Each mutated export was rejected
  with exit 101 on the same assertion, in under a second: `shifted_data_iff` (line 273,582), `shifted_data_iff_K2`
  (line 273,630), `pi_witness` (line 267,597), `four_differences` (line 269,136), `two_step_slide_iff` (line 276,325),
  `slide_package` (line 277,039), `terminal_alternatives` (line 277,705), `terminal_sliding` (line 316,232). The
  unmutated export's sha256 was the same after each. The rejections are type errors found by the checker, not
  time-outs: each check ran under a limit of 600 seconds and ended in under one.

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  four new modules: 96 (`coverage/source-declarations.jsonl.txt`) — 36 public named theorems (the 28 fixed before the
  work and 8 helpers) and 60 auxiliary theorems that Lean generated under public names (`_proof_`); no definition and
  no private constant. By module: `ShiftedData` 23, `Witnesses` 25, `Slide` 17, `Terminal` 31. All 96 are safe and all
  96 are export roots (`coverage/focused-roots.txt`).
- **Agreement with the verifier's defining-module audit.** The root list equals the name list of the repository
  verifier's `plateau_terminal_sliding_kernel_axiom_audit.txt` — the kernel dependency audit that the verifier makes
  by defining module from the repository's own build, private and generated constants included: 96 names on each
  side, equal as sets, and equal to the inventory. Every root is a record of the export with the kind Lean reports and
  with a body (`step_outputs/root_and_source_checks.txt`).
- **Excluded compiler helpers: none.** The four modules define no partial or unsafe constant
  (`coverage/compiler-helpers.tsv` holds its header line only), so nothing is left out of the export on that ground.
- **Sources.** The check built a snapshot of 167 source files: the four new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`). All 167 equal the working-tree files; the 163 that are tracked do not
  differ from the baseline commit; the four new ones are the modules of this milestone (`ShiftedData.lean`
  `8e33126b…`, `Witnesses.lean` `310cfc6a…`, `Slide.lean` `9c23e108…`, `Terminal.lean` `b47171bf…`), checked at
  00:08:28 GMT, after the verifier's run of record (`step_outputs/root_and_source_checks.txt`).
- **Repository build against this check's build.** The module files that Lake built in the repository and the module
  files of this check's fresh build were compared as data (nothing imported or evaluated): they define the same
  constants with identical types, values and remaining data — `ShiftedData` 23 of 23, `Witnesses` 25 of 25, `Slide`
  17 of 17, `Terminal` 31 of 31 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`).
- **Export hash.** 16,208,897 bytes, 317,594 lines, 294,142 expression records, sha256
  `c1411a99d6829c6e943a0a3adc08bacca9d48685ad014b9a50e494499bea43b1` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).

## Not checked

- Executable behaviour is not audited.
- The modules of the library outside the 167-module closure are not part of this check. Within the closure, only the
  constants that the new declarations depend on are in the export: 67 of the 167 modules define at least one of
  them (`coverage/defining-modules-summary.json`).
- No remote machine was involved; what was checked is a fresh build on the M2 of the files in this repository.

## Inherited and reproduced

- **Inherited and not rerun.** The nanoda audit of the library at `d16bdf03` made by a Codex audit session, as
  `docs/m6_nanoda_audit_record.md` records it, and the focused checks of the four earlier Lean milestones of this
  series, kept under `nanoda/` in `docs/m2_growth_clock_integration_evidence`, `docs/m2_plateau_reduction_evidence`,
  `docs/m2_plateau_end_strip_evidence` and `docs/m2_plateau_first_single_pass_evidence`. The last of the four was run
  by this same session earlier on 2026-11-27; the other three it knows from the notes of the earlier session that
  ran them. It reproduced none of them now, and none of them covers the declarations of this milestone. Of the Codex
  record, this check uses only the committed manifests named under "Method", against which it pins three executables
  (lean4export, nanoda_bin and the pinned `lean`), the eleven reviewed scripts (the comparator among them) and the
  three fixtures.
- **Reproduced now.** Everything in this directory: a fresh build of the 167 modules and the check of 3,554
  declarations. The 26 plateau first-contact constants, the 20 plateau end-strip constants, the 1,088 library
  constants and the 2,324 core constants were checked here again as dependencies of the new roots; whether an earlier
  check covered each of these constants was not examined.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, adapted by exact replacements (`scripts/adapt_nanoda_scripts.py`) from the
driver of the previous Lean milestone, which the session still had in its scratch folder. Of the reviewed audit's own
scripts only the comparator `scripts/Compare.lean` was run (unmodified, in place); its other ten scripts were
hash-checked against the committed manifests and not run (the label "read as models" in `step_outputs/s01_output.txt`
comes from the earlier driver; in this check those scripts were hashed, not displayed). The two reviewed executables and
the comparator were executed in place from the author's review directory
`…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/`. The pins are the manifests COMMITTED in this repository
(`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/`): lean4export `17da1e16…`,
nanoda_bin `44ec7b3f…` and the pinned `lean` `1b370cfc…`, checked in step 1 and again at the end of step 6; the
comparator `scripts/Compare.lean` `63a85ba0…`, checked in step 1 with the other ten reviewed scripts and again in step 6
(`manifests/tools.sha256`); the three control fixtures, each checked when step 6 copied it, before its use
(`manifests/exports_and_fixtures.sha256`). No toolchain or dependency was updated. Times below: the snapshot's and the
build's are the session's clock readings before and after the step; the others are start stamps from `logs/*.json.txt`,
an end time being the start plus the wall time recorded there. `../process/orchestrator_clock.txt`, entry 7, gives the
span of the whole check.

1. **Snapshot** (`s01_snapshot.py`, 00:05:39–00:05:40): the four modules of the working tree and their import closure
   inside `TurmiteLean` — 167 modules: the 4 new ones, the plateau first-contact modules `Contact`, `LocalLaws` and
   `StoppedShadow`, the plateau end-strip module `Shadow`, and 159 library modules; import root
   `TurmiteLean.Highways.PlateauTerminalSliding.Terminal` (`coverage/module-imports.json`). No plateau-reduction and
   no growth-clock module lies in the closure. One closed module, `TurmiteLean.Parity.ReplayTraversal`, lies in it
   (`coverage/closed-modules-in-closure.txt`): its bytes were copied, hashed and compiled like every other file and
   were displayed by no tool call of the session; the session's script audits of the subagent's record found no Read
   tool call naming a closed module (`../process/orchestrator_transcript_audits.txt`, the field "closed modules" of
   the Read row of each phase).
   Sources are refused if they contain a command that runs code at build time (`#eval`, `#reduce`, `#compile`,
   `run_cmd`, `initialize`); none does.
2. **Fresh build** (`s02_build.py`, 00:05:40–00:07:34), serial: each module as `lean -j1 -R . -o <object> <source>`
   in the snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 167 modules, 114.5 s, every
   exit code 0 (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`, `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`, from 00:07:41): see "Root
   coverage".
4. **Export and check** (`s04_export_check.py`, export from 00:07:47, check from 00:07:48): the unpatched reviewed
   lean4export writes the roots with their complete dependencies from the fresh objects. nanoda's policy
   (`configs/focused.json`): two worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly three
   permitted axioms, unpermitted axiom a hard error, permit-all disabled. Export 1.16 s, check 0.74 s (the wall times
   of the step output).
5. **Index** (`s05_index.py`, between the check and the read-back): the export's bytes are parsed independently of
   nanoda: every record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks: no
   missing dependency, export = closure of the roots, axioms within the three, every root present with the kind Lean
   reports and with a body, nanoda's count = number of records (`coverage/focused-summary.json`, which also gives the
   closure of each of the eight theorems of the mutation controls: `shifted_data_iff` 3,338 declarations,
   `shifted_data_iff_K2` 3,348, `pi_witness` 3,346, `four_differences` 3,364, `two_step_slide_iff` 3,370,
   `slide_package` 3,400, `terminal_alternatives` 3,379, `terminal_sliding` 3,524). In that summary the fields
   `other_project_constants` (1,133) and `external` (2,325) split the non-new records by a NAME prefix, which puts
   the one project constant with a private name among the external ones; the exact split is step 8's.
6. **Read-back and controls** (`s06_readback_controls.py`, read-back from 00:07:59, controls at 00:08:02): the
   reviewed `Compare.lean`, run unmodified, matches all 3,554 records of the unchanged export against the freshly
   built objects; then the three reviewed fixtures (`controls/results.json`).
7. **Mutation controls** (`s07_mutation_control.py`, once per theorem, start stamps 00:08:03–00:08:14): described
   under Controls.
8. **Split by defining module** (`s08_defining_modules.py`, `scripts/DefiningModules.lean.txt`, from 00:08:25): Lean
   lists the 9,489 constants that the project's modules of the closure define, each with its module; every record of
   the export is placed by it (`coverage/defining-modules-summary.json`, `coverage/defining-modules-of-export.tsv`).
   No record with a `TurmiteLean` name lacks a project module, and no record defined by a project module lacks a
   `TurmiteLean` name.

Two checks followed the eight steps: the comparison of compiled module files (`scripts/olean_compare_pts.lean.txt`,
00:08:27–00:08:28) and the root and source check (`scripts/extra_checks_pts.py`, 00:08:28).
`coverage/focused-pretty.txt` is nanoda's own rendering of the eight theorems from the export.

## Failures and reruns

None in the eight steps: the logs hold one run per label (step 7 one per theorem), each exiting 0 except the
controls, with their expected codes; the two later checks also ran once each.
