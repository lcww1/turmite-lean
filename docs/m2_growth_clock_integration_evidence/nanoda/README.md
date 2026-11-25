# Focused nanoda audit of the growth-clock modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, 2026-11-25 00:01–00:05 GMT, one
process at a time under `nice -n 19`. It is NOT an independent audit: the session that ran it also directed the
integration. It covers what the commission asks for — the new roots and their complete dependencies — and nothing
else.

## Result

**nanoda: `Checked 3766 declarations with no errors`** (exit 0, empty standard error).

- The 3,766 declarations are the complete dependency closure of the 417 safe constants that the nine modules under
  `TurmiteLean/Highways` define: those 417 (314 theorems, 91 definitions, 4 inductive types, 4 constructors,
  4 recursors; 106 of them private), 805 other constants of this project (the library modules they rest on) and
  2,544 constants of Lean's core library. By kind: 2,103 theorems, 1,264 definitions, 116 inductive types,
  156 constructors, 118 recursors, 4 quotient primitives, 2 opaque constants, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly
  these, as a hard error otherwise.
- The export is exactly the closure of the selected roots (no declaration outside it, no dependency missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3766 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`
- Controls, same binary and policy: the reviewed audit's three fixtures gave exit 0 (`Checked 4 declarations with
  no errors`), exit 101 (ill-typed body: the definitional-equality assertion) and exit 1 (`export file declares
  unpermitted axiom "AuditControl.forbidden"`), as in the reviewed audit. One control beyond it: this audit's own
  export with ONE record changed — the theorem `TurmiteLean.Highways.EdgeClock.sharp_zero_clock` given its own
  statement as body (line 341,151; one line of 369,420 differs) — was rejected with exit 101 on the same assertion.

## Not checked

- **Two compiler-generated helpers**, `TurmiteLean.Highways.orbit._unsafe_rec` and
  `TurmiteLean.Highways.AreaClock.sites._unsafe_rec` (`coverage/compiler-helpers.tsv`): partial definitions that
  Lean creates for execution. They are not exported and not checked here, as in the reviewed audit; no selected
  constant uses either (checked in step 3). The repository verifier's audit lists them among its 419 records.
- Executable behaviour is not audited.
- The rest of the library — every `TurmiteLean` module outside the 60-module closure — is not part of this audit
  (see "Inherited and reproduced").
- The M5 build was not checked by nanoda; what was checked is a fresh build on the M2 of the files in this
  repository.

## Inherited and reproduced

- **Inherited, not rerun:** the nanoda audit of the whole library at `d16bdf03` made by a Codex audit session and
  its separate Codex review, recorded in `docs/m6_nanoda_audit_record.md` with the citation bundle
  `docs/m6_nanoda_audit_record_evidence/`. It covers the 312 modules of that commit. It does not cover the nine
  growth-clock modules, and neither Claude party took part in it or reproduced its proof checks.
- **Made in this milestone:** everything in this directory. The 805 library constants and 2,544 core constants in
  the count above were checked here as dependencies of the new roots, from a fresh build of the 51 library modules
  of the closure; those 51 source files are the ones of `d16bdf03` (no tracked library file differs from the
  baseline), so that part overlaps with the inherited audit and does not extend it.

## Method (source to export, step by step; scripts in `scripts/`, outputs in `step_outputs/`)

The driver scripts are the session's own, written after reading the reviewed audit's scripts as text; the reviewed
scripts themselves were not run. The two reviewed executables and the comparator were executed in place from the
author's review directory `…/review-artifacts/nanoda-20261121T101021Z-d16bdf03/` and are pinned against the
manifests COMMITTED in this repository
(`docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/binaries.sha256` and
`audit-material.sha256`): lean4export `17da1e16…`, nanoda_bin `44ec7b3f…`, the pinned `lean` `1b370cfc…`,
`scripts/Compare.lean` `63a85ba0…`, the three control fixtures; checked before the run and again after it
(`manifests/tools.sha256`). Versions, from the committed `manifests/PINS.md`: lean4export at revision `076e8e57…`
(exporter metadata 3.1.0), nanoda_lib at `0da9f98f…` (Cargo package 0.4.32), Lean 4.34.1.

1. **Snapshot** (`s01_snapshot.py`, 00:01:44): the nine modules of the working tree and their import closure inside
   `TurmiteLean` — 60 modules (9 new, 51 library), import roots `TurmiteLean.Highways.EdgeClock` and
   `TurmiteLean.Highways.VisitedBridge` — copied to a fresh workspace and hashed (`manifests/snapshot.sha256`,
   `coverage/module-imports.json`). No closed Replay module is in the closure. Sources are refused if they contain
   a command that runs code at build time (`#eval`, `#reduce`, `#compile`, `run_cmd`, `initialize`), as the
   reviewed scope check does; none does.
2. **Fresh build** (`s02_build.py`, 00:01:51–00:02:28): each module as `lean -j1 -R . -o <object> <source>` in the
   snapshot, in import order, with only the freshly built objects on `LEAN_PATH`: 60 modules, 36.7 s, every exit
   code 0, no warning or error line (`logs/project-build.stdout.txt`, `logs/module-build-logs.txt`,
   `manifests/oleans.sha256`).
3. **Inventory and roots** (`s03_inventory_select.py`, `scripts/Inventory.lean.txt`): Lean lists every constant
   whose defining module is one of the nine: 419 (`coverage/source-declarations.jsonl.txt`). The 417 safe ones are
   the export roots (`coverage/focused-roots.txt`); the two partial helpers are listed and left out. Four of the
   419 carry `TurmiteLean.Parity` names (on-demand auxiliary lemmas of library definitions; see the manifest, §4);
   they are roots like the others. The root list equals the repository verifier's audit list minus the two
   helpers.
4. **Export and check** (`s04_export_check.py`, 00:03:12–00:03:15): the unpatched reviewed lean4export writes the
   roots with their complete dependencies from the fresh objects: 18,645,696 bytes, 369,420 lines, 344,670
   expression records, sha256 `18281ba817d301a7b85dae7f15d4ede88bba5734e0ba5d71e56ee8cef41872f7`
   (`manifests/exports_and_fixtures.sha256`; the export itself is not committed). nanoda's policy
   (`configs/focused.json`): two worker threads, 32 MiB stacks, the Nat and String literal extensions, exactly
   three permitted axioms, unpermitted axiom a hard error, permit-all disabled. Export 1.2 s, check 1.0 s.
5. **Index** (`s05_index.py`): the export's bytes are parsed independently of nanoda (the reviewed index's parser,
   restricted): every record with its kind and direct dependencies (`coverage/focused-records.jsonl.txt`); checks:
   no missing dependency, export = closure of the roots, axioms within the three, every root present with the kind
   Lean reports and (theorems, definitions, opaque constants) with a body, nanoda's count = number of records
   (`coverage/focused-summary.json`, which also gives the closure of each of 35 principal theorems).
6. **Read-back and controls** (`s06_readback_controls.py`, 00:03:23–00:03:28): the reviewed `Compare.lean`, run
   unmodified, matches all 3,766 records of the unchanged export against the freshly built objects; then the three
   reviewed fixtures (`controls/results.json`).
7. **Mutation control** (`s07_mutation_control.py`, 00:04:47–00:04:49): described under Result.

Link to the repository's own build: the module files that Lake built for the verifier and the module files of this
audit's fresh build differ as bytes but define the same constants with identical types, values and remaining data —
419 of 419 (`step_outputs/olean_compare_lake_vs_fresh_out.txt`; in that output the labels "M5 file" and "M2 file"
are the comparison script's fixed labels and stand here for the Lake build and the fresh build).

`coverage/focused-pretty.txt` is nanoda's own rendering of the 35 principal statements from the export.

## Failures and reruns

None in the seven steps: each ran once and exited 0 (the controls with their expected non-zero codes).
