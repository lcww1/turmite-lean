# Turmite Lean Formalisation — Project Instructions

## Purpose

This repository contains a Lean 4 formalisation of the finite combinatorial and topological results underlying the Truchet re-gluing reconstruction theorem in the LLRR mathematical research programme.

The immediate objective is Milestone A: finite perfect matchings and alternating-cycle decomposition.

## Directory permissions

The only authorised writable project directory is `turmite-lean/`.

Two additional directories are accessible for reference:

- `vant-hunts/`
- `Turmites/`

**Both reference directories are strictly read-only.**

Under no circumstances may Codex create, modify, delete, rename, move, format, regenerate, or otherwise alter any file or directory within either reference tree.

This prohibition includes:

- Source code and mathematical manuscripts.
- Git metadata, branches, commits and configuration.
- Build outputs, caches, temporary files and logs.
- Generated documentation.
- Hidden files and directories.
- Automatic formatting or dependency updates.

Reading and searching these directories is permitted.

Do not execute commands in either reference directory that could modify its contents.

All generated files, build artefacts, logs and temporary working files must remain inside `turmite-lean/` or another explicitly authorised temporary location outside the protected trees.

If an operation might modify a protected directory, do not execute it.

## Mathematical integrity

The authoritative mathematical references are:

1. `MECHANISM.md`, particularly §12gj v2.
2. `referee3_blind_derivation_2026-10-11.md`.
3. `referee3_report_2026-10-11.md`.

Locate these files in the accessible reference directories.

Do not silently replace the manuscript's definitions with alternative formulations.

Record any ambiguity, missing hypothesis or discrepancy between the references.

Distinguish:

- Definitions introduced in Lean.
- Assumptions supplied by the manuscript.
- Theorems proved by Lean.
- Mathematical claims not yet formalised.

Do not encode the desired theorem as an assumption.

## Lean requirements

Use Lean 4 and Lake through the command line.

All completed theorem files must compile successfully.

No `sorry`, `admit`, unproved axioms, `native_decide`, or equivalent proof placeholders are permitted in final deliverables.

Standard trusted Lean tactics, including `decide` where appropriate, are permitted.

Avoid unnecessary dependencies.

Use descriptive names and document non-obvious mathematical conventions.

## Scope control

Complete Milestone A before attempting Milestone B.

Do not begin Milestones B or C without explicit authorisation.

Do not modify the mathematical manuscripts or simulation code.

Do not make changes outside the authorised writable project directory.

## Verification and reporting

After completing each substantial theorem:

1. Compile the relevant Lean file.
2. Run `lake build`.
3. Record the theorem statement and assumptions.
4. Explain its correspondence with the manuscript.
5. Identify any limitations or unresolved questions.

Provide a concise report distinguishing successful formal verification from incomplete work.

Never report a theorem as formally verified unless the Lean kernel has accepted its proof.

