# Adjacent-box M2 verification report

**BLOCKED.** M2.1 and M2.2 passed; M2.3 stopped at a new inspector compile error; M2.4 was not run. The approved source change is present but the maintenance milestone is not complete. Date: 2026-10-16.

## Sequential gate results

| Gate | Status | Evidence/result |
| --- | --- | --- |
| Preflight | PASS | Exact v3 payload, original branch/HEAD/index, three M1 reports, manifest and all archival tags verified |
| M2.1 | PASS | Independent exact type; exactly two explicit binders; positive STAR certificate closed; negative marking preserved |
| M2.2 | PASS | All admitted labels 0/3; all eight physical ports; 50 physical certificate types; known unknown-identifier rejection |
| M2.3 | BLOCKED | Baseline full inspector fails at unavailable `UInt64.toString` field syntax |
| M2.4 | NOT RUN | Default build, final aggregates, full read-only A–C2/Phase II audit and final mathematical suite remain pending |

The preliminary fresh candidate and baseline aggregate builds each completed 77 jobs. They establish compilation of the candidate library and immutable baseline. They do not establish the unrun M2.3 comparison or satisfy the separate M2.4 suite by themselves.

## Exact command outcomes

The commands below ran in the fresh candidate export unless their label says baseline. Absolute working directories, timestamps, elapsed times, output paths and SHA-256 values are in `postrelease_adjacent_box_M2_evidence/gate_summary.json`. All eight command logs are durable new files. There are no overwritten or relabelled previous runs.

| Command label | Arguments | Actual exit | Expected exit |
| --- | --- | --- | --- |
| lean_version | `lean --version` | 0 | 0 |
| candidate_aggregate_build | `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` | 0 | 0 |
| independent_signature_and_telescope | `lake env lean scripts/maintenance/AdjacentBoxSignature.lean` | 0 | 0 |
| physical_all_admitted_labels_and_ports | `lake env lean scripts/maintenance/AdjacentBoxPhysical.lean` | 0 | 0 |
| unknown_identifier_expected_rejection | `lake env lean .lake/maintenance_probes/UnknownIdentifier.lean` | 1 | 1 |
| fifty_phase3_physical_certificates | `lake env lean .lake/maintenance_probes/fifty_phase3_physical_certificates.lean` | 0 | 0 |
| baseline_aggregate_build | `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` | 0 | 0 |
| baseline_full_declaration_graph | `lake env lean scripts/maintenance/InspectAdjacentBoxRelease.lean` | 1 | 0 |

The invalid-certificate fixture's exit 1 is an explicitly expected negative control and Gate M2.2 passed. The baseline inspector's exit 1 was unexpected, causes overall BLOCKED status and triggered the mandatory stop. Its full diagnostics are in `docs/postrelease_adjacent_box_M2_evidence/logs/008_baseline_full_declaration_graph.txt`. No candidate full-inspection command ran after it. The complete 801-theorem sweep, both known universe controls and generated/private constant comparison are therefore **not yet rerun in M2**. The frozen M1 sweep remains historical evidence only.

The inspector error is at `scripts/maintenance/InspectAdjacentBoxRelease.lean:79,80`: `.hash` returns `UInt64`, which lacks the `.toString` field used there. This is a verification-code implementation error. It is not a mathematical failure of the corrected theorem, and it is not being hidden by substituting a build-only PASS. The helper is retained exactly as it failed. The supplied M2 prompt requires stopping after any failed check, so no helper correction or later gate was attempted.

Branch setup's first sandbox-blocked attempt (exit 128), its authorised successful retry (exit 0), and the driver exit 1 are recorded in `setup_commands.json`. Python's extraction deprecation warning was informational and did not cause the failure. The export operation validates member paths/types and writes only to the new ignored scratch area.

## What was and was not audited

Nine new regression constants have successful kernel foundation checks, with only `propext`, `Classical.choice` and `Quot.sound`. The original 738 A–C2 signatures/1,552 records, 466 Phase II declarations/2,114 records and 801 Phase III theorem statements remain frozen as historical records. All their source/evidence bytes are preserved, but their required fresh full M2 audit is pending. No claim is made that the original 1,543 Phase III constants or 12 private helpers have passed the attempted M2 comparison.

The verifier was designed to compare every original type, proof/value structural hash, direct dependencies and complete recursively reachable constant set, with only the approved theorem type correction allowed. Because the inspector did not compile, no such completed comparison, proposed inventory or exact recursive delta is available. That absence is explicit; no numeric-count-only substitution or expanded allowlist was used. Existing verifier files were not modified.

The physical checks demonstrate the intended concrete box conclusion on this finite frame. The old universal bridge and old physical port-box theorem remain source-identical and are used in those successful checks. The M1 report's conclusion that no original declaration depended on the example is not being represented as a newly completed M2 dependency analysis.

## Preservation after the failure

Only provenance/preservation checks and report preparation were performed after the blocking failure; no mathematical gate was resumed. `post_failure_preservation.json` records:

- Branch `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`, original tree `2b20047541b8e3466492897b00ad0581234f467c`.
- All 3,424 original files freshly retrieved at the v3 tag have their approved hashes. In the working tree, 3,423 original files are unchanged and the remaining source has exactly the authorised identifier substitution.
- All three M1 reports retain their approved exact hashes. All committed historical successful/failed records are unchanged; the earlier ignored 41+59 successful summaries also retain their known hashes.
- All v1/v2/v3 annotated tag objects and peeled commit targets remain unchanged. The v3 tag object is `edc6024be8d8cffe23acdc600d034417af9c8522`. Origin remains `https://github.com/lcww1/turmite-lean.git`.
- The Git index still has SHA-256 `eca5cebebf1e892c44b75424e421f74a22ddbdee6edd550fa3d2936029006de5`; nothing is staged. The only modified tracked path is `TurmiteLean/Phase3/GammaReturnBoxExamples.lean`.
- Neither protected reference tree was written or used as an execution/output location. No whole-file or append-only condition was imposed on `MECHANISM.md`.

The authorised source hash changed from `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` to `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`. Historical records were not rewritten to adopt this hash.

## File inventory, reproducibility and stopping boundary

New maintenance code consists of:

- `scripts/maintenance/AdjacentBoxSignature.lean` — successful signature/closed-certificate regression.
- `scripts/maintenance/AdjacentBoxPhysical.lean` — successful physical regression.
- `scripts/maintenance/InspectAdjacentBoxRelease.lean` — failed full inspector, retained without correction.
- `scripts/maintenance/verify_adjacent_box_M2.py` — sequential driver; stops and preserves BLOCKED evidence on failure.

The three new M2 reports and durable evidence are untracked, alongside the unchanged three M1 reports. `path_inventory.json` explicitly lists every modified, staged and untracked path. `file_hashes.json` records hashes for the new code/reports/evidence and immutable inputs; it is a verification inventory, not a staging or archival manifest. The ignored exports/fixtures stay under `.lake/maintenance_adjacent_box/M2_20261016T145453Z` and are distinct from the durable review evidence.

The driver refuses to overwrite an existing gate summary. The failed evidence must be retained if a later authorised attempt uses a corrected helper and a fresh output location. No resumption or successful reproducibility claim is made for this blocked run. There was no staging, commit, tag, issue, push, M3 or archival preparation. Stop now for review of the verification-code failure and the remaining gates.
