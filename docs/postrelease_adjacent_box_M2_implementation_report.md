# Adjacent-box M2 implementation report

**BLOCKED — M2 is incomplete; stopped after a verification-helper failure.** Date: 2026-10-16. M2.1 and M2.2 passed. M2.3 did not complete; M2.4 was not run. No test or source was relaxed or corrected after the failure.

## Authorised change and branch

Preflight confirmed branch `phase3-D5-attachments-spec`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`, the clean tracked/index state, the three exact expected untracked M1 reports, all 3,424 v3 payload hashes, the approved manifest hash and all three annotated tag identities. The branch `maintenance/adjacent-box` was then created from that exact commit, retaining the M1 reports. HEAD remains the release commit; no new commit exists.

The first branch-creation attempt could not write Git's index lock inside the default sandbox (exit 128). The authorised retry with Git-metadata permission succeeded (exit 0). This environment restriction preceded mathematical verification; both outcomes are recorded in `setup_commands.json`. The index's final byte hash still equals its initial hash.

The only mathematical-source edit is the approved identifier replacement in `TurmiteLean/Phase3/GammaReturnBoxExamples.lean:37`. All other bytes, line endings, arguments and the proof body are preserved. No `autoImplicit` option was added to that module. Disabling it is confined to new verification files and disposable fixtures.

Zero-context display; the original full-context patch is retained unchanged in `postrelease_adjacent_box_M2_evidence/exact_source.diff`.

```diff
diff --git a/TurmiteLean/Phase3/GammaReturnBoxExamples.lean b/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
index 05045eb..38a107b 100644
--- a/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
+++ b/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
@@ -37 +37 @@ theorem adjacent_box (i : Fin 4) (hi : adjacentGammaFlag i = true) :
-    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) adjacent_star0
+    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
```

| Source version | SHA-256 |
| --- | --- |
| Immutable v3 source | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` |
| Maintenance working source | `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` |

## Independent specification and completed checks

Before the source edit, the concrete expected type was copied from the approved M1 defect report into `postrelease_adjacent_box_M2_evidence/approved_expected_type.txt`, SHA-256 `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b`. Its provenance and capture time are in `independent_contract.json`. It supplies the closed positive STAR theorem at both certificate positions. It was not generated from the repaired declaration.

`scripts/maintenance/AdjacentBoxSignature.lean` proves an independently typed use of `@adjacent_box`, directly checks definitional equality of the declaration's entire type against the prewritten contract, and requires exactly two explicit outer binders named `i` and `hi`. The positive STAR certificate has no outer parameters; the negative result for the different marking `adjacentGamma 1` type-checks unchanged. Gate M2.1 passed.

`scripts/maintenance/AdjacentBoxPhysical.lean` independently proves that the admitted labels are exactly 0 and 3, establishes the actual box equality for every admitted label using `gamma_return_box_at_entry` and `BoundingBoxExamples.adjacent_boxes`, checks use of the repaired theorem, and retains the all-eight-port physical result. The deliberately unknown certificate is rejected under `autoImplicit false`. All 50 archived Phase III physical-control theorem types are checked; 49 match their frozen signatures and the repaired example is subject to the independent M2.1 contract. Gate M2.2 passed. Nine new regression constants, including one generated auxiliary, have only approved foundation dependencies.

Both fresh disposable exports build `TurmiteLean.Phase3.All` and `TurmiteLean.Phase2.All` successfully (77 jobs each). These successful builds do not substitute for the uncompleted full comparison or the unrun M2.4 checks.

## Blocking failure and stop

The first full declaration/dependency probe, run on the immutable baseline export, failed to compile the new `scripts/maintenance/InspectAdjacentBoxRelease.lean`. At lines 79 and 80 it uses `ci.type.hash.toString` and `e.hash.toString`, but Lean 4.34.1 has no `UInt64.toString` field. This is my audit-helper implementation error, not evidence of a mathematical error in the repaired theorem.

The failed command and its complete Lean diagnostics are retained in `docs/postrelease_adjacent_box_M2_evidence/logs/008_baseline_full_declaration_graph.txt`. `gate_summary.json` records expected exit 0, actual exit 1 and status BLOCKED. The helper, failed export, new scripts, and original log have been retained without correction. No full candidate graph was subsequently inspected and no verification gate was continued.

The authorising M2 prompt requires: “If any check fails, retain the failure evidence and stop without relaxing the test or silently changing the specification.” This report and post-failure preservation records implement that stop. A generic `toString` call is a possible narrow follow-up for the helper; it has not been applied. Resumption requires review and a fresh non-overwriting run.

## Remaining obligations and preserved state

The following remain pending: exact comparison of every original named/generated/private constant and recursive dependencies; the complete 801-theorem structural sweep; the exact proof/dependency delta for the repaired example; default `lake build`; the final aggregate rebuild and original A–C2/Phase II read-only audit. No PASS claim is made for M2.3 or M2.4. M0's earlier no-dependant finding is historical evidence, not a substitute for the pending fresh comparison. The new regression wrappers intentionally use the repaired example; they are separate from the original library.

Post-failure provenance checks confirm all 3,424 files remain byte-identical at the immutable v3 tag, and 3,423 of them remain unchanged in the working tree. The sole exception is the approved source substitution. All M1 reports and historical evidence remain unchanged, including the successful old 41+59 audit summaries. All v1/v2/v3 tag objects and targets, the Git index and origin are preserved. Both reference trees were untouched; no new restriction was imposed on the living manuscript suffix.

Only new maintenance verification code, new evidence and these M2 reports were added. The exact modified/staged/untracked path inventory and all payload hashes are recorded in `postrelease_adjacent_box_M2_evidence/path_inventory.json` and `file_hashes.json`. The three M1 reports remain untracked and unchanged; nothing is staged. No issue, commit, tag, push, M3, archival preparation or other mathematical milestone was begun.
