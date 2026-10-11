# Release integrity note — truchet-lean-v1.0-A-C2

Recorded UTC: 2026-10-11T21:07:33.670972+00:00.

This note records the user's narrowly authorised whitespace correction and the verification of the resulting archival snapshot. Its final staging manifest below identifies all 106 files for the archival commit. The original [105-file staging manifest](archive_staging_manifest.md), [preparation report](archive_preparation_report.md), and all historical records in `archive_evidence/` and `closure_evidence/` remain byte-identical to the approved preparation. Their hashes and preparation-time Git status remain historical evidence; this note records the sole source-hash exception and one additional documentation file.

## Authorised source-hash exception

The user authorised removal only of the trailing spaces on lines 207 and 213 of [JoinSplitExamples.lean](../TurmiteLean/JoinSplitExamples.lean). Exactly one ASCII space byte was removed from each line: two bytes in total. All other bytes, line endings and line numbers were preserved. The source diff against the previously staged snapshot contained exactly these two corrections. Re-inserting those two spaces reproduces the original SHA-256 hash.

| Version | SHA-256 of `TurmiteLean/JoinSplitExamples.lean` |
|---|---|
| Historical approved source | `44f2b2984b6bcefe6cdaa030025ba3a3229b74024ccbfee380a9211bad589e13` |
| Corrected release source | `22665146e519a991e0d6af886959c871efc2acf027ac94640129acd149bd080f` |

When comparing the release against historical source manifests, accept the new hash only for this path and only for these two whitespace removals. No historical hash has been rewritten. All other 104 files from the original 105-file preparation remain byte-identical. All 92 historical closure-manifest entries were checked with this single explicitly recorded source exception. No other Lean source, manuscript or verification script was modified. Both reference trees, `vant-hunts` and `Turmites`, were kept strictly read-only.

## Verification before the archival commit

The corrected source was restaged using only its explicit path. `git diff --cached --check` then passed. Both commands below completed successfully against the corrected source; the final staging check must also include this note before the archival commit is created.

| Command | Exit status | Started UTC | Finished UTC | Seconds |
|---|---:|---|---|---:|
| `lake build` | 0 | 2026-10-11T21:05:02.819833+00:00 | 2026-10-11T21:05:26.099693+00:00 | 23.279 |
| `sh scripts/verify.sh` | 0 | 2026-10-11T21:05:26.100521+00:00 | 2026-10-11T21:06:13.884184+00:00 | 47.783 |

Toolchain reported by the full verifier:

- `Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
- `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`

Both build runs completed successfully with 35 Lake jobs. The verifier compiled every programme module and the root import, checked all 36 Lean source files, and audited 1,552 kernel dependency records. Only the standard Lean foundations `propext`, `Classical.choice` and `Quot.sound` occur; the proof-source scan and kernel audit passed. The previous milestone's 548 signatures and 1,198 dependency records were also preserved.

All 738 named theorem signatures and all 1,552 kernel dependency records remain byte-identical to the frozen C2 inventories. The generated statement-check file also remains byte-identical to its frozen C2 counterpart.

| Release inventory | Frozen C2 comparison | SHA-256 |
|---|---|---|
| `docs/theorem_statements.txt` | Byte-identical to `docs/closure_evidence/c2_theorem_statements.txt`; 738 named signatures | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| `docs/kernel_axiom_audit.txt` | Byte-identical to `docs/closure_evidence/c2_kernel_axiom_audit.txt`; 1,552 records | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| `scripts/TheoremStatements.lean` | Byte-identical to `docs/closure_evidence/c2_statement_checks.lean.txt` | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` |

The approved POSIX shell and Python 3 prerequisite is retained. The verifier was executed unchanged. Current verification logs are stored in the ignored local build area, outside the committed file manifest; their content hashes are recorded here.

| Local verification log (not committed) | SHA-256 |
|---|---|
| `.lake/archive-release-verification/precommit_build.txt` | `d5e7800f86ca2dd44c2dac6bf642e5a131d15566156c80fceea7ed4f41cae4ce` |
| `.lake/archive-release-verification/precommit_verify.txt` | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` |

## Final staging manifest

This is the complete final inclusion list: the original 105 explicitly approved paths plus `docs/release_integrity_note.md`, giving 106 regular files. Relative to the recorded parent commit `8b26125b14e9ddb8d099678009fa9178a42a6975` on `master`, the intended staged change contains 97 additions and the two previously approved tracked modifications (`README.md` and `TurmiteLean.lean`), giving 99 changed paths. Seven unchanged tracked files remain in the resulting tree. `JoinSplitExamples.lean` is one of the additions to that parent commit; its two-space correction is measured against the historical approved source snapshot.

The list includes all programme sources, root imports, project configuration, verification scripts, signature and dependency inventories, mathematical specifications, milestone reports and historical closure/archive evidence. It excludes Git metadata, ignored build caches, local verification logs and `.DS_Store`.

```text
.github/workflows/lean_action_ci.yml
.gitignore
AGENTS.md
README.md
TurmiteLean.lean
TurmiteLean/AffectedPartition.lean
TurmiteLean/AlternatingGraph.lean
TurmiteLean/Basic.lean
TurmiteLean/BoundingBox.lean
TurmiteLean/BoundingBoxCounterexamples.lean
TurmiteLean/BoundingBoxExamples.lean
TurmiteLean/BoundingBoxReconstruction.lean
TurmiteLean/ComponentCardinality.lean
TurmiteLean/Examples.lean
TurmiteLean/ExchangedArcGeometry.lean
TurmiteLean/ExchangedCells.lean
TurmiteLean/FiniteCardinality.lean
TurmiteLean/FiniteCycles.lean
TurmiteLean/GeometricExamples.lean
TurmiteLean/GeometricSkeleton.lean
TurmiteLean/GeometricSupport.lean
TurmiteLean/JoinSplitExamples.lean
TurmiteLean/JoinSplitIdentity.lean
TurmiteLean/Lattice.lean
TurmiteLean/LocalSurgery.lean
TurmiteLean/Matching.lean
TurmiteLean/OrbitCorrespondence.lean
TurmiteLean/ReconstructionBijection.lean
TurmiteLean/ReconstructionConnectivity.lean
TurmiteLean/ReconstructionExamples.lean
TurmiteLean/SegmentExtraction.lean
TurmiteLean/SegmentGeometry.lean
TurmiteLean/SequentialRepairing.lean
TurmiteLean/SurgeryComputation.lean
TurmiteLean/TilingConnectivity.lean
TurmiteLean/TruchetOrientation.lean
TurmiteLean/TruchetTiles.lean
TurmiteLean/UnaffectedComponents.lean
docs/archive_evidence/build.txt
docs/archive_evidence/command_runs.json
docs/archive_evidence/final_review.json
docs/archive_evidence/inclusion_paths.txt
docs/archive_evidence/inspection.json
docs/archive_evidence/integrity_check.json
docs/archive_evidence/proposed_commit_message.txt
docs/archive_evidence/proposed_tag_message.txt
docs/archive_evidence/reproduction_build.txt
docs/archive_evidence/reproduction_verify.txt
docs/archive_evidence/verify.txt
docs/archive_preparation_report.md
docs/archive_staging_manifest.md
docs/closure_evidence/baseline_manifest.json
docs/closure_evidence/baseline_state.json
docs/closure_evidence/c2_comparison.json
docs/closure_evidence/c2_kernel_axiom_audit.txt
docs/closure_evidence/c2_statement_checks.lean.txt
docs/closure_evidence/c2_theorem_statements.txt
docs/closure_evidence/c2_verification_log.txt
docs/closure_evidence/catalogue_declarations.json
docs/closure_evidence/change_audit.json
docs/closure_evidence/citation_check.json
docs/closure_evidence/command_runs.json
docs/closure_evidence/correspondence_declarations.json
docs/closure_evidence/declaration_index.json
docs/closure_evidence/final_build.txt
docs/closure_evidence/final_c2_comparison.json
docs/closure_evidence/final_state.json
docs/closure_evidence/final_verify.txt
docs/closure_evidence/final_working_tree_manifest.json
docs/closure_evidence/initial_build.txt
docs/closure_evidence/initial_verify.txt
docs/closure_evidence/issues_declarations.json
docs/closure_evidence/manuscript_citations.json
docs/closure_evidence/reference_manifest.json
docs/closure_evidence/report_declarations.json
docs/closure_verification_log.md
docs/formal_theorem_catalogue.md
docs/initial_programme_closure_report.md
docs/kernel_axiom_audit.txt
docs/manuscript_lean_correspondence.md
docs/mathematical_specification.md
docs/milestone_A_report.md
docs/milestone_B1_report.md
docs/milestone_B1_specification.md
docs/milestone_B2_report.md
docs/milestone_B2_specification.md
docs/milestone_C1_geometry_review.md
docs/milestone_C1_report.md
docs/milestone_C1_specification.md
docs/milestone_C2_baseline_kernel_audit.txt
docs/milestone_C2_baseline_theorem_statements.txt
docs/milestone_C2_baseline_verification.txt
docs/milestone_C2_report.md
docs/milestone_C2_specification.md
docs/reconciliation_issues.md
docs/release_integrity_note.md
docs/theorem_statements.txt
docs/verification_log.txt
lake-manifest.json
lakefile.toml
lean-toolchain
scripts/KernelAudit.lean
scripts/TheoremStatements.lean
scripts/generate_statement_checks.py
scripts/verify.sh
scripts/verify_preserved_milestones.py
```

The approved commit message in `docs/archive_evidence/proposed_commit_message.txt` and annotated-tag message in `docs/archive_evidence/proposed_tag_message.txt` are retained unchanged. The intended annotated tag is `truchet-lean-v1.0-A-C2`. This note records pre-commit integrity and verification; verification against the resulting committed snapshot is performed after commit and tag creation. No remote push is authorised or performed.
