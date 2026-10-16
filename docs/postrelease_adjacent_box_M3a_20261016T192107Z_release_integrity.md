# Release integrity and readiness — 20261016T192107Z

**M3a BLOCKED. Do not stage or begin M3b. Accepted M2 remains PASS.**

The exact 3,863-file cold candidate passed pre/post file-hash equality, but its first verification prerequisite failed: the main-41 helper requires the pinned ignored historical manifest `.lake/phase3_release/20261015T224211Z/committed_snapshot/.lake/closure_audit/verification_summary.json`, SHA-256 `d48fdcc86310ceb2d81728aa25abec17f7a1a9eac8a0dd915b7b4c3e97fb9d0b`, which is not supplied by the proposed payload. The prerequisite command exited 1 instead of 0. Execution stopped without copying ignored dependencies or changing any check.

Cold coverage is **0/41 main checks and 0/59 archived checks**. Default/aggregate builds, fresh signature/physical/binder/foundation/dependency verification, reference-prefix/five-file checks and proposed-file Git whitespace checks were NOT RUN. Historical M2 passed those suites; its acceptance is preserved but is not counted as a fresh M3a rehearsal.

## Exact provisional manifest

| Item | Value |
| --- | --- |
| Canonical manifest | `postrelease_adjacent_box_M3a_20261016T192107Z_evidence/staging_manifest.json` |
| Canonical manifest SHA-256 | `8c3e0edec6f6477b0cd2341826bc10ebef854c102e1fa67b35a549b8d5dd3807` |
| Rendered staging-manifest SHA-256 | `02104ef3f32c49c7d2dfefb1386432e9be1494ebb16a296c86e661037bbaffed` |
| Exact candidate file count | 3,863 |
| Candidate size | 250,058,625 bytes |
| Proposed staging entries | 440: one tracked edit and 439 additions |
| Unchanged v3 files | 3,423 |

This is a BLOCKED provisional proposal, not approval to stage. It explicitly retains all pre-existing M1/M2 evidence, including failures, and excludes ignored caches/Git internals/protected references. New M3a review documents and diagnostics are explicitly outside the candidate proposal. Resolve and review the portable bootstrap/input dependency, then regenerate the manifest and perform a fresh complete rehearsal before requesting M3b approval.

## Final preservation

All 3,424 immutable v3 blobs were retrieved again and match their approved hashes. All 439 pre-existing untracked files and all 88,493 initially ignored paths retain their initial contents/link text. All existing mathematical sources, accepted M2 reports, historical logs, manifests and statuses remain unchanged. The working source retains exactly its pre-existing approved `adjacent_box` edit, SHA-256 `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`. The inspector and comparison driver retain their approved hashes. No existing file was edited during M3a.

| Git item | Final state |
| --- | --- |
| Branch | `maintenance/adjacent-box` |
| HEAD | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |
| Tree | `2b20047541b8e3466492897b00ad0581234f467c` |
| Index SHA-256 | `eca5cebebf1e892c44b75424e421f74a22ddbdee6edd550fa3d2936029006de5`, unchanged |
| Staged entries | None |
| Tracked working change | Only the prior approved `TurmiteLean/Phase3/GammaReturnBoxExamples.lean` edit |
| Origin | `https://github.com/lcww1/turmite-lean.git`, read locally only |
| Future tag | `truchet-lean-v3.0.1-adjacent-box`, absent and not created |

| Preserved annotated tag | Object | Commit target |
| --- | --- | --- |
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |
| `truchet-lean-v3.0-D5a-D5b5b` | `edc6024be8d8cffe23acdc600d034417af9c8522` | `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` |

The working tree is intentionally uncommitted: it retains the prior approved tracked source edit, all 439 original untracked maintenance files and the new M3a review-only outputs. The complete final path list is in `final_path_inventory.json`. No tag or commit was created or moved; no staging, push, remote operation, issue, cleanup, reset, rebase or M3b work occurred.

Neither protected reference tree was modified and no command was executed inside either. M3a did not read or constrain the living manuscript suffix. The approved reference-prefix and five-file checks remain mandatory for the next cold rehearsal; no fresh reference PASS is claimed here.

`final_preservation.json`, `final_provenance_commands.json` and the final hash inventory provide the exact accounting. The canonical manifest, candidate before/after hashes and failed prerequisite logs remain frozen as this attempt's evidence. Stop for human review.
