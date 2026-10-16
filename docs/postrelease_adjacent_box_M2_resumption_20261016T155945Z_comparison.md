# M2 resumption — comparison status

**M2.3 NOT RUN; mandatory repair checkpoint BLOCKED.** Run `20261016T155945Z`.

| Operation | Actual result |
| --- | --- |
| Starting-state preflight | PASS |
| Preserve previous failed inspector | PASS; byte-identical copy |
| Apply authorised two-expression repair | NOT DONE; preparation guard failed |
| Fresh immutable v3 aggregate build | PASS; 77 jobs |
| First inspector compile | FAIL; unchanged helper reproduces original error |
| Second inspector / deterministic-output check | NOT RUN |
| Separate fresh baseline/candidate comparison | NOT RUN |
| M2.4 | NOT RUN |

| Retained command label | Exact command | Actual exit | Expected exit |
| --- | --- | --- | --- |
| `immutable_v3_cold_aggregate_build` | `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` | 0 | 0 |
| `repaired_inspector_first` | `lake env lean scripts/maintenance/InspectAdjacentBoxRelease.lean` | 1 | 0 |

The checkpoint export is `.lake/maintenance_adjacent_box/resumption_20261016T155945Z/checkpoint_v3`; it was newly extracted from the immutable v3 tag and had no warm build cache. The initial export payload matched all 3,424 frozen hashes. These facts establish provenance and a successful build, not a completed structural/kernel comparison.

The inspector failed at lines 79 and 80 on `ci.type.hash.toString` and `e.hash.toString`. The preparation assertion had prevented their replacement. The failed log is in `checkpoint_logs/repaired_inspector_first.txt`; its literal label must not be interpreted as evidence that a repaired helper was tested. Command details, timestamps, exit codes and SHA-256 values are in `repair_checkpoint_summary.json`.

No fresh result is claimed for the 801-theorem sweep, 1,543 Phase III constants, 12 private auxiliaries, original-body fingerprints, recursive dependency sets or the exact adjacent-box dependency delta. The retained M2.1/M2.2 results remain historical PASS and were not rerun. The 738 A–C2 signatures/1,552 records and 2,114 Phase II records were not freshly re-audited in this attempt. M2.4 was not run because the prerequisite checkpoint and M2.3 did not pass.

The new run neither reuses nor relabels the original failed M2 records. All original evidence and verifiers remain unchanged. No policy exception or allowlist was broadened. Only report preparation and preservation checks followed the failure.
