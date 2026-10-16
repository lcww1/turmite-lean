# M2 resumption — verifier repair checkpoint

**BLOCKED; repair not applied.** Run `20261016T155945Z`. No prior report or failure record was modified.

The initial branch, HEAD, index, tag objects/targets, toolchain, all 3,424 immutable v3 payload hashes, the approved mathematical-source substitution and all 33 existing untracked files matched the retained state. The previous reports, independent type contract, exact failure and sequential driver were inspected. Lean remains 4.34.1.

The original failed inspector was preserved verbatim in `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/failed_inspector_20261016T155945Z.lean.txt`. Its original SHA-256 and actual current SHA-256 are both:

`36dab4d6f9313895738e12e46efc1ac8a72201fccef38b575223c23e5d0972ac`

No inspector bytes changed. The actual minimal diff is empty and is retained as `helper_unchanged.diff`. The proposed two generic `toString` calls were not applied. The pinned runtime does define the generic `ToString UInt64` instance at `Init/Data/ToString/Basic.lean:81`, but compatibility of a repaired inspector was not tested.

The preparation guard incorrectly expected `e.hash.toString` to occur once. It occurs twice because it is also a suffix of `ci.type.hash.toString`. That assertion failed after preserving the old bytes and before applying either substitution. This was an agent preparation error, not an unexpected starting-state difference.

The agent also launched the checkpoint despite that failed preparation. A fresh immutable v3 export built successfully (77 jobs), then the unchanged inspector reproduced the original two `UInt64.toString` errors. The automatic label `repaired_inspector_first` is retained exactly as emitted but is misleading: no repaired helper existed. The new diagnostics and BLOCKED summary remain unchanged; no second inspector/determinism run occurred.

The authorisation requires stopping on unexpected failures. No repair, comparison-policy change, test relaxation or further gate was attempted after this failed checkpoint. `preparation_failure.json`, `inspector_repair_not_applied.json`, `repair_checkpoint_summary.json` and `checkpoint_logs/` preserve the exact outcomes. Review and a newly authorised non-overwriting attempt are required before proceeding.
