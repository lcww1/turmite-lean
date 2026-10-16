# Exact M2 verifier compatibility repair

**Compatibility and deterministic-output checkpoint: PASS.** This report certifies only the helper repair checkpoint; overall M2 requires separate M2.3/M2.4 results. Run `20261016T162342Z`.

Preflight confirmed branch `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`, the unchanged Git index, all archival tag objects/targets, the 3,424-file immutable v3 payload, the approved mathematical-source hash, and all 48 previously untracked files. All previous M1/M2 reports, failed attempts and logs remain unchanged. No mathematical source was edited during this run.

## Exact repair and provenance

| Inspector version | SHA-256 |
| --- | --- |
| Original failed bytes | `36dab4d6f9313895738e12e46efc1ac8a72201fccef38b575223c23e5d0972ac` |
| Repaired working inspector | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |

The original bytes were preserved in `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/failed_inspector_before_exact_repair_20261016T162342Z.lean.txt` before editing. Both complete old JSON-field source lines were required to match exactly once. The repair used line-aware matching; it did not count or replace overlapping substrings. Exactly two lines differ, and no selection, traversal, dependency extraction, serialization field, comparison or acceptance rule changed.

```diff
--- before/InspectAdjacentBoxRelease.lean
+++ after/InspectAdjacentBoxRelease.lean
@@ -79,2 +79,2 @@
-      ("type_hash",toJson ci.type.hash.toString),
-      ("value_hash",toJson ((ci.value? (allowOpaque := true)).map (fun e => e.hash.toString) |>.getD "")),
+      ("type_hash",toJson (toString ci.type.hash)),
+      ("value_hash",toJson ((ci.value? (allowOpaque := true)).map (fun e => toString e.hash) |>.getD "")),
```

The generic `ToString UInt64` instance is present in the pinned Lean 4.34.1 source at `Init/Data/ToString/Basic.lean:81`. The repaired calls use that instance; they retain the intended decimal-string representation of the same structural hashes. These UInt64 fingerprints are distinct from the SHA-256 hashes used for files and logs.

## Cold compatibility and determinism checks

A new immutable-v3 export at `/Users/liamwelsh/Claude/turmite-lean/.lake/maintenance_adjacent_box/exact_20261016T162342Z/checkpoint_v3` was built from the verified tag without an existing build cache. The aggregate build completed successfully. The repaired inspector itself was then executed twice, each time with `lake env lean scripts/maintenance/InspectAdjacentBoxRelease.lean`, in independent Lean processes. Both returned exit 0; this is direct helper execution, not inference from a successful library build.

The two raw outputs are byte-identical, SHA-256:

`781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0`

The original driver's unchanged parser accepted the output and checked name uniqueness and dependency-node completeness. Coverage was 3,741 project constants, 1,543 archived-prefix Phase III constants, 1,555 total Phase III constants including the 12 private auxiliaries, and 6,342 reachable graph nodes overall. Every emitted nonempty type/value fingerprint is a canonical decimal string in the UInt64 range. The comparison representation is deterministic under this pinned toolchain.

Exact commands, timestamps, actual/expected exit codes and output hashes are in `postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/repair_checkpoint_summary.json`; full outputs are in its `checkpoint_logs/` directory. The checkpoint implementation is reused verbatim from the retained previous attempt, with output/export paths derived from this new directory. No earlier summary or log was overwritten or relabelled.

The fresh M2 run uses the unchanged `scripts/maintenance/verify_adjacent_box_M2.py` through a small new launcher that changes only the output destination. Its comparison rules and gate order are retained. Only a full M2.3 PASS authorises M2.4; see the separate comparison and final status reports for the resulting verdicts.
