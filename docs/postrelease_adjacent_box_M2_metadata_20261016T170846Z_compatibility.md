# Inspector metadata compatibility — 20261016T170846Z

**P0 PASS; P1 BLOCKED. Overall M2 BLOCKED.** The permitted inspector change was applied exactly. The new compatibility runner then failed while parsing successful Lean output, before any old/new comparison. No later verification was launched.

## P0 preserved state and consumers

Branch is `maintenance/adjacent-box`, HEAD `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`. All 3,424 immutable v3 blobs match the recorded payload. The index is unchanged and empty of staged changes. All three annotated tags retain their objects and targets. The approved mathematical-source hash remains `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`; the comparison driver remains `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b`.

All pre-existing inspector references and classification consumers were searched across repository Python, shell and Lean sources, excluding `.git` and ignored build snapshots. Full search commands and outputs are in `P0_consumers.json`, `inspector_consumers.txt` and `kind_field_consumers.txt`. The live `parse_graph` retains `kind` opaquely; downstream checks compare types, binders, fingerprints, dependency and foundation fields. Its exact `theorem` kind checks use separate frozen named-declaration inventories. Other verifiers derive kind from their own source inventories. Historical checkpoint/comparison launchers do not require the exact axiom classification string; their pinned hash assertions remain historical records and were not rewritten or used as new-run assertions. No existing consumer requires the old output label.

The archived regex has exactly one match in the original inspector: `axiom` at line 48, offset 1966, inside the JSON classification literal. The `.axiomInfo` constructor does not match its word-boundary expression. The archived audit scans nested Phase II sources, top-level archived Lean sources, all `scripts/**/*.lean` and historical `docs/**/*.lean` probes. No archived scanner or scope was changed. The old historical graph contains three actual `.axiomInfo` records: `propext`, `Quot.sound` and `Classical.choice`. Those historical observations do not replace the required fresh comparison.

## Exact authorised change

```diff
--- before/InspectAdjacentBoxRelease.lean
+++ after/InspectAdjacentBoxRelease.lean
@@ -48 +48 @@
-      | .axiomInfo _ => "axiom"
+      | .axiomInfo _ => "primitiveDecl"
```

| Version | SHA-256 |
| --- | --- |
| Before | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |
| After | `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11` |

A byte-level assertion established that this single output-string substitution is the entire change, including unchanged line endings and all other bytes. The `.axiomInfo` branch test, project-primitive rejection, permitted foundations, traversal, output ordering, hashes, types and other output expressions remain byte-identical. The original bytes are retained in `inspector_before_metadata.lean.txt`.

## Actual P1 execution and first failure

A new immutable-v3 baseline export was built without an existing build cache. Its Phase II/III aggregate build passed (exit 0). Direct independent execution of the repaired inspector also passed (exit 0), yielding `P1_logs/baseline_new_inspector.txt`, SHA-256 `c226c2d03a56f2248b0e5dc2a95e4eb619a73cd8ad2f673f3d84409ab9a9ad0d`.

Immediately afterwards my new `run_P1_compatibility.py` passed the byte return value of its command helper into the unchanged driver's text parser. This raised `TypeError: startswith first arg must be bytes or a tuple of bytes, not str`. The parent runner exited 1. This is a new harness error, not a failed Lean compilation or a mathematical discrepancy. The exact failure and traceback are retained in `P1_compatibility_summary.json`, `P1_failure_diagnosis.json` and `P1_harness_failure_terminal.txt`.

The summary's `independent_compilation` flag remains false because its assignment follows parsing; the exception prevented that assignment. The summary is preserved unchanged. Its explicit inspector command record with exit 0 is the evidence of successful direct compilation; no P1 PASS is inferred from it.

## Unrun P1 obligations

The old inspector was not executed in this export. No old/new record comparison completed, the candidate compatibility export was not built, and no semantic normalisation result exists. The targeted archived scanner check and disposable real-declaration rejection fixture were not reached. There is no fresh full foundation regression run. The failed harness was not repaired or rerun after stopping. Later prepared runner files remain unexecuted preparation evidence.

The required normalised comparison must still establish equality of declaration names and all type/value, binder, dependency, foundation, fingerprint and other fields, allowing only the documented `axiom` to `primitiveDecl` output label for actual `.axiomInfo` records. This obligation remains open.
