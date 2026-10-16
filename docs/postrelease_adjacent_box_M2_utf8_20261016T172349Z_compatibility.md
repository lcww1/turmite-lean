# UTF-8 harness correction and fresh P1 compatibility — 20261016T172349Z

**Isolated interface controls PASS; P1 PASS.** Overall M2 status is reported separately after the later gates.

## Scope and preservation

Every existing project file was preserved. The failed harness and evidence at `postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/` remain unchanged and BLOCKED. The new harness is a fresh copy with exactly one changed line; all other bytes and verification criteria are identical:

```diff
--- failed/run_P1_compatibility.py
+++ fresh/run_P1_compatibility.py
@@ -29 +29 @@
-    return data
+    return data.decode('utf-8')
```

| Harness | SHA-256 |
| --- | --- |
| Preserved failed original | `6d92d9a6978f321f016eeccf4083d302b3a5b9ba374d81aa87be9f4ab724beca` |
| Fresh corrected copy | `7098e389305acb28412d450be2134092366360cd824dc1599ab9497c65b5207a` |

The subprocess output is still recorded and hashed as raw bytes. Only the returned value is decoded explicitly as UTF-8 using the default strict error handling before it reaches the unchanged text parser. No parser, inspector, mathematical source, historical scanner, acceptance criterion, expected result or frozen inventory was changed during this run. The inspector retains its previously authorised `primitiveDecl` label and SHA-256 `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11`.

## Small isolated interface test

The test extracts and executes the exact command-helper function from each harness and uses the actual unchanged `parse_graph` consumer. The valid fixture includes the Unicode name `Interface.Γ`; its JSON record parses exactly and the raw output bytes/hash remain identical.

| Control | Expected exit | Actual exit | Result |
| --- | --- | --- | --- |
| `old_expected_type_error` | 1 | 1 | EXPECTED REJECTION |
| `corrected_utf8_roundtrip` | 0 | 0 | PASS |
| `invalid_utf8_expected_rejection` | 1 | 1 | EXPECTED REJECTION |

The failed original reproduces its known bytes/text `TypeError` as an explicit negative control. The corrected valid UTF-8 interface passes, while invalid UTF-8 still raises `UnicodeDecodeError`. Invalid input is not silently replaced or ignored. These were declared expected outcomes before execution, and no expected result was revised. Commands, exits, diagnostics and hashes are retained in `interface_summary.json`, `interface_logs/` and `interface_cases/`.

## Fresh P1 execution

Separate baseline and corrected-candidate compatibility exports were extracted from immutable v3 into new directories without build caches. Each passed its aggregate build and separate new/old inspector executions. For each of the 6,342 records in each export, declaration-name sets and every field are identical after exactly the permitted semantic normalisation: `primitiveDecl` becomes the old `axiom` label only for the three original actual `.axiomInfo` declarations `Classical.choice`, `Quot.sound`, `propext`.

No theorem type, binder, proof/value or type fingerprint, direct dependency, foundation list, module ownership, result, project flag or other field differs within either old/new comparison. The baseline/candidate mathematical difference itself is reserved for the separate fresh M2.3 comparison.

The unchanged archived scanner accepted the repaired inspector (exit 0). It rejected a real forbidden declaration in a disposable ignored scratch fixture with the required exit 1 and diagnostic. The fixture was scanned, not compiled as an accepted theorem. The scanner, its regex and scope were not changed. Both positive and negative scanner controls completed before P1 was marked PASS.

All eight P1 commands and the two full comparisons are recorded in `P1_compatibility_summary.json`. Raw inspection outputs and their SHA-256 values are:

| Inspection | SHA-256 |
| --- | --- |
| `baseline_new_inspector` | `c226c2d03a56f2248b0e5dc2a95e4eb619a73cd8ad2f673f3d84409ab9a9ad0d` |
| `baseline_old_inspector` | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| `candidate_new_inspector` | `f3ac84c6a875b18ccee64ac7aa63bb62edabe9ad469035c63aea9e4219268257` |
| `candidate_old_inspector` | `9f0f81a9d6be271ed7e013c724c2c6a8d98d4f755750b1e7c1dbacd41ade0a73` |
| `archived_scanner_repaired_inspector` | `6048365ee4e5b8dd7d61754797fb5801a837d64e43bfb48adf9540feb66903d7` |

## Gate ordering

After P1 PASS, all 14 pre-existing foundation-comparison regressions were rerun without changing their code or expected results. Three valid cases were accepted and eleven invalid cases rejected as expected, including changed membership, added/unauthorised axioms, duplicates, missing/extra keys, wrong types and spelling. Their new execution records are in `O0_regression_summary.json` and `O0_logs/`; the filename retains the existing runner convention, but these are fresh results from this run.

Only after those checks passed was the unchanged fresh M2.3/core M2.4 launcher invoked. A PASS in this compatibility report does not itself claim completion of M2.3 or M2.4. The final status report identifies the actual later outcomes and any unrun work.
