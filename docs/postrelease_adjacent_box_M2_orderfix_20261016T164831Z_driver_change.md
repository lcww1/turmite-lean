# Foundation-order comparison repair — O0

**O0 PASS.** Overall M2 status is reported separately after the fresh O1/O2 gates. Run `20261016T164831Z`.

The only existing code file changed during this run is `scripts/maintenance/verify_adjacent_box_M2.py`. Its original bytes were preserved as `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/driver_before_orderfix.py.txt` before editing.

| Version | SHA-256 |
| --- | --- |
| Before | `936380a1109da510d52ad77f087c88d2198e51889f641c415ce14daa99b71963` |
| After | `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b` |

The approved mathematical source remains SHA-256 `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac`. The repaired Lean inspector remains SHA-256 `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65`. Neither was edited. All historical reports, BLOCKED statuses, raw discrepancies, verifiers and inventories remain unchanged.

## Exact comparison semantics

Each foundation dictionary must contain string declaration keys and list-valued entries containing unique strings. Both inputs are checked before any conversion to `frozenset`. Duplicate names are rejected, including identical duplicate-bearing lists on both sides. Every name must belong to the unchanged upper bound `{propext, Classical.choice, Quot.sound}`. Dictionary keys must agree exactly; canonical memberships must then agree exactly. Missing/extra declarations and any axiom addition/removal remain failures.

The frozen-record parser is unchanged. It still returns Python-sorted raw lists and does not remove duplicates; duplicate detection occurs afterwards. The inspector's Lean ordering and all raw outputs are unchanged. No baseline is regenerated or silently adopted.

The original compound per-declaration assertion retains its recursive-dependency equality. Foundation equality is now checked over the complete baseline/candidate dictionary of 3,741 names, including the repaired example, and separately over all 3,657 frozen prefix records. The original theorem, body, inventory, direct/recursive dependency and allowed-exception logic is otherwise unchanged. This changes the representation comparison, not the mathematical trust boundary.

```diff
--- before/verify_adjacent_box_M2.py
+++ after/verify_adjacent_box_M2.py
@@ -55,0 +56,21 @@
+
+
+def foundation_memberships(records):
+    assert isinstance(records, dict), 'Foundation records must be a dictionary'
+    canonical = {}
+    for name, raw in records.items():
+        assert isinstance(name, str), 'Foundation declaration names must be strings'
+        assert isinstance(raw, list), 'Foundation entries must be lists'
+        assert all(isinstance(ax, str) for ax in raw), 'Foundation names must be strings'
+        assert len(raw) == len(set(raw)), 'Duplicate foundation names'
+        names = frozenset(raw)
+        assert names <= FOUNDATIONS, 'Unapproved foundation name'
+        canonical[name] = names
+    return canonical
+
+
+def assert_same_foundations(expected, actual):
+    left = foundation_memberships(expected)
+    right = foundation_memberships(actual)
+    assert left.keys() == right.keys(), 'Foundation declaration keys differ'
+    assert left == right, 'Foundation memberships differ'
@@ -216 +237 @@
-                assert bc == ac and b['foundations'] == a['foundations'], n
+                assert bc == ac, n
@@ -223,0 +245,2 @@
+        assert_same_foundations({n: before[n]['foundations'] for n in project},
+                                {n: after[n]['foundations'] for n in project})
@@ -229 +252,2 @@
-        assert {n: after[n]['foundations'] for n in project if n.startswith('TurmiteLean.')} == frozen_foundations
+        assert_same_foundations(frozen_foundations,
+                                {n: after[n]['foundations'] for n in project if n.startswith('TurmiteLean.')})
```

## Isolated tests before the full driver

All 14 isolated processes returned their exact expected exits: 3 valid inputs were accepted and 11 invalid inputs were rejected with the expected assertion diagnostic. Raw ordered inputs are retained and valid comparisons confirm that inputs are not mutated. The matrix covers permuted/identical/empty memberships, missing and additional allowed axioms, an unauthorised fourth axiom, duplicates on either or both sides, missing/extra declaration keys, a genuine baseline/candidate membership change, nonstring names and incorrect spelling.

Case inputs, exact commands, timestamps, outputs and SHA-256 values are in `foundation_test_cases.json`, `O0_regression_summary.json` and `O0_logs/` in the evidence directory. An expected rejection is a passing negative test, not an unexpected gate failure. The full driver was launched only after this checkpoint completed with PASS.

The fresh launcher configures a new evidence destination and independently enforces the authorisation's exact two-added-dependency barrier before M2.4 may start. It does not modify the driver's theorem/dependency comparison code or broaden any allowlist. The historical 2,495 order differences remain recorded as raw-order discrepancies; fresh membership differences are reported separately.
