# Fresh M2.3 comparison — 20261016T172349Z

**P2 / M2.3 PASS.** This is a fresh independent run under the unchanged repaired inspector and preserved comparison driver. Overall M2 requires the separate full M2.4 verification.

P1 and all 14 foundation-comparison regressions passed first. Separate clean v3 baseline and approved candidate exports were then built and inspected, without reusing the P1 build directories or old audit results. The one-line UTF-8 harness correction does not alter this comparison driver's code or acceptance criteria. Driver SHA-256 remains `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b`; inspector SHA-256 remains `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11`.

| Compared carrier/control | Fresh result |
| --- | --- |
| Original project constants | 3,741; exact name sets preserved |
| Phase III named declarations | 1,169 |
| Phase III named theorems | All 801 source/binder checks complete |
| Phase III archived-prefix constants | 1,543, including 374 generated constants |
| Phase III private auxiliaries | 12; 1,555 module-owned constants in total |
| Frozen combined-prefix foundation records | 3,657; exact keys and memberships |
| Module controls with `autoImplicit false` | All 28 complete |
| Physical certificate controls | All 50 pass; admitted labels 0/3 and all eight ports |
| Unapproved theorem changes or original dependants | None |
| Foundation membership differences / duplicate records | 0 / 0 |

Only `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box` changes its elaborated type, proof/value structural fingerprint, direct dependencies or recursive dependency set. Other original constants retain their recorded type/value fingerprints and direct/recursive dependencies. The positive certificate itself is unchanged and does not depend on the corrected theorem.

## Exact authorised theorem correction

The old unintended implicit `adjacent_star0` proof binder is absent. The candidate has exactly explicit `(i : Fin 4)` and `(hi : adjacentGammaFlag i = true)` binders. Both STAR arguments use the existing closed `GammaStarExamples.adjacent_star_positive` certificate. The independently frozen signature/telescope check passed before the dependency comparison.

Baseline exact elaborated type:

```lean
∀
  {adjacent_star0 :
    TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)}
  (i : Fin 4) (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) adjacent_star0
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

Candidate exact elaborated type:

```lean
∀ (i : Fin 4) (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (TurmiteLean.Phase3.gammaReturnClass TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

| Inspector fingerprint | Baseline | Candidate |
| --- | --- | --- |
| Type | `3888142000` | `604270745` |
| Proof/value | `3761314480` | `640040904` |
| Recursive dependency count | 2,837 | 2,839 |

These are structural fingerprints, not cryptographic proof hashes. Full raw output files have separate SHA-256 hashes in `gate_summary.json` and the final hash inventory.

The only recursively added dependencies are `TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover` and `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive`. None is removed; there are no original transitive dependants. Direct type/value dependencies each add the positive certificate and remove the immediate `TurmiteLean.Phase3.Star` reference; `Star` remains recursively present. The launcher enforced this exact difference and complete controls before allowing M2.4 to start (`P2_required_dependency_barrier.json`).

## Foundation and binder results

The driver performed strict order-insensitive foundation comparisons for every original project declaration and every frozen prefix record. It checked raw-list uniqueness, string types, exact names and dictionary keys before canonicalisation. The allowed upper bound remains `propext`, `Classical.choice`, `Quot.sound`; no new foundation is accepted. The 2,495 frozen/current raw-order differences remain representation differences, not membership changes; the historical discrepancy record is unchanged. Fresh order names and membership diagnostics are recorded in `fresh_foundation_memberships.json`.

Twenty-six module controls passed directly. `GammaPieces` and `GammaSlots` produced the two predeclared expected universe failures and then passed with explicit scratch `universe u v` declarations. The separate deliberately unknown `adjacent_star0` identifier was rejected as expected. No project source was changed for these controls. All 801 source statements and elaborated binder lists were reviewed; no new suspect binder was accepted. The 44 retained implicit proof-binder occurrences have the established classifications: 39 generated connectivity parameters, four generated structure proof fields and one explicit `LawfulBEq` instance.

The exact statements and binders are in `all_801_theorem_binder_checks.json`; classifications are in `reviewed_implicit_proof_binders.json`; raw module outcomes are in `noauto_module_controls.json`. Exact before/after theorem, binder and dependency records are in `exact_theorem_change.json`; all original constants have comparison records in `all_original_constant_comparisons.json`. All previous PASS/BLOCKED evidence remains unchanged.

M2.4 was started only after these fresh checks completed. Its actual coverage, preservation results and any failure are reported separately; this M2.3 PASS does not substitute for that later suite.
