# Fresh M2.3 comparison — 20261016T164831Z

**M2.3 PASS (O1). Overall M2 remains BLOCKED at the later M2.4 scanner gate.** This is a fresh independent comparison, not a reclassification of the earlier BLOCKED runs.

## Independent snapshots and inspection

The immutable v3 commit `dbeaf12ec4b9ea21edd35af4c630466b9eb60022` was exported into a new baseline directory. A separate candidate export contains the one previously authorised source substitution. Both exports were built without reusing their old build caches and inspected independently using the unchanged Lean inspector. The approved source and inspector hashes remain `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` and `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65`.

| Raw graph output | SHA-256 |
| --- | --- |
| Baseline | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| Candidate | `9f0f81a9d6be271ed7e013c724c2c6a8d98d4f755750b1e7c1dbacd41ade0a73` |

The complete commands, working directories, expected and actual exits, output paths and hashes are retained in `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/gate_summary.json`. The fresh raw graph files are `logs/008_baseline_full_declaration_graph.txt` and `logs/009_candidate_full_declaration_graph.txt`.

## Declaration accounting

| Carrier | Count | Fresh result |
| --- | --- | --- |
| Original project constants | 3,741 | Exact baseline/candidate name sets equal |
| Phase III named declarations | 1,169 | All accounted for |
| Phase III named theorems | 801 | All source statements and elaborated binders reviewed |
| Archived Phase III prefix constants | 1,543 | Named plus 374 generated constants |
| Phase III private auxiliaries | 12 | Included in module ownership comparison |
| Phase III module-owned constants | 1,555 | Prefix constants plus private auxiliaries |
| Frozen combined prefix foundation records | 3,657 | Exact key and membership comparison passed |

Only `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box` changes its elaborated type, proof/value fingerprint, direct dependencies or recursive dependency set. Every other original constant retains its type and value structural fingerprints, direct type/value dependency lists and recursive dependency set. There are no original transitive dependants of the changed theorem. The closed positive certificate itself retains its original type and proof fingerprint and does not depend on the changed theorem.

## Exact authorised theorem change

The baseline has the unintended implicit proof binder `adjacent_star0`. The candidate has exactly two explicit binders `(i : Fin 4)` and `(hi : adjacentGammaFlag i = true)` and no implicit STAR proof argument. Both STAR positions use the existing closed `GammaStarExamples.adjacent_star_positive` theorem. The independently specified signature and telescope control passed before the graph comparison; the expected-type SHA-256 is `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b`.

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

| Fingerprint | Baseline | Candidate |
| --- | --- | --- |
| Type structural fingerprint | `3888142000` | `604270745` |
| Proof/value structural fingerprint | `3761314480` | `640040904` |
| Recursive dependency cardinality | 2,837 | 2,839 |

These structural fingerprints are Lean inspector values, not cryptographic proof hashes. Cryptographic hashes of the full output files are recorded separately.

The direct type and proof/value dependencies each add `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive` and remove the immediate `TurmiteLean.Phase3.Star` reference. `Star` remains present recursively. The only recursively added names are:

- `TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover`
- `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive`

No recursive dependency is removed. The fresh launcher checked this exact two-name difference, the absence of dependants and completion of all theorem/universe controls before allowing M2.4 to begin (`O1_required_dependency_barrier.json`). The source proof commands were not changed during this run.

## Foundations, binders and universe controls

Strict order-insensitive comparison passed for all 3,741 baseline/candidate entries and all 3,657 frozen-prefix/candidate entries. Declaration keys agree exactly. Each raw list contains unique strings before canonicalisation. There are zero membership differences, zero duplicate-bearing records and no axiom outside `propext`, `Classical.choice`, `Quot.sound`.

There are 2,495 fresh raw-order differences against frozen lists. The historical discrepancy record at `postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/foundation_order_discrepancies.json` remains unchanged. Order differences are not axiom changes. Raw outputs and fresh names are preserved in `fresh_foundation_membership_results.json`.

The complete 801-theorem source/binder sweep executed. All 28 Phase III modules other than the aggregate were compiled with `autoImplicit false` overlays. Twenty-six succeeded directly. `GammaPieces` and `GammaSlots` produced their predeclared expected unknown-universe failures, then passed with explicit `universe u v` declarations in scratch overlays. These universe controls do not change any project source. The deliberate `adjacent_star0` unknown-identifier fixture failed as expected. All 50 physical certificate controls passed, including all admitted labels 0 and 3 and all eight exchanged-cell ports.

The 44 retained implicit proof-binder occurrences comprise 39 generated connectivity parameters, four generated structure proof fields and one explicit `LawfulBEq` instance. No new suspect binder was accepted. Exact statements, binders and classifications are retained in `all_801_theorem_binder_checks.json` and `reviewed_implicit_proof_binders.json`; module results are in `noauto_module_controls.json`.

## Limits

This PASS applies to completed M2.3 only. The subsequent archived audit stopped at a lexical scanner false positive. The full 41/59-command M2.4 suite and final whitespace/reference checks did not complete; this comparison does not claim otherwise. Frozen inventories and prior evidence have not been rewritten.
