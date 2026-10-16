# Adjacent-box M2 signature regression

**M2.1 PASS; overall M2 BLOCKED at M2.3.** The source correction and independent signature/physical regression compile. The full original-library type/dependency comparison remains uncompleted because its new inspector failed to compile. Date: 2026-10-16.

## Independent contract provenance

The approved M1 report `docs/postrelease_adjacent_box_defect.md` retains SHA-256 `4456ba00605c4ce6dadde10bb1d5b47f9a72c7a2ebb666cff37ff6948242a48d`. Its intended concrete type was frozen before modifying the source, not inferred from the repaired declaration. The literal contract is preserved in `postrelease_adjacent_box_M2_evidence/approved_expected_type.txt` and in `scripts/maintenance/AdjacentBoxSignature.lean`.

## Before and after types

The fully qualified **before** type below is copied from the approved M1 kernel inspection of the immutable release. The new full baseline inspector did not compile, so it has not freshly reproduced this display in M2.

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

The fully qualified **after** type below is the independently approved contract. M2.1 freshly establishes definitional equality between the repaired declaration's actual type and this exact contract; it is not presented as output of the failed full inspector.

```lean
∀ (i : Fin 4)
  (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (TurmiteLean.Phase3.gammaReturnClass
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox
```

The entire declaration is checked via `@TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box`, preventing ordinary implicit-argument insertion from making a convenience application appear to have the desired arity. A separate metaprogramming check compares `ConstantInfo.type` against the prewritten definition's value using `isDefEq`. Finally, telescope inspection independently verifies exactly two explicit binders with the expected names. These checks address the whole type and visibility; they do not merely instantiate the old implicit STAR assumption.

| Position | Archived binder | Repaired binder |
| --- | --- | --- |
| 1 | implicit `adjacent_star0 : Star ...` | explicit `i : Fin 4` |
| 2 | explicit `i : Fin 4` | explicit `hi : adjacentGammaFlag i = true` |
| 3 | explicit `hi : adjacentGammaFlag i = true` | absent |

The old binder shape comes from the approved M1 inspection. The repaired shape and closed positive certificate were freshly verified by M2.1. The negative certificate for `adjacentGamma 1` is checked at its unchanged concrete type, rather than being confused with the positive `adjacentGamma 0` marking.

## Physical and elaboration regressions

The physical regression proves the admitted-label equivalence `adjacentGammaFlag i = true ↔ i = 0 ∨ i = 3` using a finite checked computation. For every admitted label it proves the intended equality directly through the original physical bridge and original adjacent-port box theorem. A separate theorem applies the repaired example to the same typed goal. The original physical result for all eight ports is also checked. These proofs do not assume the desired conclusion or redefine the frame.

The disposable unknown-certificate fixture is built from the actual declaration text in its original import/open context, renamed to avoid replacing any declaration, with `autoImplicit false` and `adjacent_star0` deliberately restored. It exits 1 with the expected unknown-identifier diagnostic. This is an expected rejection, not the blocking failure. Its bytes are retained as `unknown_identifier_fixture.lean.txt`; it is not in the accepted theorem/kernel inventory. The qualified-certificate positive check exits 0.

M2.2 also checks the types of all 50 archived physical controls. The other 49 are byte-identical as printed types; the repaired example is validated against the independent contract instead of being required to retain its defective type. Details are in `physical_controls.json`.

## Dependency limits and next checks

The source explicitly uses `GammaStarExamples.adjacent_star_positive`, preserving the inferred certificate in `gammaReturnClass` and the old proof body. The full direct/recursive proof-dependency delta has not been computed because M2.3 stopped at the baseline inspector compile failure. No claim is made that all 801 theorem types or generated/private dependencies have passed fresh comparison.

The signature regression emits approved-foundation records for its four named declarations and one generated auxiliary; the physical regression emits records for four further named theorems. All nine use subsets of `propext`, `Classical.choice` and `Quot.sound`. This limited successful audit is not the complete original-library foundation audit required to finish M2.

The new failed inspector and original failure evidence are unchanged. Future review must decide whether to authorise its narrow API correction and a fresh run of M2.3/M2.4; no correction, inventory exemption or weakened test was introduced after failure.
