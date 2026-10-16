# Fresh M2.3 declaration comparison

**BLOCKED at the unchanged frozen-foundation record comparison. M2.4 NOT RUN.** Run `20261016T162342Z`. The repaired inspector compiles and its compatibility/determinism checkpoint passed. This report does not reinterpret the failed gate as PASS.

## Fresh exports and coverage reached

The baseline and corrected candidate were separately extracted from the exact immutable v3 commit into `.lake/maintenance_adjacent_box/exact_20261016T162342Z/baseline` and `/candidate`, with no pre-existing compilation caches. The candidate differs in its mathematical sources only by the already approved identifier substitution. Both aggregate builds completed 77 jobs, and the repaired inspector returned exit 0 independently on both exports. The full baseline output also matches the byte-identical output from the two separate compatibility-checkpoint processes.

Both machine-readable inspection graphs contain every original project name. The driver reached its frozen-foundation assertion only after completing the following preceding checks:

| Check reached before failure | Observed result |
| --- | --- |
| Original project declaration universe | 3,741 names; baseline/candidate sets identical |
| Phase III named declarations/theorems | All 1,169 / 801 present |
| Archived-prefix Phase III constants | 1,543 |
| Phase III generated/private coverage | 374 prefix-generated constants plus 12 private auxiliaries; 1,555 Phase III constants overall |
| Full elaborated type/fingerprint differences | Only `GammaReturnBoxExamples.adjacent_box` |
| Proof/value structural fingerprint differences | Only that same theorem |
| Direct type/value dependency differences | Only that same theorem |
| Recursively reachable dependencies | Unchanged for every other original constant |
| Original dependants of the repaired theorem | None; the pre-failure reverse-closure assertion passed |
| Extra hypotheses in other original declarations | None; their entire types and fingerprints are unchanged |
| Trusted foundations | Inspector accepts only `propext`, `Classical.choice`, `Quot.sound`; no project axiom accepted |

These are reached checks from the interrupted driver and diagnosis of its retained outputs, not an M2.3 PASS verdict. The required later source/binder sweep, known universe controls and final generated-inventory comparison were **not run** after the failed assertion. Both raw graphs and all command logs remain available in the evidence directory.

## Exact approved theorem delta

Affected name: `TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box`.

The freshly inspected **before** type is:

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

The freshly inspected **after** type is:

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

The old implicit `adjacent_star0` binder disappears; `i` and `hi` remain the two explicit arguments. The approved closed certificate appears at both STAR proof positions. The independent contract was preserved verbatim, and its type/arity check passed freshly in M2.1.

| Structural fingerprint | Baseline UInt64 | Candidate UInt64 |
| --- | --- | --- |
| Elaborated type | `3888142000` | `604270745` |
| Proof/value body | `3761314480` | `640040904` |

The mathematical source proof body remains exactly `rw [gamma_return_box_at_entry]` followed by `exact adjacent_boxes _`. The compiled proof/value fingerprint changes as the formerly bound proof argument is replaced by the named closed certificate. No other original proof/value fingerprint changes. The raw inspector serialises fingerprints and exact dependency lists, not full proof-expression text; no extra Lean printing was run after the stop.

For **both** the direct type and direct proof/value dependencies, `TurmiteLean.Phase3.Star` leaves the immediate occurrence list and `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive` enters it. STAR has not been removed as a mathematical obligation: the named certificate proves the same proposition. It remains in the recursive dependency closure.

The full recursively reachable constant set grows from 2,837 to 2,839, adding exactly:

- `TurmiteLean.Phase3.GammaStarExamples.adjacent_cell_cover`
- `TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive`

Nothing is removed recursively. These additions are the existing positive STAR proof and its existing exhaustive adjacent-cell cover. They are the direct consequence of supplying that closed proof. Full before/after records, direct lists and recursive deltas are in `post_failure_theorem_delta.json`; that file is labelled post-failure diagnosis, not a completed gate.

## Blocking record-order discrepancy

The unchanged driver failed at `scripts/maintenance/verify_adjacent_box_M2.py:229`:

```python
assert {n: after[n]['foundations'] for n in project if n.startswith('TurmiteLean.')} == frozen_foundations
```

The inspector serialises axiom names in Lean `Name.lt` order. The driver's retained `foundations()` parser sorts frozen names using Python string order. For example, the actual repaired-theorem record is:

```text
[propext, Classical.choice, Quot.sound]
```

while the parsed frozen record is:

```text
[Classical.choice, Quot.sound, propext]
```

Across the 3,657 records there are **2,495 order-sensitive list differences and zero axiom-set differences**. This diagnosis reads the already produced graphs; it does not relax the assertion, normalize a test to PASS, or resume the gate. `foundation_order_discrepancies.json` preserves every differing list and the membership comparison. The raw frozen inventories remain unchanged.

The blocked comparison is an ordering mismatch in the retained maintenance driver, not a newly observed foundation or mathematical change. A later separately authorised correction could use a consistent canonical ordering on both sides while preserving exact membership, raw evidence and the three-foundation limit. No such driver correction was applied: the present authorisation permits only the two inspector expressions and requires stopping on any M2.3 failure.

## Command outcomes and pending work

| Command | Exact arguments | Actual exit | Expected exit |
| --- | --- | --- | --- |
| `lean_version` | `lean --version` | 0 | 0 |
| `candidate_aggregate_build` | `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` | 0 | 0 |
| `independent_signature_and_telescope` | `lake env lean scripts/maintenance/AdjacentBoxSignature.lean` | 0 | 0 |
| `physical_all_admitted_labels_and_ports` | `lake env lean scripts/maintenance/AdjacentBoxPhysical.lean` | 0 | 0 |
| `unknown_identifier_expected_rejection` | `lake env lean .lake/maintenance_probes/UnknownIdentifier.lean` | 1 | 1 |
| `fifty_phase3_physical_certificates` | `lake env lean .lake/maintenance_probes/fifty_phase3_physical_certificates.lean` | 0 | 0 |
| `baseline_aggregate_build` | `lake build TurmiteLean.Phase3.All TurmiteLean.Phase2.All` | 0 | 0 |
| `baseline_full_declaration_graph` | `lake env lean scripts/maintenance/InspectAdjacentBoxRelease.lean` | 0 | 0 |
| `candidate_full_declaration_graph` | `lake env lean scripts/maintenance/InspectAdjacentBoxRelease.lean` | 0 | 0 |

The invalid-certificate exit 1 is an explicitly expected rejection; M2.1 and M2.2 passed freshly as well as historically. Both inspector commands exited 0; the subsequent Python equality assertion caused driver exit 1. Its timestamp/location and actual/expected driver exit are in `driver_assertion_failure.json`; `gate_summary.json` remains BLOCKED with its original empty assertion message. No record was relabelled.

Not reached: the final default-format candidate inventory probe, the full 801-theorem source/binder controls, both universe controls, the M2.3 PASS marker, default `lake build`, final aggregate rebuild, read-only A–C2/Phase II suite, or M2.4 reference/whitespace gates. The 738-signature/1,552-record and 2,114-record archived suites have not been freshly run in this attempt. No M2.4 result or report is claimed.
