# Formal theorem catalogue — Phase II D1–D4b

This publication catalogue extends the immutable A–C2 catalogue. It separates general finite combinatorics, general Truchet geometry, and unformalised LLRR participants/dynamics. All listed declarations have kernel-accepted exact types; definitions/Bijections are identified as such. Signature counts are not counts of independent mathematical results.

The library uses Lean 4.34.1 and Std without external Lake packages. Full audit additionally requires Lake, a POSIX shell and Python 3 standard library. The principal geometric hypothesis is `SegmentExtraction.Terminates T F`; current physical interpretation additionally needs `SequentialRepairing.AgreeOutside T U F`. No general finite-support closure, Born/origin identification, planar Jordan hypothesis or scaling law is hidden in these statements.

## Theorem hierarchy and dependency diagram

```mermaid
flowchart TD
  A[A finite matchings and full-Q orbit pairs] --> B1[B1 half-edge extraction under termination]
  B1 --> B2[B2 actual curve reconstruction]
  B2 --> C1[C1 arc support and exact integer cell boxes]
  B2 --> C2[C2 fixed-F intermediates and physical surgery]
  C2 --> D1[D1 canonical entry/end and exit/start carriers]
  D1 --> D2[D2 native orbit reconstruction and two-orbit fibre]
  D2 --> D3[D3 final interval support and boxes]
  C1 --> D3
  D1 --> L[D4b local physical switch and current permutation]
  L --> P[D4b same-family products and order independence]
  L --> O[D4b native current quotient]
  A --> O
  C2 --> O
  O --> J[D4b current curve bridge and native surgery ledger]
  P --> E[Physical examples and negative identities]
  J --> E
  J -. additional unproved participant/topology/bin interfaces .-> FUT[Future scope; D5 not begun]
```

The D4b quotient proof adapts only short finite bookkeeping from D2. B2/C1/C2 geometry is reused; the new switch and native-relation definitions remain independent of desired curve/count conclusions.

## Principal appendix list

| Anchor | Core declarations | Hypotheses and transfer boundary |
|---|---|---|
| [A — matching components and paired full-Q orbits](#a-core) | `TurmiteLean.AlternatingGraph.componentOrbitPairBijection`, `TurmiteLean.AlternatingGraph.component_exactly_two_orbits`, `TurmiteLean.AlternatingGraph.shared_edge_two_singletons` | Two perfect matchings; finite port enumeration only for finite-cycle/cardinality refinements. New Phase II geometry does not replace A. |
| [B1/B2 — extracted geometry and actual reconstruction](#extraction) | `TurmiteLean.ExchangedCells.port_cardinality`, `TurmiteLean.SegmentExtraction.finite_affected_implies_termination`, `TurmiteLean.SegmentExtraction.segment_edge_cardinality`, `TurmiteLean.Reconstruction.reconstructionBijection`, `TurmiteLean.SequentialRepairing.segment_matching_transport` | T,F,h; old finiteness is a sufficient condition for h. Curve classes are independently defined. Transport requires AgreeOutside. |
| [C1/C2 — boxes and physical surgery foundation](#c1-c2) | `TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction`, `TurmiteLean.SequentialRepairing.intermediateBijection`, `TurmiteLean.LocalSurgery.split_iff_entry_sides_connected`, `TurmiteLean.AffectedPartition.local_surgery`, `TurmiteLean.JoinSplitIdentity.endpoint_identity_nat`, `TurmiteLean.JoinSplitIdentity.individual_counts_order_independent` | C1 final boxes: T,F,h. C2 current bridge/surgery: h, AgreeOutside and cell membership; singleton termination is derived. Existing results are transferred, not reproved. |
| [D1 — canonical interval carrier](#d1-carrier) | `TurmiteLean.Phase2.intervalEntryBijection`, `TurmiteLean.Phase2.intervalStartBijection`, `TurmiteLean.Phase2.interval_exactly_one_entry_exit`, `TurmiteLean.Phase2.entry_port_cardinality` | T,F,h. The carrier is the fixed S-edge quotient, canonically labelled by entries or exits; cardinality 2|F| without M>0. |
| [D1 — successor, direction and native relation](#d1-successor) | `TurmiteLean.Phase2.segmentPermutation`, `TurmiteLean.Phase2.segment_successor_formula`, `TurmiteLean.Phase2.segment_successor_end`, `TurmiteLean.Phase2.segment_successor_start`, `TurmiteLean.Phase2.interval_power_add`, `TurmiteLean.Phase2.IntervalOrbit`, `TurmiteLean.Phase2.intervalOrbitSetoid`, `TurmiteLean.Phase2.physical_local_routing` | T,F,h; local routing additionally supplies two distinct same-cell entries and the actual old-arc pairing identities. No orbit/curve definition is used to construct the successor. |
| [D2 — one native orbit per curve and the two-full-orbit fibre](#d2-orbits) | `TurmiteLean.Phase2.interval_orbit_iff_port_orbit`, `TurmiteLean.Phase2.interval_orbit_iff_connected`, `TurmiteLean.Phase2.intervalOrbitComponentBijection`, `TurmiteLean.Phase2.intervalOrbitReconstructionBijection`, `TurmiteLean.Phase2.interval_reconstruction_class`, `TurmiteLean.Phase2.interval_orbit_fiber_cardinality` | T,F,h. One native class equals one S/R component and one final affected curve. Two distinct full-Q classes lie over it, including singleton parallel cases. |
| [D3 — raw interval support and final support reconstruction](#d3-support) | `TurmiteLean.Phase2.intervalGeometricSegmentBijection`, `TurmiteLean.Phase2.interval_box_exact`, `TurmiteLean.Phase2.interval_empty_box`, `TurmiteLean.Phase2.orbit_support_reconstruction`, `TurmiteLean.Phase2.component_entry_at_same_cell`, `TurmiteLean.Phase2.orbit_exchanged_support_entry` | T,F,h. Raw optional boxes are empty for empty segments. Exchanged cells are curve-specific; use R for a same-cell entry witness. |
| [D3 — exact physical/skeleton boxes](#d3-box) | `TurmiteLean.Phase2.orbit_box_exact`, `TurmiteLean.Phase2.orbit_box_curveBox`, `TurmiteLean.Phase2.orbit_box_skeletonBox`, `TurmiteLean.Phase2.orbit_box_on_enumeration`, `TurmiteLean.Phase2.orbit_box_orientation` | T,F,h; enumerate all interval labels for alternate hull representations. Exact integer cell extrema are inherited from C1; no diameter/bin or current-U box theorem. |
| [D4b — actual physical toggle](#d4-local) | `TurmiteLean.Phase2.physical_pairing_table`, `TurmiteLean.Phase2.cellOppositePermutation`, `TurmiteLean.Phase2.current_pairing_toggle_right`, `TurmiteLean.Phase2.current_pairing_toggle_left` | U,F,x:F.CellIn; no outside agreement for algebra. Independently defined physical side switch, not a global perfect matching. |
| [D4b — current successor and independent factors](#d4-factors) | `TurmiteLean.Phase2.currentSegmentPermutation`, `TurmiteLean.Phase2.current_successor_formula`, `TurmiteLean.Phase2.current_successor_start`, `TurmiteLean.Phase2.current_permutation_final`, `TurmiteLean.Phase2.interval_end_switch_two_labels`, `TurmiteLean.Phase2.interval_start_switch_two_labels`, `TurmiteLean.Phase2.current_switch_right`, `TurmiteLean.Phase2.current_switch_left`, `TurmiteLean.Phase2.current_switch_right_relative`, `TurmiteLean.Phase2.current_switch_left_relative`, `TurmiteLean.Phase2.current_switch_left_factor_static` | T,F,h,U,x:F.CellIn. End/right and start/left factors are separately defined and have exact two-label supports. Factor conjugacy is not successor conjugacy. |
| [D4b — ordered products](#d4-products) | `TurmiteLean.Phase2.interval_end_switch_commute`, `TurmiteLean.Phase2.interval_start_switch_commute`, `TurmiteLean.Phase2.end_product_perm`, `TurmiteLean.Phase2.start_product_perm`, `TurmiteLean.Phase2.order_products_independent`, `TurmiteLean.Phase2.current_permutation_prefix_factorisation`, `TurmiteLean.Phase2.final_permutation_factorisation` | Fixed T,F,h; current-U prefixes are algebraic and need no AgreeOutside. Orders are duplicate-free and cover F. Commutation stays within one endpoint family. |
| [D4b — independent current quotient and actual intermediate curves](#d4-current-orbits) | `TurmiteLean.Phase2.CurrentIntervalOrbit`, `TurmiteLean.Phase2.currentIntervalOrbitSetoid`, `TurmiteLean.Phase2.current_interval_orbit_iff_connected`, `TurmiteLean.Phase2.currentIntervalOrbitComponentBijection`, `TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection`, `TurmiteLean.Phase2.current_reconstruction_at` | Fixed interval carrier, varying U quotient. Component bridge needs no agreement; actual U-curve bridge additionally requires AgreeOutside T U F and composes with C2. |
| [D4b — split/join criterion and native ledger](#d4-surgery) | `TurmiteLean.Phase2.current_split_iff_interval_orbit`, `TurmiteLean.Phase2.current_switch_cycle_count`, `TurmiteLean.Phase2.currentNativeOrbitCount`, `TurmiteLean.Phase2.current_native_count_eq_affected`, `TurmiteLean.Phase2.current_stage_cycle_ledger`, `TurmiteLean.Phase2.current_endpoint_cycle_ledger`, `TurmiteLean.Phase2.current_event_total`, `TurmiteLean.Phase2.current_event_counts_order_independent` | Native count is independently defined by its finite quotient. Physical interpretation requires h and agreement; Order-stage agreement and singleton termination are derived. |
| [Verified negative identities](#counterexamples) | `TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ`, `TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update`, `TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation`, `TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation`, `TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ`, `TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure` | Actual adjacent blank geometry and extracted S; no abstract matching substituted. The generic abstract neutral-switch counterexample remains an A–C2 result, separately scoped. |

## Exact declarations and assumptions

The type inventories expose implicit parameters. The hypotheses stated in the complete types below are authoritative; explanatory descriptions do not replace them.

<a id="a-core"></a>

### A — matching components and paired full-Q orbits

Two perfect matchings; finite port enumeration only for finite-cycle/cardinality refinements. New Phase II geometry does not replace A.

[TurmiteLean.AlternatingGraph.componentOrbitPairBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:306), def.

```lean
@TurmiteLean.AlternatingGraph.componentOrbitPairBijection : {P : Type u_1} →
  (G : TurmiteLean.AlternatingGraph P) → TurmiteLean.Bijection G.Component G.OrbitPair
```

[TurmiteLean.AlternatingGraph.component_exactly_two_orbits](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:208), theorem.

```lean
@TurmiteLean.AlternatingGraph.component_exactly_two_orbits : ∀ {P : Type u_1} (G : TurmiteLean.AlternatingGraph P)
  (p : P),
  G.orbitClass p ≠ G.orbitClass (G.segment.mate p) ∧
    ∀ (o : G.OrbitClass), G.orbitComponent o = G.component p ↔ o = G.orbitClass p ∨ o = G.orbitClass (G.segment.mate p)
```

[TurmiteLean.AlternatingGraph.shared_edge_two_singletons](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/OrbitCorrespondence.lean:318), theorem.

```lean
@TurmiteLean.AlternatingGraph.shared_edge_two_singletons : ∀ {P : Type u_1} (G : TurmiteLean.AlternatingGraph P)
  (p : P),
  G.segment.mate p = G.repairing.mate p →
    G.Q p = p ∧
      G.Q (G.segment.mate p) = G.segment.mate p ∧
        (∀ (q : P), G.Connected p q ↔ q = p ∨ q = G.segment.mate p) ∧ ∀ (q : P), G.Orbit p q ↔ q = p
```

<a id="extraction"></a>

### B1/B2 — extracted geometry and actual reconstruction

T,F,h; old finiteness is a sufficient condition for h. Curve classes are independently defined. Transport requires AgreeOutside.

[TurmiteLean.ExchangedCells.port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/ExchangedCells.lean:33), theorem.

```lean
TurmiteLean.ExchangedCells.port_cardinality : ∀ (F : TurmiteLean.ExchangedCells),
  TurmiteLean.HasCardinality F.Port (4 * F.size)
```

[TurmiteLean.SegmentExtraction.finite_affected_implies_termination](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SegmentExtraction.lean:23), theorem.

```lean
TurmiteLean.SegmentExtraction.finite_affected_implies_termination : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.AffectedOldFinite T F → TurmiteLean.SegmentExtraction.Terminates T F
```

[TurmiteLean.SegmentExtraction.segment_edge_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/GeometricSkeleton.lean:74), theorem.

```lean
TurmiteLean.SegmentExtraction.segment_edge_cardinality : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (termination : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.HasCardinality (TurmiteLean.SegmentExtraction.matching T F termination).Edge (2 * F.size)
```

[TurmiteLean.Reconstruction.reconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/ReconstructionBijection.lean:34), def.

```lean
TurmiteLean.Reconstruction.reconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (termination : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.GeometricSkeleton.graph T F termination).Component
        (F.AffectedComponents (F.switchConfiguration T))
```

[TurmiteLean.SequentialRepairing.segment_matching_transport](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SequentialRepairing.lean:33), theorem.

```lean
TurmiteLean.SequentialRepairing.segment_matching_transport : ∀ (T U : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (hT : TurmiteLean.SegmentExtraction.Terminates T F) (hU : TurmiteLean.SegmentExtraction.Terminates U F),
      TurmiteLean.SegmentExtraction.matching U F hU = TurmiteLean.SegmentExtraction.matching T F hT
```

<a id="c1-c2"></a>

### C1/C2 — boxes and physical surgery foundation

C1 final boxes: T,F,h. C2 current bridge/surgery: h, AgreeOutside and cell membership; singleton termination is derived. Existing results are transferred, not reproved.

[TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/BoundingBoxReconstruction.lean:146), theorem.

```lean
TurmiteLean.BoundingBoxReconstruction.bounding_box_reconstruction : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (termination : TurmiteLean.SegmentExtraction.Terminates T F)
  (C : (TurmiteLean.GeometricSkeleton.graph T F termination).Component),
  TurmiteLean.BoundingBoxReconstruction.curveBox T F termination
      ((TurmiteLean.Reconstruction.reconstructionBijection T F termination).toFun C) =
    TurmiteLean.BoundingBoxReconstruction.skeletonBox T F termination C
```

[TurmiteLean.SequentialRepairing.intermediateBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/SequentialRepairing.lean:71), def.

```lean
TurmiteLean.SequentialRepairing.intermediateBijection : (T U : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.SequentialRepairing.AgreeOutside T U F →
        TurmiteLean.Bijection (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Component (F.AffectedComponents U)
```

[TurmiteLean.LocalSurgery.split_iff_entry_sides_connected](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/LocalSurgery.lean:157), theorem.

```lean
TurmiteLean.LocalSurgery.split_iff_entry_sides_connected : ∀ (U : TurmiteLean.Configuration) (x : TurmiteLean.Cell),
  TurmiteLean.SegmentExtraction.Terminates U (TurmiteLean.SequentialRepairing.singleton x) →
    (TurmiteLean.LocalSurgery.Split U x ↔
      U.CurveConnected { cell := x, side := (TurmiteLean.LocalSurgery.entrySides x).fst }
        { cell := x, side := (TurmiteLean.LocalSurgery.entrySides x).snd })
```

[TurmiteLean.AffectedPartition.local_surgery](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/AffectedPartition.lean:78), theorem.

```lean
TurmiteLean.AffectedPartition.local_surgery : ∀ (T U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    TurmiteLean.SequentialRepairing.AgreeOutside T U F →
      ∀ (x : TurmiteLean.Cell),
        F.Contains x →
          TurmiteLean.LocalSurgery.Split U x ∧
              TurmiteLean.ComponentCardinality.affectedCount (TurmiteLean.SequentialRepairing.toggle U x) F =
                TurmiteLean.ComponentCardinality.affectedCount U F + 1 ∨
            TurmiteLean.LocalSurgery.Join U x ∧
              TurmiteLean.ComponentCardinality.affectedCount (TurmiteLean.SequentialRepairing.toggle U x) F + 1 =
                TurmiteLean.ComponentCardinality.affectedCount U F
```

[TurmiteLean.JoinSplitIdentity.endpoint_identity_nat](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:93), theorem.

```lean
TurmiteLean.JoinSplitIdentity.endpoint_identity_nat : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (order : TurmiteLean.SequentialRepairing.Order F),
      TurmiteLean.JoinSplitIdentity.finalCount T F + TurmiteLean.JoinSplitIdentity.joinCount T order =
        TurmiteLean.JoinSplitIdentity.initialCount T F + TurmiteLean.JoinSplitIdentity.splitCount T order
```

[TurmiteLean.JoinSplitIdentity.individual_counts_order_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/JoinSplitIdentity.lean:122), theorem.

```lean
TurmiteLean.JoinSplitIdentity.individual_counts_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (a b : TurmiteLean.SequentialRepairing.Order F),
      TurmiteLean.JoinSplitIdentity.joinCount T a = TurmiteLean.JoinSplitIdentity.joinCount T b ∧
        TurmiteLean.JoinSplitIdentity.splitCount T a = TurmiteLean.JoinSplitIdentity.splitCount T b
```

<a id="d1-carrier"></a>

### D1 — canonical interval carrier

T,F,h. The carrier is the fixed S-edge quotient, canonically labelled by entries or exits; cardinality 2|F| without M>0.

[TurmiteLean.Phase2.intervalEntryBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:138), def.

```lean
TurmiteLean.Phase2.intervalEntryBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.EntryPort F)
```

[TurmiteLean.Phase2.intervalStartBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:152), def.

```lean
TurmiteLean.Phase2.intervalStartBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.ExitPort F)
```

[TurmiteLean.Phase2.interval_exactly_one_entry_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:192), theorem.

```lean
TurmiteLean.Phase2.interval_exactly_one_entry_exit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  (∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.EntryPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p) ∧
    ∃ p,
      (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧
        ∀ (q : TurmiteLean.Phase2.ExitPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p
```

[TurmiteLean.Phase2.entry_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:203), theorem.

```lean
TurmiteLean.Phase2.entry_port_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    TurmiteLean.HasCardinality (TurmiteLean.Phase2.EntryPort F) (2 * F.size)
```

<a id="d1-successor"></a>

### D1 — successor, direction and native relation

T,F,h; local routing additionally supplies two distinct same-cell entries and the actual old-arc pairing identities. No orbit/curve definition is used to construct the successor.

[TurmiteLean.Phase2.segmentPermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:57), def.

```lean
TurmiteLean.Phase2.segmentPermutation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

[TurmiteLean.Phase2.segment_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:84), theorem.

```lean
TurmiteLean.Phase2.segment_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.GeometricSkeleton.repairingMatching T F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

[TurmiteLean.Phase2.segment_successor_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:90), theorem.

```lean
TurmiteLean.Phase2.segment_successor_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.intervalEnd T F h I)
```

[TurmiteLean.Phase2.segment_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:107), theorem.

```lean
TurmiteLean.Phase2.segment_successor_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.exitProductInverse T F h (TurmiteLean.Phase2.intervalStart T F h I)
```

[TurmiteLean.Phase2.interval_power_add](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:126), theorem.

```lean
TurmiteLean.Phase2.interval_power_add : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (m n : Nat) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalPower T F h (m + n) I =
    TurmiteLean.Phase2.intervalPower T F h m (TurmiteLean.Phase2.intervalPower T F h n I)
```

[TurmiteLean.Phase2.IntervalOrbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:150), def.

```lean
TurmiteLean.Phase2.IntervalOrbit : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Phase2.Interval T F h → TurmiteLean.Phase2.Interval T F h → Prop
```

[TurmiteLean.Phase2.intervalOrbitSetoid](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:173), def.

```lean
TurmiteLean.Phase2.intervalOrbitSetoid : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) → Setoid (TurmiteLean.Phase2.Interval T F h)
```

[TurmiteLean.Phase2.physical_local_routing](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:185), theorem.

```lean
TurmiteLean.Phase2.physical_local_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a c : TurmiteLean.Phase2.EntryPort F) (b d : F.Port),
  a.val.cell = c.val.cell →
    a ≠ c →
      (TurmiteLean.SequentialRepairing.localMatching T F).mate a.val = b →
        (TurmiteLean.SequentialRepairing.localMatching T F).mate c.val = d →
          TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a) =
              (TurmiteLean.SegmentExtraction.matching T F h).edge d ∧
            (TurmiteLean.Phase2.intervalStart T F h
                    (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a))).val =
                d ∧
              TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c) =
                  (TurmiteLean.SegmentExtraction.matching T F h).edge b ∧
                (TurmiteLean.Phase2.intervalStart T F h
                      (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c))).val =
                  b
```

<a id="d2-orbits"></a>

### D2 — one native orbit per curve and the two-full-orbit fibre

T,F,h. One native class equals one S/R component and one final affected curve. Two distinct full-Q classes lie over it, including singleton parallel cases.

[TurmiteLean.Phase2.interval_orbit_iff_port_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:48), theorem.

```lean
TurmiteLean.Phase2.interval_orbit_iff_port_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.IntervalOrbit T F h I J ↔
    (TurmiteLean.GeometricSkeleton.graph T F h).Orbit (TurmiteLean.Phase2.intervalEnd T F h I).val
      (TurmiteLean.Phase2.intervalEnd T F h J).val
```

[TurmiteLean.Phase2.interval_orbit_iff_connected](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:69), theorem.

```lean
TurmiteLean.Phase2.interval_orbit_iff_connected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.IntervalOrbit T F h I J ↔
    (TurmiteLean.GeometricSkeleton.graph T F h).Connected (TurmiteLean.Phase2.intervalEnd T F h I).val
      (TurmiteLean.Phase2.intervalEnd T F h J).val
```

[TurmiteLean.Phase2.intervalOrbitComponentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:138), def.

```lean
TurmiteLean.Phase2.intervalOrbitComponentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.IntervalOrbitClass T F h)
        (TurmiteLean.GeometricSkeleton.graph T F h).Component
```

[TurmiteLean.Phase2.intervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:146), def.

```lean
TurmiteLean.Phase2.intervalOrbitReconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.IntervalOrbitClass T F h)
        (F.AffectedComponents (F.switchConfiguration T))
```

[TurmiteLean.Phase2.interval_reconstruction_class](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:150), theorem.

```lean
TurmiteLean.Phase2.interval_reconstruction_class : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun
      (TurmiteLean.Phase2.intervalOrbitClass T F h I) =
    TurmiteLean.Reconstruction.newComponent T F (TurmiteLean.Phase2.intervalEnd T F h I).val
```

[TurmiteLean.Phase2.interval_orbit_fiber_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/OrbitReconstruction.lean:211), theorem.

```lean
TurmiteLean.Phase2.interval_orbit_fiber_cardinality : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.HasCardinality
    { o //
      (TurmiteLean.GeometricSkeleton.graph T F h).orbitComponent o = TurmiteLean.Phase2.intervalOrbitComponent T F h O }
    2
```

<a id="d3-support"></a>

### D3 — raw interval support and final support reconstruction

T,F,h. Raw optional boxes are empty for empty segments. Exchanged cells are curve-specific; use R for a same-cell entry witness.

[TurmiteLean.Phase2.intervalGeometricSegmentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:10), def.

```lean
TurmiteLean.Phase2.intervalGeometricSegmentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.SegmentExtraction.GeometricSegment T F)
```

[TurmiteLean.Phase2.interval_box_exact](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:40), theorem.

```lean
TurmiteLean.Phase2.interval_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase2.IntervalSupport T F h I) (TurmiteLean.Phase2.intervalBox T F h I)
```

[TurmiteLean.Phase2.interval_empty_box](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalGeometry.lean:93), theorem.

```lean
TurmiteLean.Phase2.interval_empty_box : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {I : TurmiteLean.Phase2.Interval T F h} {p q : F.Port},
  TurmiteLean.SegmentExtraction.FirstReturn T F p q 0 →
    (TurmiteLean.SegmentExtraction.matching T F h).edge p = I →
      TurmiteLean.Phase2.intervalBox T F h I = TurmiteLean.BoundingBox.empty
```

[TurmiteLean.Phase2.orbit_support_reconstruction](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:113), theorem.

```lean
TurmiteLean.Phase2.orbit_support_reconstruction : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase2.OrbitSupport T F h O c ↔
    (F.switchConfiguration T).CurveSupport ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O).val
      c
```

[TurmiteLean.Phase2.component_entry_at_same_cell](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:78), theorem.

```lean
TurmiteLean.Phase2.component_entry_at_same_cell : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),
  ∃ q,
    (TurmiteLean.GeometricSkeleton.graph T F h).component q.val =
        (TurmiteLean.GeometricSkeleton.graph T F h).component p ∧
      q.val.cell.val = p.cell.val
```

[TurmiteLean.Phase2.orbit_exchanged_support_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalSupportReconstruction.lean:92), theorem.

```lean
TurmiteLean.Phase2.orbit_exchanged_support_entry : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase2.OrbitExchangedSupport T F h O c ↔
    ∃ I, TurmiteLean.Phase2.InOrbit T F h O I ∧ (TurmiteLean.Phase2.intervalEnd T F h I).val.cell.val = c
```

<a id="d3-box"></a>

### D3 — exact physical/skeleton boxes

T,F,h; enumerate all interval labels for alternate hull representations. Exact integer cell extrema are inherited from C1; no diameter/bin or current-U box theorem.

[TurmiteLean.Phase2.orbit_box_exact](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:70), theorem.

```lean
TurmiteLean.Phase2.orbit_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase2.OrbitSupport T F h O) (TurmiteLean.Phase2.orbitBox T F h O)
```

[TurmiteLean.Phase2.orbit_box_curveBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:79), theorem.

```lean
TurmiteLean.Phase2.orbit_box_curveBox : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase2.orbitBox T F h O =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      ((TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun O)
```

[TurmiteLean.Phase2.orbit_box_skeletonBox](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:89), theorem.

```lean
TurmiteLean.Phase2.orbit_box_skeletonBox : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h),
  TurmiteLean.Phase2.orbitBox T F h O =
    TurmiteLean.BoundingBoxReconstruction.skeletonBox T F h (TurmiteLean.Phase2.intervalOrbitComponent T F h O)
```

[TurmiteLean.Phase2.orbit_box_on_enumeration](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:100), theorem.

```lean
TurmiteLean.Phase2.orbit_box_on_enumeration : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (O : TurmiteLean.Phase2.IntervalOrbitClass T F h)
  (as bs : List (TurmiteLean.Phase2.Interval T F h)),
  (∀ (I : TurmiteLean.Phase2.Interval T F h), I ∈ as) →
    (∀ (I : TurmiteLean.Phase2.Interval T F h), I ∈ bs) →
      TurmiteLean.Phase2.orbitBoxOn T F h O as = TurmiteLean.Phase2.orbitBoxOn T F h O bs
```

[TurmiteLean.Phase2.orbit_box_orientation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/IntervalBoundingBox.lean:141), theorem.

```lean
TurmiteLean.Phase2.orbit_box_orientation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),
  TurmiteLean.Phase2.orbitBox T F h
      (TurmiteLean.Phase2.intervalOrbitClass T F h
        ((TurmiteLean.SegmentExtraction.matching T F h).edge ((TurmiteLean.SegmentExtraction.matching T F h).mate p))) =
    TurmiteLean.Phase2.orbitBox T F h
      (TurmiteLean.Phase2.intervalOrbitClass T F h ((TurmiteLean.SegmentExtraction.matching T F h).edge p))
```

<a id="d4-local"></a>

### D4b — actual physical toggle

U,F,x:F.CellIn; no outside agreement for algebra. Independently defined physical side switch, not a global perfect matching.

[TurmiteLean.Phase2.physical_pairing_table](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:27), theorem.

```lean
TurmiteLean.Phase2.physical_pairing_table : ∀ (c : TurmiteLean.Cell) (t : TurmiteLean.Tile),
  have a := if TurmiteLean.oddColour c = true then TurmiteLean.Side.east else TurmiteLean.Side.north;
  have z := a.opposite;
  TurmiteLean.TruchetOrientation.isEntry { cell := c, side := a } = true ∧
    TurmiteLean.TruchetOrientation.isEntry { cell := c, side := z } = true ∧
      TurmiteLean.TruchetOrientation.isEntry { cell := c, side := t.mate a } = false ∧
        TurmiteLean.TruchetOrientation.isEntry { cell := c, side := t.mate z } = false ∧
          t.switch.mate a = t.mate z ∧ t.switch.mate z = t.mate a
```

[TurmiteLean.Phase2.cellOppositePermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:71), def.

```lean
TurmiteLean.Phase2.cellOppositePermutation : (F : TurmiteLean.ExchangedCells) →
  F.CellIn → TurmiteLean.Bijection F.Port F.Port
```

[TurmiteLean.Phase2.current_pairing_toggle_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:179), theorem.

```lean
TurmiteLean.Phase2.current_pairing_toggle_right : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn) (p : F.Port),
  (TurmiteLean.SequentialRepairing.localMatching (TurmiteLean.SequentialRepairing.toggle U x.val) F).mate p =
    (TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.cellOpposite F x p)
```

[TurmiteLean.Phase2.current_pairing_toggle_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitch.lean:196), theorem.

```lean
TurmiteLean.Phase2.current_pairing_toggle_left : ∀ (U : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (x : F.CellIn) (p : F.Port),
  (TurmiteLean.SequentialRepairing.localMatching (TurmiteLean.SequentialRepairing.toggle U x.val) F).mate p =
    TurmiteLean.Phase2.cellOpposite F x ((TurmiteLean.SequentialRepairing.localMatching U F).mate p)
```

<a id="d4-factors"></a>

### D4b — current successor and independent factors

T,F,h,U,x:F.CellIn. End/right and start/left factors are separately defined and have exact two-label supports. Factor conjugacy is not successor conjugacy.

[TurmiteLean.Phase2.currentSegmentPermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:63), def.

```lean
TurmiteLean.Phase2.currentSegmentPermutation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration →
        TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)
```

[TurmiteLean.Phase2.current_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:85), theorem.

```lean
TurmiteLean.Phase2.current_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h U I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.SequentialRepairing.localMatching U F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

[TurmiteLean.Phase2.current_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:109), theorem.

```lean
TurmiteLean.Phase2.current_successor_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.currentSuccessor T F h U I) =
    TurmiteLean.Phase2.currentExitForward T F h U (TurmiteLean.Phase2.intervalStart T F h I)
```

[TurmiteLean.Phase2.current_permutation_final](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:132), theorem.

```lean
TurmiteLean.Phase2.current_permutation_final : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F),
  TurmiteLean.Phase2.currentSegmentPermutation T F h (F.switchConfiguration T) =
    TurmiteLean.Phase2.segmentPermutation T F h
```

[TurmiteLean.Phase2.interval_end_switch_two_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:193), theorem.

```lean
TurmiteLean.Phase2.interval_end_switch_two_labels : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  ∃ A B,
    A ≠ B ∧
      TurmiteLean.Phase2.intervalEndSwitch T F h x A = B ∧
        TurmiteLean.Phase2.intervalEndSwitch T F h x B = A ∧
          ∀ (I : TurmiteLean.Phase2.Interval T F h), TurmiteLean.Phase2.intervalEndSwitch T F h x I ≠ I ↔ I = A ∨ I = B
```

[TurmiteLean.Phase2.interval_start_switch_two_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:217), theorem.

```lean
TurmiteLean.Phase2.interval_start_switch_two_labels : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x : F.CellIn),
  ∃ A B,
    A ≠ B ∧
      TurmiteLean.Phase2.intervalStartSwitch T F h x A = B ∧
        TurmiteLean.Phase2.intervalStartSwitch T F h x B = A ∧
          ∀ (I : TurmiteLean.Phase2.Interval T F h),
            TurmiteLean.Phase2.intervalStartSwitch T F h x I ≠ I ↔ I = A ∨ I = B
```

[TurmiteLean.Phase2.current_switch_right](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:242), theorem.

```lean
TurmiteLean.Phase2.current_switch_right : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.currentSuccessor T F h U (TurmiteLean.Phase2.intervalEndSwitch T F h x I)
```

[TurmiteLean.Phase2.current_switch_left](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:251), theorem.

```lean
TurmiteLean.Phase2.current_switch_left : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I =
    TurmiteLean.Phase2.intervalStartSwitch T F h x (TurmiteLean.Phase2.currentSuccessor T F h U I)
```

[TurmiteLean.Phase2.current_switch_right_relative](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:263), theorem.

```lean
TurmiteLean.Phase2.current_switch_right_relative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentPredecessor T F h U
      (TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val) I) =
    TurmiteLean.Phase2.intervalEndSwitch T F h x I
```

[TurmiteLean.Phase2.current_switch_left_relative](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:268), theorem.

```lean
TurmiteLean.Phase2.current_switch_left_relative : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration) (x : F.CellIn)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.toggle U x.val)
      (TurmiteLean.Phase2.currentPredecessor T F h U I) =
    TurmiteLean.Phase2.intervalStartSwitch T F h x I
```

[TurmiteLean.Phase2.current_switch_left_factor_static](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/CurrentPermutation.lean:288), theorem.

```lean
TurmiteLean.Phase2.current_switch_left_factor_static : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (x : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h U
      (TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase2.currentPredecessor T F h U I)) =
    TurmiteLean.Phase2.intervalStartSwitch T F h x I
```

<a id="d4-products"></a>

### D4b — ordered products

Fixed T,F,h; current-U prefixes are algebraic and need no AgreeOutside. Orders are duplicate-free and cover F. Commutation stays within one endpoint family.

[TurmiteLean.Phase2.interval_end_switch_commute](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:25), theorem.

```lean
TurmiteLean.Phase2.interval_end_switch_commute : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x y : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEndSwitch T F h x (TurmiteLean.Phase2.intervalEndSwitch T F h y I) =
    TurmiteLean.Phase2.intervalEndSwitch T F h y (TurmiteLean.Phase2.intervalEndSwitch T F h x I)
```

[TurmiteLean.Phase2.interval_start_switch_commute](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:35), theorem.

```lean
TurmiteLean.Phase2.interval_start_switch_commute : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (x y : F.CellIn) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStartSwitch T F h x (TurmiteLean.Phase2.intervalStartSwitch T F h y I) =
    TurmiteLean.Phase2.intervalStartSwitch T F h y (TurmiteLean.Phase2.intervalStartSwitch T F h x I)
```

[TurmiteLean.Phase2.end_product_perm](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:112), theorem.

```lean
TurmiteLean.Phase2.end_product_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {xs ys : List TurmiteLean.Cell},
  xs.Perm ys →
    ∀ (I : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.endSwitchProduct T F h xs I = TurmiteLean.Phase2.endSwitchProduct T F h ys I
```

[TurmiteLean.Phase2.start_product_perm](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:121), theorem.

```lean
TurmiteLean.Phase2.start_product_perm : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) {xs ys : List TurmiteLean.Cell},
  xs.Perm ys →
    ∀ (I : TurmiteLean.Phase2.Interval T F h),
      TurmiteLean.Phase2.startSwitchProduct T F h xs I = TurmiteLean.Phase2.startSwitchProduct T F h ys I
```

[TurmiteLean.Phase2.order_products_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:133), theorem.

```lean
TurmiteLean.Phase2.order_products_independent : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a b : TurmiteLean.SequentialRepairing.Order F)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.endSwitchProduct T F h a.cells I = TurmiteLean.Phase2.endSwitchProduct T F h b.cells I ∧
    TurmiteLean.Phase2.startSwitchProduct T F h a.cells I = TurmiteLean.Phase2.startSwitchProduct T F h b.cells I
```

[TurmiteLean.Phase2.current_permutation_prefix_factorisation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:141), theorem.

```lean
TurmiteLean.Phase2.current_permutation_prefix_factorisation : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (order : TurmiteLean.SequentialRepairing.Order F) (k : Nat) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.stage U order k) I =
      TurmiteLean.Phase2.currentSuccessor T F h U
        (TurmiteLean.Phase2.endSwitchProduct T F h (List.take k order.cells) I) ∧
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.SequentialRepairing.stage U order k) I =
      TurmiteLean.Phase2.startSwitchProduct T F h (List.take k order.cells)
        (TurmiteLean.Phase2.currentSuccessor T F h U I)
```

[TurmiteLean.Phase2.final_permutation_factorisation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchFactorisation.lean:189), theorem.

```lean
TurmiteLean.Phase2.final_permutation_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F)
  (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h I =
      TurmiteLean.Phase2.currentSuccessor T F h T (TurmiteLean.Phase2.endSwitchProduct T F h order.cells I) ∧
    TurmiteLean.Phase2.intervalSuccessor T F h I =
      TurmiteLean.Phase2.startSwitchProduct T F h order.cells (TurmiteLean.Phase2.currentSuccessor T F h T I)
```

<a id="d4-current-orbits"></a>

### D4b — independent current quotient and actual intermediate curves

Fixed interval carrier, varying U quotient. Component bridge needs no agreement; actual U-curve bridge additionally requires AgreeOutside T U F and composes with C2.

[TurmiteLean.Phase2.CurrentIntervalOrbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:43), def.

```lean
TurmiteLean.Phase2.CurrentIntervalOrbit : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration → TurmiteLean.Phase2.Interval T F h → TurmiteLean.Phase2.Interval T F h → Prop
```

[TurmiteLean.Phase2.currentIntervalOrbitSetoid](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:66), def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitSetoid : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Configuration → Setoid (TurmiteLean.Phase2.Interval T F h)
```

[TurmiteLean.Phase2.current_interval_orbit_iff_connected](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:138), theorem.

```lean
TurmiteLean.Phase2.current_interval_orbit_iff_connected : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (I J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.CurrentIntervalOrbit T F h U I J ↔
    (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Connected (TurmiteLean.Phase2.intervalEnd T F h I).val
      (TurmiteLean.Phase2.intervalEnd T F h J).val
```

[TurmiteLean.Phase2.currentIntervalOrbitComponentBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:207), def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitComponentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U)
          (TurmiteLean.SequentialRepairing.fixedSkeleton T F h U).Component
```

[TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:216), def.

```lean
TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.SequentialRepairing.AgreeOutside T U F →
          TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U) (F.AffectedComponents U)
```

[TurmiteLean.Phase2.current_reconstruction_at](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:244), theorem.

```lean
TurmiteLean.Phase2.current_reconstruction_at : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (agree : TurmiteLean.SequentialRepairing.AgreeOutside T U F) (I : TurmiteLean.Phase2.Interval T F h),
  (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h U agree).toFun
      (TurmiteLean.Phase2.currentIntervalOrbitClass T F h U I) =
    ⟨U.curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h I).val), ⋯⟩
```

<a id="d4-surgery"></a>

### D4b — split/join criterion and native ledger

Native count is independently defined by its finite quotient. Physical interpretation requires h and agreement; Order-stage agreement and singleton termination are derived.

[TurmiteLean.Phase2.current_split_iff_interval_orbit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:255), theorem.

```lean
TurmiteLean.Phase2.current_split_iff_interval_orbit : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.LocalSurgery.Split U x.val ↔
        TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
          (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x))
```

[TurmiteLean.Phase2.current_switch_cycle_count](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:308), theorem.

```lean
TurmiteLean.Phase2.current_switch_cycle_count : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    ∀ (x : F.CellIn),
      TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
            (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ∧
          TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) =
            TurmiteLean.Phase2.currentNativeOrbitCount T F h U + 1 ∨
        ¬TurmiteLean.Phase2.CurrentIntervalOrbit T F h U
              (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellFirstEntry F x))
              (TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.cellSecondEntry F x)) ∧
          TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.toggle U x.val) + 1 =
            TurmiteLean.Phase2.currentNativeOrbitCount T F h U
```

[TurmiteLean.Phase2.currentNativeOrbitCount](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:284), def.

```lean
TurmiteLean.Phase2.currentNativeOrbitCount : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) → TurmiteLean.SegmentExtraction.Terminates T F → TurmiteLean.Configuration → Nat
```

[TurmiteLean.Phase2.current_native_count_eq_affected](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:296), theorem.

```lean
TurmiteLean.Phase2.current_native_count_eq_affected : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration),
  TurmiteLean.SequentialRepairing.AgreeOutside T U F →
    TurmiteLean.Phase2.currentNativeOrbitCount T F h U = TurmiteLean.ComponentCardinality.affectedCount U F
```

[TurmiteLean.Phase2.current_stage_cycle_ledger](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:339), theorem.

```lean
TurmiteLean.Phase2.current_stage_cycle_ledger : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F) (k : Nat),
  k ≤ order.cells.length →
    TurmiteLean.Phase2.currentNativeOrbitCount T F h (TurmiteLean.SequentialRepairing.stage T order k) +
        TurmiteLean.JoinSplitIdentity.joinCountAt T order k =
      TurmiteLean.Phase2.currentNativeOrbitCount T F h T + TurmiteLean.JoinSplitIdentity.splitCountAt T order k
```

[TurmiteLean.Phase2.current_endpoint_cycle_ledger](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:346), theorem.

```lean
TurmiteLean.Phase2.current_endpoint_cycle_ledger : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (order : TurmiteLean.SequentialRepairing.Order F),
  TurmiteLean.Phase2.currentNativeOrbitCount T F h (F.switchConfiguration T) +
      TurmiteLean.JoinSplitIdentity.joinCount T order =
    TurmiteLean.Phase2.currentNativeOrbitCount T F h T + TurmiteLean.JoinSplitIdentity.splitCount T order
```

[TurmiteLean.Phase2.current_event_total](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:361), theorem.

```lean
TurmiteLean.Phase2.current_event_total : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (order : TurmiteLean.SequentialRepairing.Order F),
  TurmiteLean.JoinSplitIdentity.joinCount T order + TurmiteLean.JoinSplitIdentity.splitCount T order = F.size
```

[TurmiteLean.Phase2.current_event_counts_order_independent](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SwitchCompatibility.lean:366), theorem.

```lean
TurmiteLean.Phase2.current_event_counts_order_independent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells),
  TurmiteLean.SegmentExtraction.Terminates T F →
    ∀ (a b : TurmiteLean.SequentialRepairing.Order F),
      TurmiteLean.JoinSplitIdentity.joinCount T a = TurmiteLean.JoinSplitIdentity.joinCount T b ∧
        TurmiteLean.JoinSplitIdentity.splitCount T a = TurmiteLean.JoinSplitIdentity.splitCount T b
```

<a id="counterexamples"></a>

### Verified negative identities

Actual adjacent blank geometry and extracted S; no abstract matching substituted. The generic abstract neutral-switch counterexample remains an A–C2 result, separately scoped.

[TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:151), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_relative_products_differ : (fun I =>
    TurmiteLean.Phase2.currentPredecessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
          TurmiteLean.Phase2.SwitchExamples.adjX.val)
        I)) ≠
  fun I =>
  TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val)
    (TurmiteLean.Phase2.currentPredecessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank I)
```

[TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:388), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_wrong_left_update : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  fun I =>
  TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjX
    (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank I)
```

[TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:397), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_update_not_end_conjugation : TurmiteLean.Phase2.currentSuccessor
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  fun I =>
  TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjX
    (TurmiteLean.Phase2.currentSuccessor TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.GeometricExamples.blank
      (TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
        TurmiteLean.Phase2.SwitchExamples.adjX I))
```

[TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:173), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_mixed_noncommutation : (fun I =>
    TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.Phase2.SwitchExamples.adjX
      (TurmiteLean.Phase2.intervalStartSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        ⋯ TurmiteLean.Phase2.SwitchExamples.adjY I)) ≠
  fun I =>
  TurmiteLean.Phase2.intervalStartSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    TurmiteLean.Phase2.SwitchExamples.adjY
    (TurmiteLean.Phase2.intervalEndSwitch TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
      TurmiteLean.Phase2.SwitchExamples.adjX I)
```

[TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:239), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_exit_directions_differ : TurmiteLean.Phase2.currentExitForward
    TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val) ≠
  TurmiteLean.Phase2.currentExitReverse TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯
    (TurmiteLean.SequentialRepairing.toggle TurmiteLean.GeometricExamples.blank
      TurmiteLean.Phase2.SwitchExamples.adjX.val)
```

[TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/LocalSwitchExamples.lean:249), theorem.

```lean
TurmiteLean.Phase2.SwitchExamples.adjacent_naive_descent_failure : (TurmiteLean.SegmentExtraction.matching
          TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯).edge
      (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val =
    (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.ReconstructionExamples.computedEndpoint TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val) ∧
  (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.Phase2.cellOpposite TurmiteLean.GeometricExamples.adjacent TurmiteLean.Phase2.SwitchExamples.adjX
        (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val) ≠
    (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
          ⋯).edge
      (TurmiteLean.Phase2.cellOpposite TurmiteLean.GeometricExamples.adjacent TurmiteLean.Phase2.SwitchExamples.adjX
        (TurmiteLean.ReconstructionExamples.computedEndpoint TurmiteLean.GeometricExamples.adjacent
          (TurmiteLean.Phase2.SwitchExamples.adjEntry 0).val))
```

## Edge cases and unformalised boundary

Empty F has no interval/native class and zero events; no origin label is inserted. Zero-length intervals keep distinct physical ports and empty raw support, with relevant exchanged cells included in the orbit hull. Parallel S/R edges give one fixed native interval and two singleton full-Q orbits. Adjacent/disconnected exchange sets keep all 2M labels. Sharing a cell does not identify arcs or intervals. Current quotient counts change at joins/splits even though endpoint label carriers do not.

The final box theorem is for integer arc-supporting cell coordinates and the final interval quotient. Endpoint-bundled beta-hat notation, a dedicated full-Q per-orbit decoration presentation, generic transposition cycle-cut/parity/half-sum packages and current-U box APIs are not separately named formal results. Γ/companion visits, hypergraph locality, whole-companion retention, flanking/bin thresholds, Lost/Born/origin, planar chord claims and LLRR scaling/dynamical closure remain unformalised. Exact reconciliation classifications are in [the correspondence](phase2_closure_manuscript_correspondence.md) and [issues](phase2_closure_reconciliation_issues.md).

## Verification provenance

Accepted historical audits report A–C2: 738 named signatures / 1,552 records; D3: 238 Phase II names / 1,830 combined records; D4b completion: 466 Phase II names, 341 theorems / 2,114 combined records. D4b adds 228 named declarations, 168 theorems and 284 records. They are preserved as exact inventories, not rewritten.

The closure audit newly compiles the full aggregate and every mathematical module, extracts exact named/generated types, audits transitive project dependencies, checks the 18 accepted physical-example groups and compares all old entries individually and all 517 pre-existing file hashes. Historical wrapper writers are not run in the live tree. The relocated, cache-free, no-Git test and actual command outcomes are recorded in the [closure report](phase2_initial_closure_report.md), [preparation report](phase2_archive_preparation_report.md) and new closure evidence. These reruns use the same Lean kernel/toolchain, not an independent proof implementation or cross-platform compiler validation.
