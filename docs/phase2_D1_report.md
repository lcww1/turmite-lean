# Phase II D1 — Canonical interval-permutation construction

2026-10-12. **D1 completed and kernel verified. D2–D5 have not begun.** All claims marked verified below have accepted Lean proofs or proof-bearing bijection fields. The native interval orbits are defined, but no interval-orbit/curve reconstruction correspondence is claimed.

## Result and mathematical scope

For an arbitrary configuration T, a duplicate-free finite exchanged-cell set F, and `h : SegmentExtraction.Terminates T F`, the new `segmentPermutation T F h` is a bijection on the existing surviving S-edges. Its explicit successor is

$$\boxed{\widehat Q(I)=\operatorname{edge}_S(R(\operatorname{end}(I)))}.$$

The unique entry endpoint provides a canonical orientation. No segment or component representative is chosen. The construction is independent of orbit representatives, segment lengths, boxes, Γ/companion labels and LLRR dynamics. It uses the existing extracted S and the actual physical new repairing matching R.

No stronger hypothesis was introduced. In particular there is no M>0, universal curve finiteness, finite rotor support, planar/Jordan or dynamics premise. The physical local-routing theorem additionally takes the labels of the two old arcs in one cell, as specified below; these are local input identities rather than assumptions of the general permutation theorem.

## Delivered modules and carriers

- [EntryPorts.lean](../TurmiteLean/Phase2/EntryPorts.lean): flags, subtype maps, canonical normalization, unique endpoints, bijections and cardinalities.
- [SegmentPermutation.lean](../TurmiteLean/Phase2/SegmentPermutation.lean): product restrictions, interval permutation, both directions, inverse laws, iterates, native orbits, physical routing and geometric examples.
- [All.lean](../TurmiteLean/Phase2/All.lean): separate aggregate import, including the archived root. The archived `TurmiteLean.lean` remains unchanged.

All new declarations use `TurmiteLean.Phase2` or its `Examples` namespace. The exact definitions are:

```lean
def entryFlag (F : ExchangedCells) (p : F.Port) : Bool :=
  TruchetOrientation.isEntry (F.global p)
def IsEntry (F : ExchangedCells) (p : F.Port) : Prop := entryFlag F p = true
def IsExit (F : ExchangedCells) (p : F.Port) : Prop := entryFlag F p = false
abbrev EntryPort (F : ExchangedCells) := {p : F.Port // IsEntry F p}
abbrev ExitPort (F : ExchangedCells) := {p : F.Port // IsExit F p}
abbrev Interval (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :=
  (matching T F h).Edge
```

The flag is exactly the archived checkerboard convention: north/south entries on even cells and east/west entries on odd cells. `entry_or_exit` proves exhaustive classification. S exchanges the subtypes through `segmentEntryExitBijection`; R does so through `repairingEntryExitBijection`. Both maps apply the same respective involution in their two directions, with inverse identities proved by subtype extensionality.

The flip laws reuse `TruchetOrientation.segment_entry`, `internal_entry` and `GeometricSkeleton.repairing_is_new_arc`; `empty_cross_flip` reuses `cross_entry`. The old internal matching also has a proved flip wrapper. None of these properties is a new supplied geometric assumption.

## Canonical S-edge/entry-end bijection

`normalize T F h p` is p when its flag is true, and S(p) otherwise. [normalize_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:94) proves its entry flag, and [normalize_segment](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:98) proves `n(S(p))=n(p)`. `intervalEntry` is the quotient lift of this invariant normalization.

Its inverse `intervalOfEntry` takes an entry port to its S-edge. [intervalEntry_of_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:121) proves `e(j(p))=p`; [intervalOfEntry_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:130) proves `j(e(I))=I`. [intervalEntryBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:138) packages both.

`intervalEnd I` stores e(I) as an entry subtype, and `intervalStart I` stores S(e(I)) as an exit subtype. Their underlying ports are accessed through `.val`. Both lie on I, they are distinct, and `interval_exactly_one_entry_exit` proves existence and uniqueness of one endpoint in each subtype. It is written using an existential plus its explicit uniqueness condition, requiring no extra library notation.

[entry_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:203) and [exit_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:208) prove `HasCardinality (EntryPort F) (2*F.size)` and its exit counterpart by transporting the archived S-edge cardinality through the new bijections. They include F empty.

## Restricted product and precise permutation definition

`entryProduct` applies R from entries to exits and then S from exits to entries. Its inverse applies S and then R. `entry_product_val` and `entry_inverse_val` identify their underlying maps with the archived G.Q and G.Qinv. The inverse laws and subtype preservation therefore come from the geometric flip laws and matching involutions, not an assumption that Q preserves entries.

The actual definition is:

```lean
noncomputable def segmentPermutation : Bijection (Interval T F h) (Interval T F h) :=
  (intervalEntryBijection T F h).trans
    ((entryProductBijection T F h).trans (intervalEntryBijection T F h).symm)
```

With the declared parameters T,F,h this is exactly `j ∘ Q_E ∘ e`. `intervalSuccessor` is its `toFun`; `intervalPredecessor` is its `invFun`, definitionally `j ∘ Qinv_E ∘ e`. Both inverse identities are verified.

The principal accepted signature is:

```lean
TurmiteLean.Phase2.segment_successor_formula : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalSuccessor T F h I =
    (TurmiteLean.SegmentExtraction.matching T F h).edge
      ((TurmiteLean.GeometricSkeleton.repairingMatching T F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)
```

Both forward-direction comparisons are explicit:

```lean
TurmiteLean.Phase2.segment_successor_end : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.intervalEnd T F h I)

TurmiteLean.Phase2.segment_successor_start : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =
    TurmiteLean.Phase2.exitProductInverse T F h (TurmiteLean.Phase2.intervalStart T F h I)
```

`exitProductInverse` has underlying port function `G.Qinv=R∘S`, certified by `exit_inverse_val`. Thus the second theorem uses Qinv on exit starts. Q on exits would describe the reverse traversal. `segment_successor_start_port` also states directly that the next start is the new physical arc's exit R(end I).

The quotient is taken only after the invariant entry normalization. No full-Q map `[p]_S ↦ [Q(p)]_S` is asserted or used.

## Iterates and independent native interval orbits

`intervalPower` is recursively defined from `intervalSuccessor`, with zero, successor and addition identities proved. `interval_power_end` proves that its endpoint is the corresponding archived port Q-iterate.

The native relation is defined exactly as:

```lean
def IntervalOrbit (I J : Interval T F h) : Prop :=
  ∃ m n, intervalPower T F h m I = intervalPower T F h n J
```

Reflexivity, symmetry and transitivity are proved, producing `intervalOrbitSetoid` and `IntervalOrbitClass`. Fixed points are included. This definition contains no graph connectivity or reconstructed-curve predicate. D1 does not define its quotient by a component relation and does not prove an orbit/component bijection.

## Physical routing and geometric edge cases

[physical_local_routing](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:185) takes entries a,c of the same cell, a≠c, and actual old-matching identities `R_old(a)=b`, `R_old(c)=d`. `entry_other_opposite` derives that c is the other entry; `repairing_other_old_exit` computes the complementary physical tiles. The conclusion proves both successor-edge identities and both literal next-start identities: the interval ending at a goes to the interval starting at d, and the interval ending at c goes to the interval starting at b. No Γ, companion or visit labels are introduced.

| Requested case | Accepted coverage | Meaning / precise boundary |
|---|---|---|
| Empty F | [Examples.empty_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:245); [Examples.empty_native_orbits](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:249); general `no_interval_of_empty` / `no_interval_orbit_of_empty` | Both carrier and native orbit quotient are empty, for arbitrary T. No origin subtraction. |
| Single exchanged cell | [Examples.single_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:253) | Exactly two S-edge interval labels in the archived blank singleton configuration. |
| Adjacent exchanged cells | [Examples.adjacent_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:256); [Examples.adjacent_empty_entry_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:259); [Examples.adjacent_empty_exit_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:267); [Examples.adjacent_empty_retained](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:277) | Four labels; the zero-length segment from `adjacentEast` to `adjacentWest` remains represented, with west the entry end and east the exit start, and distinct endpoints. |
| Parallel S/R edges | [parallel_interval_fixed](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:209); [Examples.shared_parallel_fixed](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:285) | The interval at a shared S/R edge is a fixed point. The archived `sharedOld` singleton supplies actual geometric witnesses for every port; edge tags remain distinct as already proved in A/B1. |
| Disconnected exchanged sets | [Examples.separated_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:290); [Examples.cluster_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:293); [Examples.separated_every_label](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:296) | Four labels for the two separated cells and eight for the archived cluster example; every interval is recovered from either directed endpoint. This is interval representation, not a claim about new orbit/component correspondence. |
| Distinct identities in one physical cell | [Examples.same_cell_distinct_intervals](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:311); [Examples.same_cell_distinct_new_arcs](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:322) | Distinct north/south entry intervals and distinct actual new arcs retain their identities despite equal cell coordinates. |

All examples reuse archived configurations, termination witnesses and geometric facts. No new nontrivial geometric realisation was required. Raw empty-segment boxes, reconstructed orbit boxes and bin promotion are outside D1.

## Exact theorem and bijection interfaces

The following tables are generated from the accepted `#check @...` inventory. Every implicit parameter and mathematical hypothesis is included in the full kernel-printed type; line breaks are joined only for table display. The byte-exact statements are in [phase2_theorem_statements.txt](phase2_D1_evidence/phase2_theorem_statements.txt), with source names/kinds/lines in [phase2_declarations.json](phase2_D1_evidence/phase2_declarations.json).

Proof-bearing bijection definitions:

| Declaration | Full kernel-printed type |
|---|---|
| [segmentEntryExitBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:63) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     TurmiteLean.SegmentExtraction.Terminates T F →       TurmiteLean.Bijection (TurmiteLean.Phase2.EntryPort F) (TurmiteLean.Phase2.ExitPort F)</code> |
| [repairingEntryExitBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:82) | <code>TurmiteLean.Configuration →   (F : TurmiteLean.ExchangedCells) →     TurmiteLean.Bijection (TurmiteLean.Phase2.EntryPort F) (TurmiteLean.Phase2.ExitPort F)</code> |
| [intervalEntryBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:138) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     (h : TurmiteLean.SegmentExtraction.Terminates T F) →       TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.EntryPort F)</code> |
| [intervalStartBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:152) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     (h : TurmiteLean.SegmentExtraction.Terminates T F) →       TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.ExitPort F)</code> |
| [entryProductBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:31) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     TurmiteLean.SegmentExtraction.Terminates T F →       TurmiteLean.Bijection (TurmiteLean.Phase2.EntryPort F) (TurmiteLean.Phase2.EntryPort F)</code> |
| [exitProductBijection](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:50) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     TurmiteLean.SegmentExtraction.Terminates T F →       TurmiteLean.Bijection (TurmiteLean.Phase2.ExitPort F) (TurmiteLean.Phase2.ExitPort F)</code> |
| [segmentPermutation](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:57) | <code>(T : TurmiteLean.Configuration) →   (F : TurmiteLean.ExchangedCells) →     (h : TurmiteLean.SegmentExtraction.Terminates T F) →       TurmiteLean.Bijection (TurmiteLean.Phase2.Interval T F h) (TurmiteLean.Phase2.Interval T F h)</code> |

All 67 named theorem declarations:

| Theorem | Full kernel-printed type, including exact hypotheses |
|---|---|
| [entry_or_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:17) | <code>∀ (F : TurmiteLean.ExchangedCells) (p : F.Port),   TurmiteLean.Phase2.IsEntry F p ∨ TurmiteLean.Phase2.IsExit F p</code> |
| [entry_not_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:20) | <code>∀ (F : TurmiteLean.ExchangedCells) (p : TurmiteLean.Phase2.EntryPort F),   ¬TurmiteLean.Phase2.IsExit F p.val</code> |
| [exit_not_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:25) | <code>∀ (F : TurmiteLean.ExchangedCells) (p : TurmiteLean.Phase2.ExitPort F),   ¬TurmiteLean.Phase2.IsEntry F p.val</code> |
| [segment_flip](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:30) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),   TurmiteLean.Phase2.entryFlag F ((TurmiteLean.SegmentExtraction.matching T F h).mate p) =     !TurmiteLean.Phase2.entryFlag F p</code> |
| [repairing_flip](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:34) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells) (p : F.Port),   TurmiteLean.Phase2.entryFlag F ((TurmiteLean.GeometricSkeleton.repairingMatching T F).mate p) =     !TurmiteLean.Phase2.entryFlag F p</code> |
| [old_pairing_flip](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:40) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells) (p : F.Port),   TurmiteLean.Phase2.entryFlag F ((TurmiteLean.SequentialRepairing.localMatching T F).mate p) =     !TurmiteLean.Phase2.entryFlag F p</code> |
| [empty_cross_flip](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:45) | <code>∀ (F : TurmiteLean.ExchangedCells) (p q : F.Port),   TurmiteLean.cross (F.global p) = F.global q → TurmiteLean.Phase2.entryFlag F q = !TurmiteLean.Phase2.entryFlag F p</code> |
| [normalize_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:94) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),   TurmiteLean.Phase2.IsEntry F (TurmiteLean.Phase2.normalize T F h p)</code> |
| [normalize_segment](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:98) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),   TurmiteLean.Phase2.normalize T F h ((TurmiteLean.SegmentExtraction.matching T F h).mate p) =     TurmiteLean.Phase2.normalize T F h p</code> |
| [intervalEntry_of_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:121) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.EntryPort F),   TurmiteLean.Phase2.intervalEntry T F h (TurmiteLean.Phase2.intervalOfEntry T F h p) = p</code> |
| [intervalOfEntry_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:130) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalOfEntry T F h (TurmiteLean.Phase2.intervalEntry T F h I) = I</code> |
| [interval_end_entry](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:156) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.IsEntry F (TurmiteLean.Phase2.intervalEnd T F h I).val</code> |
| [interval_start_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:160) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.IsExit F (TurmiteLean.Phase2.intervalStart T F h I).val</code> |
| [interval_end_edge](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:164) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   (TurmiteLean.SegmentExtraction.matching T F h).edge (TurmiteLean.Phase2.intervalEnd T F h I).val = I</code> |
| [interval_start_edge](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:168) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   (TurmiteLean.SegmentExtraction.matching T F h).edge (TurmiteLean.Phase2.intervalStart T F h I).val = I</code> |
| [interval_endpoints_distinct](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:173) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   (TurmiteLean.Phase2.intervalStart T F h I).val ≠ (TurmiteLean.Phase2.intervalEnd T F h I).val</code> |
| [interval_entry_unique](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:178) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h)   (p : TurmiteLean.Phase2.EntryPort F),   (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I → p = TurmiteLean.Phase2.intervalEnd T F h I</code> |
| [interval_exit_unique](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:183) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h)   (p : TurmiteLean.Phase2.ExitPort F),   (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I → p = TurmiteLean.Phase2.intervalStart T F h I</code> |
| [interval_exactly_one_entry_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:192) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   (∃ p,       (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧         ∀ (q : TurmiteLean.Phase2.EntryPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p) ∧     ∃ p,       (TurmiteLean.SegmentExtraction.matching T F h).edge p.val = I ∧         ∀ (q : TurmiteLean.Phase2.ExitPort F), (TurmiteLean.SegmentExtraction.matching T F h).edge q.val = I → q = p</code> |
| [entry_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:203) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),   TurmiteLean.SegmentExtraction.Terminates T F →     TurmiteLean.HasCardinality (TurmiteLean.Phase2.EntryPort F) (2 * F.size)</code> |
| [exit_port_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:208) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells),   TurmiteLean.SegmentExtraction.Terminates T F → TurmiteLean.HasCardinality (TurmiteLean.Phase2.ExitPort F) (2 * F.size)</code> |
| [opposite_flag](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:216) | <code>∀ (F : TurmiteLean.ExchangedCells) (p : F.Port),   TurmiteLean.Phase2.entryFlag F (TurmiteLean.Phase2.oppositePort F p) = TurmiteLean.Phase2.entryFlag F p</code> |
| [oppositeEntry_distinct](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:223) | <code>∀ (F : TurmiteLean.ExchangedCells) (p : TurmiteLean.Phase2.EntryPort F),   TurmiteLean.Phase2.oppositeEntry F p ≠ p</code> |
| [entry_other_opposite](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:228) | <code>∀ (F : TurmiteLean.ExchangedCells) (a c : TurmiteLean.Phase2.EntryPort F),   a.val.cell = c.val.cell → a ≠ c → c.val = TurmiteLean.Phase2.oppositePort F a.val</code> |
| [repairing_other_old_exit](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/EntryPorts.lean:250) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (p : F.Port),   (TurmiteLean.GeometricSkeleton.repairingMatching T F).mate p =     (TurmiteLean.SequentialRepairing.localMatching T F).mate (TurmiteLean.Phase2.oppositePort F p)</code> |
| [entry_product_val](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:17) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.EntryPort F),   (TurmiteLean.Phase2.entryProduct T F h p).val = (TurmiteLean.GeometricSkeleton.graph T F h).Q p.val</code> |
| [entry_inverse_val](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:20) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.EntryPort F),   (TurmiteLean.Phase2.entryProductInverse T F h p).val = (TurmiteLean.GeometricSkeleton.graph T F h).Qinv p.val</code> |
| [entry_product_left_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:23) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.EntryPort F),   TurmiteLean.Phase2.entryProductInverse T F h (TurmiteLean.Phase2.entryProduct T F h p) = p</code> |
| [entry_product_right_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:27) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.EntryPort F),   TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.entryProductInverse T F h p) = p</code> |
| [exit_product_val](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:44) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.ExitPort F),   (TurmiteLean.Phase2.exitProduct T F h p).val = (TurmiteLean.GeometricSkeleton.graph T F h).Q p.val</code> |
| [exit_inverse_val](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:47) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : TurmiteLean.Phase2.ExitPort F),   (TurmiteLean.Phase2.exitProductInverse T F h p).val = (TurmiteLean.GeometricSkeleton.graph T F h).Qinv p.val</code> |
| [segment_successor_conjugate_definition](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:67) | <code>∀ (T : TurmiteLean.Configuration)   (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)   (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalSuccessor T F h I =     TurmiteLean.Phase2.intervalOfEntry T F h       (TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.intervalEnd T F h I))</code> |
| [segment_predecessor_conjugate_definition](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:71) | <code>∀ (T : TurmiteLean.Configuration)   (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)   (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalPredecessor T F h I =     TurmiteLean.Phase2.intervalOfEntry T F h       (TurmiteLean.Phase2.entryProductInverse T F h (TurmiteLean.Phase2.intervalEnd T F h I))</code> |
| [segment_left_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:75) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalPredecessor T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) = I</code> |
| [segment_right_inv](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:79) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalPredecessor T F h I) = I</code> |
| [segment_successor_formula](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:84) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalSuccessor T F h I =     (TurmiteLean.SegmentExtraction.matching T F h).edge       ((TurmiteLean.GeometricSkeleton.repairingMatching T F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val)</code> |
| [segment_successor_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:90) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =     TurmiteLean.Phase2.entryProduct T F h (TurmiteLean.Phase2.intervalEnd T F h I)</code> |
| [segment_predecessor_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:95) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalPredecessor T F h I) =     TurmiteLean.Phase2.entryProductInverse T F h (TurmiteLean.Phase2.intervalEnd T F h I)</code> |
| [segment_successor_start_port](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:100) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   (TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.intervalSuccessor T F h I)).val =     (TurmiteLean.GeometricSkeleton.repairingMatching T F).mate (TurmiteLean.Phase2.intervalEnd T F h I).val</code> |
| [segment_successor_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:107) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalStart T F h (TurmiteLean.Phase2.intervalSuccessor T F h I) =     TurmiteLean.Phase2.exitProductInverse T F h (TurmiteLean.Phase2.intervalStart T F h I)</code> |
| [interval_power_zero](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:121) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalPower T F h 0 I = I</code> |
| [interval_power_succ](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:123) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalPower T F h (n + 1) I =     TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalPower T F h n I)</code> |
| [interval_power_add](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:126) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (m n : Nat) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalPower T F h (m + n) I =     TurmiteLean.Phase2.intervalPower T F h m (TurmiteLean.Phase2.intervalPower T F h n I)</code> |
| [interval_power_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:133) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (n : Nat) (I : TurmiteLean.Phase2.Interval T F h),   (TurmiteLean.Phase2.intervalEnd T F h (TurmiteLean.Phase2.intervalPower T F h n I)).val =     (TurmiteLean.GeometricSkeleton.graph T F h).power n (TurmiteLean.Phase2.intervalEnd T F h I).val</code> |
| [interval_orbit_refl](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:153) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.IntervalOrbit T F h I I</code> |
| [interval_orbit_symm](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:155) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) {I J : TurmiteLean.Phase2.Interval T F h},   TurmiteLean.Phase2.IntervalOrbit T F h I J → TurmiteLean.Phase2.IntervalOrbit T F h J I</code> |
| [interval_orbit_trans](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:160) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) {I J K : TurmiteLean.Phase2.Interval T F h},   TurmiteLean.Phase2.IntervalOrbit T F h I J →     TurmiteLean.Phase2.IntervalOrbit T F h J K → TurmiteLean.Phase2.IntervalOrbit T F h I K</code> |
| [intervalOrbitClass_eq_iff](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:180) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (I J : TurmiteLean.Phase2.Interval T F h),   TurmiteLean.Phase2.intervalOrbitClass T F h I = TurmiteLean.Phase2.intervalOrbitClass T F h J ↔     TurmiteLean.Phase2.IntervalOrbit T F h I J</code> |
| [physical_local_routing](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:185) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (a c : TurmiteLean.Phase2.EntryPort F) (b d : F.Port),   a.val.cell = c.val.cell →     a ≠ c →       (TurmiteLean.SequentialRepairing.localMatching T F).mate a.val = b →         (TurmiteLean.SequentialRepairing.localMatching T F).mate c.val = d →           TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a) =               (TurmiteLean.SegmentExtraction.matching T F h).edge d ∧             (TurmiteLean.Phase2.intervalStart T F h                     (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h a))).val =                 d ∧               TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c) =                   (TurmiteLean.SegmentExtraction.matching T F h).edge b ∧                 (TurmiteLean.Phase2.intervalStart T F h                       (TurmiteLean.Phase2.intervalSuccessor T F h (TurmiteLean.Phase2.intervalOfEntry T F h c))).val =                   b</code> |
| [parallel_interval_fixed](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:209) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (p : F.Port),   (TurmiteLean.SegmentExtraction.matching T F h).mate p = (TurmiteLean.GeometricSkeleton.repairingMatching T F).mate p →     TurmiteLean.Phase2.intervalSuccessor T F h ((TurmiteLean.SegmentExtraction.matching T F h).edge p) =       (TurmiteLean.SegmentExtraction.matching T F h).edge p</code> |
| [no_interval_of_empty](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:221) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F), F.cells = [] → ∀ (I : TurmiteLean.Phase2.Interval T F h), False</code> |
| [no_interval_orbit_of_empty](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:225) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F),   F.cells = [] → ∀ (O : TurmiteLean.Phase2.IntervalOrbitClass T F h), False</code> |
| [empty_orbit_cardinality](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:229) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F),   F.cells = [] → TurmiteLean.HasCardinality (TurmiteLean.Phase2.IntervalOrbitClass T F h) 0</code> |
| [intervals_of_distinct_entries](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:235) | <code>∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)   (h : TurmiteLean.SegmentExtraction.Terminates T F) (a c : TurmiteLean.Phase2.EntryPort F),   a ≠ c → TurmiteLean.Phase2.intervalOfEntry T F h a ≠ TurmiteLean.Phase2.intervalOfEntry T F h c</code> |
| [Examples.empty_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:245) | <code>∀ (T : TurmiteLean.Configuration),   TurmiteLean.HasCardinality (TurmiteLean.Phase2.Interval T TurmiteLean.GeometricExamples.empty ⋯) 0</code> |
| [Examples.empty_native_orbits](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:249) | <code>∀ (T : TurmiteLean.Configuration),   TurmiteLean.HasCardinality (TurmiteLean.Phase2.IntervalOrbitClass T TurmiteLean.GeometricExamples.empty ⋯) 0</code> |
| [Examples.single_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:253) | <code>TurmiteLean.HasCardinality   (TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.single ⋯) 2</code> |
| [Examples.adjacent_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:256) | <code>TurmiteLean.HasCardinality   (TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯) 4</code> |
| [Examples.adjacent_empty_entry_end](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:259) | <code>(TurmiteLean.Phase2.intervalEnd       TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯       ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank             TurmiteLean.GeometricExamples.adjacent ⋯).edge         TurmiteLean.GeometricExamples.adjacentEast)).val =   TurmiteLean.GeometricExamples.adjacentWest</code> |
| [Examples.adjacent_empty_exit_start](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:267) | <code>(TurmiteLean.Phase2.intervalStart       TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯       ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank             TurmiteLean.GeometricExamples.adjacent ⋯).edge         TurmiteLean.GeometricExamples.adjacentEast)).val =   TurmiteLean.GeometricExamples.adjacentEast</code> |
| [Examples.adjacent_empty_retained](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:277) | <code>TurmiteLean.SegmentExtraction.FirstReturn     TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent     TurmiteLean.GeometricExamples.adjacentEast TurmiteLean.GeometricExamples.adjacentWest 0 ∧   (TurmiteLean.Phase2.intervalStart TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯         ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank               TurmiteLean.GeometricExamples.adjacent ⋯).edge           TurmiteLean.GeometricExamples.adjacentEast)).val ≠     (TurmiteLean.Phase2.intervalEnd TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent ⋯         ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank               TurmiteLean.GeometricExamples.adjacent ⋯).edge           TurmiteLean.GeometricExamples.adjacentEast)).val</code> |
| [Examples.shared_parallel_fixed](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:285) | <code>∀ (p : TurmiteLean.GeometricExamples.single.Port),   TurmiteLean.Phase2.intervalSuccessor TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single       TurmiteLean.GeometricExamples.shared_terminates       ((TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.sharedOld             TurmiteLean.GeometricExamples.single TurmiteLean.GeometricExamples.shared_terminates).edge         p) =     (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single           TurmiteLean.GeometricExamples.shared_terminates).edge       p</code> |
| [Examples.separated_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:290) | <code>TurmiteLean.HasCardinality   (TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯) 4</code> |
| [Examples.cluster_labels](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:293) | <code>TurmiteLean.HasCardinality   (TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.clusters ⋯) 8</code> |
| [Examples.separated_every_label](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:296) | <code>∀   (I : TurmiteLean.Phase2.Interval TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯),   (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated             ⋯).edge         (TurmiteLean.Phase2.intervalEnd TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯             I).val =       I ∧     (TurmiteLean.SegmentExtraction.matching TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated             ⋯).edge         (TurmiteLean.Phase2.intervalStart TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.separated ⋯             I).val =       I</code> |
| [Examples.same_cell_distinct_intervals](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:311) | <code>TurmiteLean.Phase2.intervalOfEntry       TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single       TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase2.Examples.singleNorthEntry ≠     TurmiteLean.Phase2.intervalOfEntry TurmiteLean.GeometricExamples.sharedOld TurmiteLean.GeometricExamples.single       TurmiteLean.GeometricExamples.shared_terminates TurmiteLean.Phase2.Examples.singleSouthEntry ∧   TurmiteLean.Phase2.Examples.singleNorthEntry.val.cell.val = TurmiteLean.Phase2.Examples.singleSouthEntry.val.cell.val</code> |
| [Examples.same_cell_distinct_new_arcs](/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Phase2/SegmentPermutation.lean:322) | <code>(TurmiteLean.GeometricExamples.single.switchConfiguration           TurmiteLean.GeometricExamples.sharedOld).arc       (TurmiteLean.GeometricExamples.single.global TurmiteLean.Phase2.Examples.singleNorthEntry.val) ≠     (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).arc       (TurmiteLean.GeometricExamples.single.global TurmiteLean.Phase2.Examples.singleSouthEntry.val) ∧   (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).arcCell       ((TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).arc         (TurmiteLean.GeometricExamples.single.global TurmiteLean.Phase2.Examples.singleNorthEntry.val)) =     (TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).arcCell       ((TurmiteLean.GeometricExamples.single.switchConfiguration TurmiteLean.GeometricExamples.sharedOld).arc         (TurmiteLean.GeometricExamples.single.global TurmiteLean.Phase2.Examples.singleSouthEntry.val))</code> |

These counts distinguish named source declarations, theorem declarations and generated kernel constants; they are not interchangeable counts of independent mathematical theorems.

## Build, audit and reproducible evidence

Run the separate entrypoint with `sh scripts/verify_phase2.sh`. It uses Python 3 standard-library infrastructure and the pinned Lean/Lake toolchain, with Git available for archival-blob and tag checks. It does not modify the archived verifier, the root imports, dependencies or frozen evidence.

| Check | Result |
|---|---|
| Lean / Lake | Lean 4.34.1; Lake 5.0.0-src+5045d00 |
| Phase II aggregate build | PASS, 37 jobs for the selected module target |
| Individual new modules / aggregate import | PASS, all three nested module files compiled independently |
| Named Phase II declaration signatures | 105, including 67 theorem declarations and 38 other definitions/abbreviations |
| New audited dependency records | 132: 130 in the Phase2 namespace and 2 additional imported-definition equations |
| All newly seen constant types | 132 exact signatures, including generated helpers/equations |
| Combined dependency environment | 1,684 records = original 1,552 plus 132 new records |
| Original types in the Phase II environment | All 738 signatures individually unchanged |
| Original dependencies in the Phase II environment | All 1,552 records individually unchanged |
| New source scan | All 3 nested sources, the audit source and 3 generated statement probes scanned: 7 Lean files |
| Allowed foundations | Only `propext`, `Classical.choice`, `Quot.sound`; no project-specific or proof-placeholder dependency |
| Separate archived build/verifier | PASS, 35 build jobs; original 36-source scan, 738 named signatures and 1,552 records |
| Frozen C2 comparison | Current archived statement/audit files and generated old statement checks byte-identical |
| Preservation | All 106 archived files and both approved D0 documents byte-identical |

The two additional imported-definition equations are:

- `TurmiteLean.Tile.switch.eq_1`: no foundational dependencies.
- `TurmiteLean.Tile.switch.eq_2`: no foundational dependencies.

They were materialised during elaboration of the physical tile computation and are **additional constants**, not changes to the archived tile definition or its existing records. The first verifier draft incorrectly classified every non-Phase2 name as a frozen record. The corrected verifier identifies archived records by their frozen names, compares each individually, and audits every additional constant. No original record was changed or missing. Their exact types are included in [phase2_all_constant_statements.txt](phase2_D1_evidence/phase2_all_constant_statements.txt).

The audit enumerates all `TurmiteLean` constants in the extended environment and calls Lean's transitive dependency collector. Source-declaration enumeration is independently checked against the signature probe and kernel-record coverage. Every new constant, including helpers and lazily generated equations, has both a signature and an audited dependency record. The source scanner covers nested modules and proof escapes. [auditor_self_check.txt](phase2_D1_evidence/auditor_self_check.txt) records that custom dependencies, missing/duplicate/malformed inventories and forbidden tokens are rejected, while ordinary `decide` and noncomputable definitions remain permitted.

| Command | Exit | Saved output |
|---|---:|---|
| `lean --version` | 0 | [toolchain_lean.txt](phase2_D1_evidence/toolchain_lean.txt) |
| `lake --version` | 0 | [toolchain_lake.txt](phase2_D1_evidence/toolchain_lake.txt) |
| `lake build TurmiteLean.Phase2.All` | 0 | [phase2_build.txt](phase2_D1_evidence/phase2_build.txt) |
| `lake env lean TurmiteLean/Phase2/All.lean` | 0 | [compile_All.txt](phase2_D1_evidence/compile_All.txt) |
| `lake env lean TurmiteLean/Phase2/EntryPorts.lean` | 0 | [compile_EntryPorts.txt](phase2_D1_evidence/compile_EntryPorts.txt) |
| `lake env lean TurmiteLean/Phase2/SegmentPermutation.lean` | 0 | [compile_SegmentPermutation.txt](phase2_D1_evidence/compile_SegmentPermutation.txt) |
| `lake env lean .lake/phase2_D1_verification/generated/Phase2StatementChecks.lean` | 0 | [phase2_theorem_statements.txt](phase2_D1_evidence/phase2_theorem_statements.txt) |
| `lake env lean .lake/phase2_D1_verification/generated/ArchiveStatementChecks.lean` | 0 | [archive_theorem_statements_in_phase2.txt](phase2_D1_evidence/archive_theorem_statements_in_phase2.txt) |
| `lake env lean scripts/phase2/KernelAudit.lean` | 0 | [combined_kernel_axiom_audit.txt](phase2_D1_evidence/combined_kernel_axiom_audit.txt) |
| `lake env lean .lake/phase2_D1_verification/generated/Phase2AllConstantChecks.lean` | 0 | [phase2_all_constant_statements.txt](phase2_D1_evidence/phase2_all_constant_statements.txt) |
| `lake build` | 0 | [archived_build.txt](phase2_D1_evidence/archived_build.txt) |
| `sh scripts/verify.sh` | 0 | [archived_verify.txt](phase2_D1_evidence/archived_verify.txt) |

Primary evidence:

- [verification_summary.json](phase2_D1_evidence/verification_summary.json): command statuses, timestamps, hashes and complete counts.
- [phase2_kernel_axiom_audit.txt](phase2_D1_evidence/phase2_kernel_axiom_audit.txt): all 132 new records.
- [combined_kernel_axiom_audit.txt](phase2_D1_evidence/combined_kernel_axiom_audit.txt): all 1,684 records.
- [archive_theorem_statements_in_phase2.txt](phase2_D1_evidence/archive_theorem_statements_in_phase2.txt) and [archive_kernel_audit_in_phase2.txt](phase2_D1_evidence/archive_kernel_audit_in_phase2.txt): fresh original-entry checks in the extended import environment.
- [verified_source_sha256.json](phase2_D1_evidence/verified_source_sha256.json): new source and infrastructure hashes.
- [preservation_manifest.json](phase2_D1_evidence/preservation_manifest.json): hashes of the 106 archived files and the two approved D0 documents.

The generated statement probes live under ignored `.lake/phase2_D1_verification/generated/` and are recreated by the entrypoint. Canonical inventories are reproducible from the pinned source/toolchain; execution logs and timestamps describe a particular run and can vary with the build cache. The initial pre-implementation archive checks/build/verifier are additionally retained in ignored `.lake/phase2_D1_verification/`.

## Preservation, D0 correspondence and D2 obligations

Work remains on `phase2-interval-permutation`. HEAD is still `c47a5eae91281790758b73ae1269d6a3f1386300`; tag `truchet-lean-v1.0-A-C2` retains annotated object `42d2726b4febe495af69462284d8ece9ef070c57` and resolves to that commit. No archived source, inventory, verifier or historical evidence was edited. Both approved D0 documents remain unchanged. Both protected reference trees remained strictly read-only; no reference script was executed. No dependency, commit, tag or remote push was introduced. New D1 sources, scripts, evidence and this report are deliberately unstaged.

No mathematical error or need for stronger hypotheses was found relative to the approved D0 construction. Two representation details are explicit: endpoint APIs store proof-carrying entry/exit subtypes rather than bare ports, and uniqueness uses an existential plus a universal uniqueness clause. Projecting `.val` gives precisely the D0 port formulas. These do not change the mathematics or the assumptions.

D2 still needs to prove the native entry-orbit/connected-component equivalence, lift it to the interval-orbit/component bijection, compare it with A's unordered orbit pairs, and compose it with the existing B2 reconstruction. General one-orbit-per-affected-curve and factor-of-two count theorems have **not** been proved in D1. Identification with Born°/origin, interval-orbit boxes, local switch factorisation, hypergraph attachment, planar chords and bin/dynamical statements remain later, separately authorised work.

D1 stops at the verified construction and native orbit relation. The sources and evidence are ready for review.
