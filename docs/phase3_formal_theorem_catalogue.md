# Phase III formal theorem catalogue

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

**Verified finite programme; no population/scaling closure claimed.** Lean 4.34.1, no external packages; 1,169 Phase III named declarations = 801 theorems plus 368 other named declarations, with 374 generated constants, hence 1,543 Phase III dependency/type records. Combined project records total 3,657. Generated recursors, quotient lifts, finite helper fields and instances are audited as well as named theorems.

The exhaustive [correspondence register](phase3_manuscript_lean_correspondence.md#5-exhaustive-theorem-by-theorem-register--801-exact-kernel-types) prints all theorem types. The frozen final [named inventory](phase3_D5b5b_evidence/final/phase3_declarations.json), [all constant types](phase3_D5b5b_evidence/final/Phase3AllConstantChecks.txt) and [combined kernel records](phase3_D5b5b_evidence/final/combined_kernel_audit.txt) remain unchanged. The following is a concise principal interface catalogue with selected exact definitions/bijections included.

## 1. Dependency structure

```mermaid
flowchart TD
  A[Phase I: perfect matchings and paired full-Q orbits] --> B[Geometric extraction and reconstruction under termination]
  B --> C[Exact supporting-cell geometry and physical join/split]
  C --> D[Phase II: canonical entry intervals, native orbits and boxes]
  D --> E[Physical current permutations and end/start factors]
  E --> L[D5b.1 independent old arcs and local incidence]
  L --> R[D5b.2 physical route walks and native equivalence]
  E --> I[D5b.3 independent factor-invariant blocks]
  L --> G[D5b.4b old marking, STAR and Self-only pieces]
  I --> G
  G --> H[Companion sites, incidence and hypergraph blocks]
  H --> S[D5b.4c-b slot rotations]
  H --> P[Independent actual first return]
  S --> F[Derived factorisation: Psi = delta after Theta]
  P --> F
  P --> O[Independent native compression and physical curves]
  D --> Q[D5b.5b independent return support and quotient coherence]
  O --> Q
  Q --> X[Exact compressed boxes]
  L --> Y[Unmarked local flanking containment]
  X --> Y
  Y --> Z[Comparator and inclusive threshold arithmetic]
```

This is a proof dependency diagram. It introduces no implied dynamical, planar or retention assumption. Slot factorisation is not needed to define the physical return or its native equivalence. Physical curve support is not used to define compressed support or its finite proof.

## 2. Frames and principal interfaces

U means a general current configuration on the fixed old S-edge carrier. A is a duplicate-free selected-site list. W means T,F,h,γ,STAR; not every marked helper needs STAR. All equality/membership/coverage/setoid/threshold premises remain explicit in the exact types below. Typed subtypes carry their genuine membership proofs, not desired conclusions.

### `oldVisitArcBijection`

D5b.1; supporting P3 unified local routing; §12gj S4; referee4 §3.1. Frame: T,F; h for intervals; no marking. Source [TurmiteLean/Phase3/LocalIncidence.lean:112](../TurmiteLean/Phase3/LocalIncidence.lean#L112).

```lean
TurmiteLean.Phase3.oldVisitArcBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    TurmiteLean.Bijection (TurmiteLean.Phase3.OldVisit F) (TurmiteLean.Phase3.OldArcInF T F)
```

### `final_visit_routing`

D5b.1; supporting P3 unified local routing; §12gj S4; referee4 §3.1. Frame: T,F; h for intervals; no marking. Source [TurmiteLean/Phase3/LocalIncidence.lean:254](../TurmiteLean/Phase3/LocalIncidence.lean#L254).

```lean
TurmiteLean.Phase3.final_visit_routing : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (v : TurmiteLean.Phase3.OldVisit F),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.incomingOld T F h v) =
    TurmiteLean.Phase3.outgoingOld T F h (TurmiteLean.Phase2.oppositeEntry F v)
```

### `final_flanking`

D5b.1; supporting P3 unified local routing; §12gj S4; referee4 §3.1. Frame: T,F; h for intervals; no marking. Source [TurmiteLean/Phase3/LocalIncidence.lean:273](../TurmiteLean/Phase3/LocalIncidence.lean#L273).

```lean
TurmiteLean.Phase3.final_flanking : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) (TurmiteLean.Phase3.leftOldFlank T F h J) = J ∧
    TurmiteLean.Phase2.currentSuccessor T F h (F.switchConfiguration T) J = TurmiteLean.Phase3.rightOldFlank T F h J
```

### `route_adjacent_iff_physical_edge`

D5b.2; supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1. Frame: T,F,h,U; physical bridge adds outside-F agreement. Source [TurmiteLean/Phase3/RoutingHypergraph.lean:134](../TurmiteLean/Phase3/RoutingHypergraph.lean#L134).

```lean
TurmiteLean.Phase3.route_adjacent_iff_physical_edge : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteAdjacent T F h U A B ↔
    ∃ a p q,
      p ≠ q ∧
        TurmiteLean.Phase3.routeEdgeOf U F p = a ∧
          TurmiteLean.Phase3.routeEdgeOf U F q = a ∧
            TurmiteLean.Phase3.routeVertexOf T F h p = A ∧ TurmiteLean.Phase3.routeVertexOf T F h q = B
```

### `route_connected_iff_native`

D5b.2; supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1. Frame: T,F,h,U; physical bridge adds outside-F agreement. Source [TurmiteLean/Phase3/RoutingHypergraph.lean:236](../TurmiteLean/Phase3/RoutingHypergraph.lean#L236).

```lean
TurmiteLean.Phase3.route_connected_iff_native : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A B : TurmiteLean.Phase3.RouteVertex T F h),
  TurmiteLean.Phase3.RouteConnected T F h U A B ↔ TurmiteLean.Phase2.CurrentIntervalOrbit T F h U A B
```

### `routeOrbitBijection`

D5b.2; supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1. Frame: T,F,h,U; physical bridge adds outside-F agreement. Source [TurmiteLean/Phase3/RoutingHypergraph.lean:264](../TurmiteLean/Phase3/RoutingHypergraph.lean#L264).

```lean
TurmiteLean.Phase3.routeOrbitBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.Bijection (TurmiteLean.Phase3.RouteComponent T F h U)
          (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h U)
```

### `routeAffectedBijection`

D5b.2; supporting P1/P3 exact curve routing; P2 full-F current convention; referee4 §§2.2,3.1. Frame: T,F,h,U; physical bridge adds outside-F agreement. Source [TurmiteLean/Phase3/RoutingHypergraph.lean:276](../TurmiteLean/Phase3/RoutingHypergraph.lean#L276).

```lean
TurmiteLean.Phase3.routeAffectedBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        TurmiteLean.SequentialRepairing.AgreeOutside T U F →
          TurmiteLean.Bijection (TurmiteLean.Phase3.RouteComponent T F h U) (F.AffectedComponents U)
```

### `interaction_finest_common_invariant`

D5b.3; supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement. Frame: T,F,h,U, site selection; generic invariant-setoid premises explicit. Source [TurmiteLean/Phase3/InteractionBlocks.lean:441](../TurmiteLean/Phase3/InteractionBlocks.lean#L441).

```lean
TurmiteLean.Phase3.interaction_finest_common_invariant : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F) (U : TurmiteLean.Configuration)
  (A : TurmiteLean.Phase3.SiteSelection F) (ρ : Setoid (TurmiteLean.Phase2.Interval T F h)),
  (∀ (J : TurmiteLean.Phase2.Interval T F h), Setoid.r J (TurmiteLean.Phase2.currentSuccessor T F h U J)) →
    (∀ (x : TurmiteLean.Phase3.SelectedSite A) (J : TurmiteLean.Phase2.Interval T F h),
        Setoid.r J (TurmiteLean.Phase2.intervalEndSwitch T F h x.val J)) →
      ∀ (J K : TurmiteLean.Phase2.Interval T F h),
        TurmiteLean.Phase3.blockOf T F h U A J = TurmiteLean.Phase3.blockOf T F h U A K → Setoid.r J K
```

### `interactionOrbitDecomposition`

D5b.3; supporting P4 invariant blocks; referee4 §§2.2,2.4; D5a N5–N7 refinement. Frame: T,F,h,U, site selection; generic invariant-setoid premises explicit. Source [TurmiteLean/Phase3/InteractionBlocks.lean:381](../TurmiteLean/Phase3/InteractionBlocks.lean#L381).

```lean
TurmiteLean.Phase3.interactionOrbitDecomposition : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (U : TurmiteLean.Configuration) →
        (A : TurmiteLean.Phase3.SiteSelection F) →
          TurmiteLean.Bijection
            (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (TurmiteLean.Phase3.selectedConfiguration U A))
            (TurmiteLean.Phase3.InteractionOrbitSum T F h U A)
```

### `star_iff_arc_coverage`

D5b.4b G1; supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope. Frame: T,F,h, supplied γ; STAR only where explicitly quantified. Source [TurmiteLean/Phase3/GammaStar.lean:90](../TurmiteLean/Phase3/GammaStar.lean#L90).

```lean
TurmiteLean.Phase3.star_iff_arc_coverage : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ ↔
    ∀ (x : F.CellIn), ∃ a, T.arcCell a.val = x.val ∧ TurmiteLean.Phase3.ownerOldArc T F h a = γ
```

### `old_arc_owner_physical`

D5b.4b G1; supporting P3 Γ/companion reading and P4 marking; referee4 P3/P4 scope. Frame: T,F,h, supplied γ; STAR only where explicitly quantified. Source [TurmiteLean/Phase3/GammaStar.lean:26](../TurmiteLean/Phase3/GammaStar.lean#L26).

```lean
TurmiteLean.Phase3.old_arc_owner_physical : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (a : TurmiteLean.Phase3.OldArcInF T F),
  ((TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h T ⋯).toFun
        (TurmiteLean.Phase3.ownerOldArc T F h a)).val =
    T.arcCurve a.val
```

### `gammaRestriction`

D5b.4b G2; supporting P4(i) actual Self-only configuration/native pieces; referee4 §4. Frame: T,F,h,γ; no cut-only assumption; STAR only in exact type. Source [TurmiteLean/Phase3/GammaPieces.lean:115](../TurmiteLean/Phase3/GammaPieces.lean#L115).

```lean
TurmiteLean.Phase3.gammaRestriction : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Bijection (TurmiteLean.Phase3.GammaInterval T F h γ) (TurmiteLean.Phase3.GammaInterval T F h γ)
```

### `self_non_gamma_rotation_unchanged`

D5b.4b G2; supporting P4(i) actual Self-only configuration/native pieces; referee4 §4. Frame: T,F,h,γ; no cut-only assumption; STAR only in exact type. Source [TurmiteLean/Phase3/GammaPieces.lean:94](../TurmiteLean/Phase3/GammaPieces.lean#L94).

```lean
TurmiteLean.Phase3.self_non_gamma_rotation_unchanged : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase3.ownerOld T F h J ≠ γ →
    TurmiteLean.Phase2.currentSuccessor T F h (TurmiteLean.Phase3.selfConfiguration T F h γ) J =
      TurmiteLean.Phase2.currentSuccessor T F h T J
```

### `gammaPieceFullOrbitBijection`

D5b.4b G2; supporting P4(i) actual Self-only configuration/native pieces; referee4 §4. Frame: T,F,h,γ; no cut-only assumption; STAR only in exact type. Source [TurmiteLean/Phase3/GammaPieces.lean:254](../TurmiteLean/Phase3/GammaPieces.lean#L254).

```lean
TurmiteLean.Phase3.gammaPieceFullOrbitBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Bijection (TurmiteLean.Phase3.GammaPiece T F h γ) (TurmiteLean.Phase3.GammaFullOrbit T F h γ)
```

### `companionVisitSiteBijection`

D5b.4b G3; supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4. Frame: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. Source [TurmiteLean/Phase3/CompanionIncidence.lean:65](../TurmiteLean/Phase3/CompanionIncidence.lean#L65).

```lean
TurmiteLean.Phase3.companionVisitSiteBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Phase3.Star T F h γ →
          (K : TurmiteLean.Phase3.Companion T F h γ) →
            TurmiteLean.Bijection (TurmiteLean.Phase3.CompanionVisit T F h γ K)
              (TurmiteLean.Phase3.CompanionSite T F h γ K)
```

### `single_site_flanks_same_piece`

D5b.4b G3; supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4. Frame: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. Source [TurmiteLean/Phase3/CompanionIncidence.lean:147](../TurmiteLean/Phase3/CompanionIncidence.lean#L147).

```lean
TurmiteLean.Phase3.single_site_flanks_same_piece : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (x : TurmiteLean.Phase3.SingleSite T F h γ),
  TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaIncoming T F h γ x) =
    TurmiteLean.Phase3.pieceOf T F h γ (TurmiteLean.Phase3.gammaOutgoing T F h γ x)
```

### `companionSiteRotation`

D5b.4b G3; supporting P3(a), P4(ii), P5 physical site incidence; referee4 §§3.3,5.4. Frame: T,F,h,γ, typed Single/CompanionSite; STAR only in exact type. Source [TurmiteLean/Phase3/CompanionIncidence.lean:220](../TurmiteLean/Phase3/CompanionIncidence.lean#L220).

```lean
TurmiteLean.Phase3.companionSiteRotation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Phase3.Star T F h γ →
          (K : TurmiteLean.Phase3.Companion T F h γ) →
            TurmiteLean.Bijection (TurmiteLean.Phase3.CompanionSite T F h γ K)
              (TurmiteLean.Phase3.CompanionSite T F h γ K)
```

### `pieceSiteComponentBijection`

D5b.4b G4–G5; supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4. Frame: T,F,h,γ; independent incidence; STAR for the comparison/transfer. Source [TurmiteLean/Phase3/CompanionHypergraph.lean:366](../TurmiteLean/Phase3/CompanionHypergraph.lean#L366).

```lean
TurmiteLean.Phase3.pieceSiteComponentBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Phase3.Star T F h γ →
          TurmiteLean.Bijection
            (TurmiteLean.Phase3.InteractionComponent T F h (TurmiteLean.Phase3.selfConfiguration T F h γ)
              (TurmiteLean.Phase3.singleSelection T F h γ))
            (TurmiteLean.Phase3.PieceComponent T F h γ)
```

### `pieceAffectedCurveDecomposition`

D5b.4b G4–G5; supporting P4(ii) component locality/restricted orbit decomposition; referee4 §2.4. Frame: T,F,h,γ; independent incidence; STAR for the comparison/transfer. Source [TurmiteLean/Phase3/CompanionHypergraph.lean:653](../TurmiteLean/Phase3/CompanionHypergraph.lean#L653).

```lean
TurmiteLean.Phase3.pieceAffectedCurveDecomposition : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          TurmiteLean.Bijection (F.AffectedComponents (F.switchConfiguration T))
            (TurmiteLean.Phase3.PieceOrbitSum T F h γ star)
```

### `gammaIncoming_injective`

D5b.4c-b R1; supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4. Frame: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. Source [TurmiteLean/Phase3/GammaSlots.lean:17](../TurmiteLean/Phase3/GammaSlots.lean#L17).

```lean
TurmiteLean.Phase3.gammaIncoming_injective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  {x y : TurmiteLean.Phase3.SingleSite T F h γ},
  TurmiteLean.Phase3.gammaIncoming T F h γ x = TurmiteLean.Phase3.gammaIncoming T F h γ y → x = y
```

### `companionSlotRotation`

D5b.4c-b R1; supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4. Frame: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. Source [TurmiteLean/Phase3/GammaSlots.lean:158](../TurmiteLean/Phase3/GammaSlots.lean#L158).

```lean
TurmiteLean.Phase3.companionSlotRotation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Phase3.Star T F h γ →
          TurmiteLean.Phase3.Companion T F h γ →
            TurmiteLean.Bijection (TurmiteLean.Phase3.GammaInterval T F h γ) (TurmiteLean.Phase3.GammaInterval T F h γ)
```

### `companion_slot_product_complete`

D5b.4c-b R1; supporting P3/P4 companion action; explicit slot refinement in approved D5b.4c §§3–4. Frame: T,F,h,γ; actual sites/slots; STAR for rotation/product conclusions. Source [TurmiteLean/Phase3/GammaSlots.lean:328](../TurmiteLean/Phase3/GammaSlots.lean#L328).

```lean
TurmiteLean.Phase3.companion_slot_product_complete : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (L : List (TurmiteLean.Phase3.Companion T F h γ)),
  L.Nodup →
    (∀ (K : TurmiteLean.Phase3.Companion T F h γ), K ∈ L) →
      TurmiteLean.Phase3.companionSlotProductFor T F h γ star L = TurmiteLean.Phase3.companionSlotProduct T F h γ star
```

### `gammaReturnPermutation`

D5b.4c-b R2; supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5. Frame: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. Source [TurmiteLean/Phase3/GammaReturn.lean:143](../TurmiteLean/Phase3/GammaReturn.lean#L143).

```lean
TurmiteLean.Phase3.gammaReturnPermutation : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        TurmiteLean.Phase3.Star T F h γ →
          TurmiteLean.Bijection (TurmiteLean.Phase3.GammaInterval T F h γ) (TurmiteLean.Phase3.GammaInterval T F h γ)
```

### `gamma_return_first_positive`

D5b.4c-b R2; supporting P3 cyclic-word routing; independent first-return refinement, D5b.4c §5. Frame: T,F,h,γ; STAR for return subtype maps; time bounds need no STAR. Source [TurmiteLean/Phase3/GammaReturn.lean:173](../TurmiteLean/Phase3/GammaReturn.lean#L173).

```lean
TurmiteLean.Phase3.gamma_return_first_positive : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h),
  TurmiteLean.Phase3.Star T F h γ →
    ∀ (I : TurmiteLean.Phase3.GammaInterval T F h γ),
      TurmiteLean.Phase3.ownerOld T F h
            (TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T)
              (TurmiteLean.Phase3.gammaReturnTime T F h γ I) I.val) =
          γ ∧
        ∀ (k : Nat),
          0 < k →
            k < TurmiteLean.Phase3.gammaReturnTime T F h γ I →
              TurmiteLean.Phase3.ownerOld T F h
                  (TurmiteLean.Phase2.currentIntervalPower T F h (F.switchConfiguration T) k I.val) ≠
                γ
```

### `gamma_return_factorisation`

D5b.4c-b R3; supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6. Frame: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. Source [TurmiteLean/Phase3/GammaReturnFactorisation.lean:78](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L78).

```lean
TurmiteLean.Phase3.gamma_return_factorisation : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ),
  TurmiteLean.Phase3.gammaReturnPermutation T F h γ star =
    (TurmiteLean.Phase3.companionSlotProduct T F h γ star).trans (TurmiteLean.Phase3.gammaRestriction T F h γ)
```

### `gamma_return_inverse_factorisation`

D5b.4c-b R3; supporting P3/P4 plus reviewed Ψ=δ∘Θ refinement, D5b.4c §6. Frame: T,F,h,γ; STAR for Ψ factorisation; local support helpers weaker. Source [TurmiteLean/Phase3/GammaReturnFactorisation.lean:70](../TurmiteLean/Phase3/GammaReturnFactorisation.lean#L70).

```lean
TurmiteLean.Phase3.gamma_return_inverse_factorisation : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  (TurmiteLean.Phase3.gammaReturnPermutation T F h γ star).invFun I =
    (TurmiteLean.Phase3.companionSlotProduct T F h γ star).invFun
      ((TurmiteLean.Phase3.gammaRestriction T F h γ).invFun I)
```

### `gamma_return_native_iff_final`

D5b.4c-b R4; supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7. Frame: T,F,h,γ,STAR; independently defined native Ψ relation. Source [TurmiteLean/Phase3/GammaReturnOrbits.lean:142](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L142).

```lean
TurmiteLean.Phase3.gamma_return_native_iff_final : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (I J : TurmiteLean.Phase3.GammaInterval T F h γ),
  TurmiteLean.Phase3.GammaReturnOrbit T F h γ star I J ↔
    TurmiteLean.Phase2.CurrentIntervalOrbit T F h (F.switchConfiguration T) I.val J.val
```

### `gammaReturnOrbitBijection`

D5b.4c-b R4; supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7. Frame: T,F,h,γ,STAR; independently defined native Ψ relation. Source [TurmiteLean/Phase3/GammaReturnOrbits.lean:187](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L187).

```lean
TurmiteLean.Phase3.gammaReturnOrbitBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          TurmiteLean.Bijection (TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
            (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
```

### `gammaReturnAffectedBijection`

D5b.4c-b R4; supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7. Frame: T,F,h,γ,STAR; independently defined native Ψ relation. Source [TurmiteLean/Phase3/GammaReturnOrbits.lean:194](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L194).

```lean
TurmiteLean.Phase3.gammaReturnAffectedBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) →
        (star : TurmiteLean.Phase3.Star T F h γ) →
          TurmiteLean.Bijection (TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
            (F.AffectedComponents (F.switchConfiguration T))
```

### `gamma_return_affected_representative`

D5b.4c-b R4; supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7. Frame: T,F,h,γ,STAR; independently defined native Ψ relation. Source [TurmiteLean/Phase3/GammaReturnOrbits.lean:199](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L199).

```lean
TurmiteLean.Phase3.gamma_return_affected_representative : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (I : TurmiteLean.Phase3.GammaInterval T F h γ),
  ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun
        (TurmiteLean.Phase3.gammaReturnClass T F h γ star I)).val =
    (F.switchConfiguration T).curveComponent (F.global (TurmiteLean.Phase2.intervalEnd T F h I.val).val)
```

### `gamma_return_piece_surjective`

D5b.4c-b R4; supporting P1/P3 one interval orbit per curve; P4 block transfer; D5b.4c §7. Frame: T,F,h,γ,STAR; independently defined native Ψ relation. Source [TurmiteLean/Phase3/GammaReturnOrbits.lean:232](../TurmiteLean/Phase3/GammaReturnOrbits.lean#L232).

```lean
TurmiteLean.Phase3.gamma_return_piece_surjective : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (C : TurmiteLean.Phase3.PieceComponent T F h γ),
  ∃ O, TurmiteLean.Phase3.gammaReturnToPieceComponent T F h γ star O = C
```

### `gamma_return_departures_cover`

D5b.5b S1; supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5. Frame: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. Source [TurmiteLean/Phase3/GammaReturnSupport.lean:178](../TurmiteLean/Phase3/GammaReturnSupport.lean#L178).

```lean
TurmiteLean.Phase3.gamma_return_departures_cover : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J =
      TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O →
    ∃ I,
      TurmiteLean.Phase3.gammaReturnClass T F h γ star I = O ∧
        ∃ k, TurmiteLean.Phase3.returnStepInterval T F h γ I k = J
```

### `gamma_return_support_iff_full`

D5b.5b S1; supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5. Frame: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. Source [TurmiteLean/Phase3/GammaReturnSupport.lean:197](../TurmiteLean/Phase3/GammaReturnSupport.lean#L197).

```lean
TurmiteLean.Phase3.gamma_return_support_iff_full : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c ↔
    TurmiteLean.Phase3.FullNativeSupport T F h (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O) c
```

### `finalNativeIntervalBijection`

D5b.5b S1; supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5. Frame: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. Source [TurmiteLean/Phase3/GammaReturnSupport.lean:236](../TurmiteLean/Phase3/GammaReturnSupport.lean#L236).

```lean
TurmiteLean.Phase3.finalNativeIntervalBijection : (T : TurmiteLean.Configuration) →
  (F : TurmiteLean.ExchangedCells) →
    (h : TurmiteLean.SegmentExtraction.Terminates T F) →
      TurmiteLean.Bijection (TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
        (TurmiteLean.Phase2.IntervalOrbitClass T F h)
```

### `final_native_reconstruction_coherent`

D5b.5b S1; supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5. Frame: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. Source [TurmiteLean/Phase3/GammaReturnSupport.lean:256](../TurmiteLean/Phase3/GammaReturnSupport.lean#L256).

```lean
TurmiteLean.Phase3.final_native_reconstruction_coherent : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T)),
  (TurmiteLean.Phase2.intervalOrbitReconstructionBijection T F h).toFun
      ((TurmiteLean.Phase3.finalNativeIntervalBijection T F h).toFun H) =
    (TurmiteLean.Phase2.currentIntervalOrbitReconstructionBijection T F h (F.switchConfiguration T) ⋯).toFun H
```

### `gamma_return_support_reconstruction`

D5b.5b S1; supporting S1′/P1(ii)/P3 decorations; half-open refinement in D5b.5a §§3–5. Frame: Unmarked quotient bridge T,F,h; step adds γ; compressed union adds STAR. Source [TurmiteLean/Phase3/GammaReturnSupport.lean:265](../TurmiteLean/Phase3/GammaReturnSupport.lean#L265).

```lean
TurmiteLean.Phase3.gamma_return_support_reconstruction : ∀ (T : TurmiteLean.Configuration)
  (F : TurmiteLean.ExchangedCells) (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h) (star : TurmiteLean.Phase3.Star T F h γ)
  (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star) (c : TurmiteLean.Cell),
  TurmiteLean.Phase3.GammaReturnSupport T F h γ star O c ↔
    (F.switchConfiguration T).CurveSupport ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun O).val
      c
```

### `gamma_return_box_exact`

D5b.5b S2; supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6. Frame: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. Source [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:44](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L44).

```lean
TurmiteLean.Phase3.gamma_return_box_exact : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.BoundingBox.Exact (TurmiteLean.Phase3.GammaReturnSupport T F h γ star O)
    (TurmiteLean.Phase3.gammaReturnBox T F h γ star O)
```

### `gamma_return_box_physical`

D5b.5b S2; supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6. Frame: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. Source [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:103](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L103).

```lean
TurmiteLean.Phase3.gamma_return_box_physical : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O =
    TurmiteLean.BoundingBoxReconstruction.curveBox T F h
      ((TurmiteLean.Phase3.gammaReturnAffectedBijection T F h γ star).toFun O)
```

### `gamma_return_box_two_endpoints`

D5b.5b S2; supporting P1(ii) and two-endpoint β-hat equality; D5b.5a §6. Frame: Step T,F,h,γ; compressed box W; finite-list coverage where explicit. Source [TurmiteLean/Phase3/GammaReturnBoundingBox.lean:159](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L159).

```lean
TurmiteLean.Phase3.gamma_return_box_two_endpoints : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star),
  TurmiteLean.Phase3.gammaReturnBox T F h γ star O =
    TurmiteLean.Phase3.fullTwoEndpointBoxOn T F h (TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O)
      (TurmiteLean.Phase2.intervalLabels T F h)
```

### `full_final_flanking_box`

D5b.5b S3; supporting P5 local comparator β-plus; D5b.5a §7. Frame: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. Source [TurmiteLean/Phase3/GammaFlankingBounds.lean:51](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L51).

```lean
TurmiteLean.Phase3.full_final_flanking_box : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F)
  (H : TurmiteLean.Phase2.CurrentIntervalOrbitClass T F h (F.switchConfiguration T))
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J = H →
    TurmiteLean.BoundingBox.Below (TurmiteLean.Phase3.flankingBox T F h J) (TurmiteLean.Phase3.fullFinalBox T F h H)
```

### `gamma_return_flanking_box`

D5b.5b S3; supporting P5 local comparator β-plus; D5b.5a §7. Frame: Unmarked full-final bound T,F,h; compressed transfer W; native membership explicit. Source [TurmiteLean/Phase3/GammaFlankingBounds.lean:71](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L71).

```lean
TurmiteLean.Phase3.gamma_return_flanking_box : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J =
      TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O →
    TurmiteLean.BoundingBox.Below (TurmiteLean.Phase3.flankingBox T F h J)
      (TurmiteLean.Phase3.gammaReturnBox T F h γ star O)
```

### `scale_bin_exists_unique`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:74](../TurmiteLean/Phase3/GammaGrowthBins.lean#L74).

```lean
TurmiteLean.Phase3.scale_bin_exists_unique : ∀ (t : Nat → Nat),
  t 0 = 1 →
    (∀ (i j : Nat), i < j → t i < t j) →
      (∀ (n : Nat), ∃ k, n < t k) →
        ∀ (b : TurmiteLean.BoundingBox.OptionalBox),
          b ≠ none → ∃ k, TurmiteLean.Phase3.InScaleBin t k b ∧ ∀ (j : Nat), TurmiteLean.Phase3.InScaleBin t j b → j = k
```

### `bin_equal_iff_threshold`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:106](../TurmiteLean/Phase3/GammaGrowthBins.lean#L106).

```lean
TurmiteLean.Phase3.bin_equal_iff_threshold : ∀ (t : Nat → Nat) (k : Nat)
  (base target : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below base target →
    TurmiteLean.Phase3.InScaleBin t k base →
      (TurmiteLean.Phase3.InScaleBin t k target ↔ TurmiteLean.Phase3.inclusiveDiameter target < t (k + 1))
```

### `bin_promoted_iff_threshold`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:112](../TurmiteLean/Phase3/GammaGrowthBins.lean#L112).

```lean
TurmiteLean.Phase3.bin_promoted_iff_threshold : ∀ (t : Nat → Nat),
  t 0 = 1 →
    (∀ (i j : Nat), i < j → t i < t j) →
      (∀ (n : Nat), ∃ k, n < t k) →
        ∀ (k : Nat) (base target : TurmiteLean.BoundingBox.OptionalBox),
          TurmiteLean.BoundingBox.Below base target →
            TurmiteLean.Phase3.InScaleBin t k base →
              (TurmiteLean.Phase3.BinPromotion t base target ↔ t (k + 1) ≤ TurmiteLean.Phase3.inclusiveDiameter target)
```

### `dyadic_one_bin_iff`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:160](../TurmiteLean/Phase3/GammaGrowthBins.lean#L160).

```lean
TurmiteLean.Phase3.dyadic_one_bin_iff : ∀ (k : Nat) (base target : TurmiteLean.BoundingBox.OptionalBox),
  TurmiteLean.BoundingBox.Below base target →
    TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k base →
      TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold base target →
        (TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold (k + 1) target ↔
          TurmiteLean.Phase3.inclusiveDiameter target < 2 ^ (k + 2))
```

### `dyadic_multiple_bins_iff`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:167](../TurmiteLean/Phase3/GammaGrowthBins.lean#L167).

```lean
TurmiteLean.Phase3.dyadic_multiple_bins_iff : ∀ (k : Nat) (target : TurmiteLean.BoundingBox.OptionalBox),
  target ≠ none →
    ((∃ l, TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold l target ∧ k + 2 ≤ l) ↔
      2 ^ (k + 2) ≤ TurmiteLean.Phase3.inclusiveDiameter target)
```

### `flanking_promotion_iff`

D5b.5b S4; supporting P5 threshold criterion; referee4 §2.5/blind P5; D5b.5a §8. Frame: Pure boxes/thresholds/comparator; flanking corollaries add W and membership. Source [TurmiteLean/Phase3/GammaGrowthBins.lean:190](../TurmiteLean/Phase3/GammaGrowthBins.lean#L190).

```lean
TurmiteLean.Phase3.flanking_promotion_iff : ∀ (T : TurmiteLean.Configuration) (F : TurmiteLean.ExchangedCells)
  (h : TurmiteLean.SegmentExtraction.Terminates T F) (γ : TurmiteLean.Phase3.MarkedOldOrbit T F h)
  (star : TurmiteLean.Phase3.Star T F h γ) (O : TurmiteLean.Phase3.GammaReturnOrbitClass T F h γ star)
  (J : TurmiteLean.Phase2.Interval T F h),
  TurmiteLean.Phase2.currentIntervalOrbitClass T F h (F.switchConfiguration T) J =
      TurmiteLean.Phase3.gammaReturnToFinal T F h γ star O →
    ∀ (k : Nat),
      TurmiteLean.Phase3.InScaleBin TurmiteLean.Phase3.dyadicThreshold k (TurmiteLean.Phase3.flankingBox T F h J) →
        (TurmiteLean.Phase3.BinPromotion TurmiteLean.Phase3.dyadicThreshold (TurmiteLean.Phase3.flankingBox T F h J)
            (TurmiteLean.Phase3.gammaReturnBox T F h γ star O) ↔
          2 ^ (k + 1) ≤ TurmiteLean.Phase3.inclusiveDiameter (TurmiteLean.Phase3.gammaReturnBox T F h γ star O))
```

## 3. Negative controls and representative equations

| Control | Exact kernel names / meaning |
|---|---|
| C1 two final curves in one block | `InteractionBlocksExamples.c1_final_orbit_map_not_injective`, `c1_two_actual_final_curves`; marked and compressed noninjectivity in `GammaStarExamples.c1_final_to_piece_not_injective`, `GammaReturnOrbitExamples.c1_compressed_to_piece_not_injective` |
| Wrong forward companion rotation | `GammaReturnFactorisationExamples.triple_correct_control_count`, `triple_wrong_control_count`: 3 physical classes versus 1 inverse-direction class |
| Wrong δ/Θ order | `GammaReturnFactorisationExamples.two_piece_wrong_order`, `two_piece_correct_and_wrong_counts`: pointwise mismatch despite equal class counts |
| No piece-level Θ/Ψ descent | `GammaReturnFactorisationExamples.two_piece_not_descending` |
| Empty companion/different pieces | `GammaFlankingExamples.two_piece_empty_and_sites`, `two_piece_different_pieces_one_curve`, `two_piece_boxes_control` |
| Γ-only raw decoration insufficient | `GammaReturnSupportExamples.gamma_only_raw_insufficient` |
| Same coordinate, distinct actual arcs | `GammaReturnSupportExamples.shared_distinct_arcs_same_coordinate`; earlier local/route controls retain loops and parallel identities |
| C3 attachment without box growth | `GammaGrowthBinExamples.c3_first_returns`, `c3_physical_attachment`, `c3_companion_retained`, `c3_added_support`, `c3_support_union`, `c3_growth_control` |
| Box growth versus diameter/bin | `GammaGrowthBinExamples.c1_strict_same_diameter`, `blank_growth_same_bin`, `two_piece_growth_same_bin`, `c1_not_whole_gamma` |
| No max-of-bins rule | `GammaGrowthBinExamples.hull_not_max_constituent_bin` |
| Exact threshold / none | `GammaGrowthBinExamples.threshold_three_to_four`, `one_and_multiple_bin_controls`, `empty_no_bin` |

Representative identities are not just cardinality assertions: the explicit quotient lifts preserve actual interval representatives; route classes, current classes, Self pieces, restricted native sums, Ψ classes and physical affected curves are related by proved inverse maps. `gamma_return_affected_representative` locates the actual final curve at the entry end; `final_native_interval_class` and `final_native_reconstruction_coherent` reconcile independently defined quotients. `piece_decomposition_representative` and `piece_decomposition_transfer` give the restricted-sum interpretation. Exact types for these and all helpers are in the exhaustive register.

## 4. Explicit unformalised obligations

No accepted theorem selects LLRR's Γ/F, proves LLRR termination/STAR, identifies origin/Born/Lost or E_k/A_k, proves a Jordan embedding or same-side chord theorem, or derives the q chord formula or scaling exponent. General whole old-owner/intermediate geometry and its retention bridge remain separate. Static box counterexamples do not certify every paper legal-realisation/minimality claim. D5a C2 and the optional two-Self-site physical example remain outside the certified examples. The optional restricted Ψ fibre transfer is not a new theorem merely because a full-current restricted native decomposition exists.

## 5. Actual imports and historical milestones

The import table below is extracted from unchanged proof modules; it is an implementation dependency table, not an extra mathematical hypothesis.

| Production module | Actual direct imports |
|---|---|
| `LocalIncidence` | `TurmiteLean.Phase2.SwitchCompatibility`, `TurmiteLean.ExchangedArcGeometry` |
| `RoutingHypergraph` | `TurmiteLean.Phase3.LocalIncidence` |
| `InteractionBlocks` | `TurmiteLean.Phase3.RoutingHypergraph`, `TurmiteLean.Phase2.SwitchFactorisation` |
| `GammaStar` | `TurmiteLean.Phase3.InteractionBlocks` |
| `GammaPieces` | `TurmiteLean.Phase3.GammaStar` |
| `CompanionIncidence` | `TurmiteLean.Phase3.GammaPieces` |
| `CompanionHypergraph` | `TurmiteLean.Phase3.CompanionIncidence` |
| `GammaSlots` | `TurmiteLean.Phase3.CompanionIncidence` |
| `GammaReturn` | `TurmiteLean.Phase3.CompanionIncidence` |
| `GammaReturnFactorisation` | `TurmiteLean.Phase3.GammaSlots`, `TurmiteLean.Phase3.GammaReturn`, `TurmiteLean.Phase3.CompanionHypergraph` |
| `GammaReturnOrbits` | `TurmiteLean.Phase3.GammaReturn`, `TurmiteLean.Phase3.CompanionHypergraph` |
| `GammaReturnSupport` | `TurmiteLean.Phase3.GammaReturnOrbits`, `TurmiteLean.Phase2.IntervalBoundingBox` |
| `GammaReturnBoundingBox` | `TurmiteLean.Phase3.GammaReturnSupport` |
| `GammaFlankingBounds` | `TurmiteLean.Phase3.GammaReturnBoundingBox`, `TurmiteLean.Phase3.LocalIncidence` |
| `GammaGrowthBins` | `TurmiteLean.Phase3.GammaFlankingBounds` |

| Accepted milestone | Cumulative named / theorem / Phase III record counts |
|---|---|
| D5b.1 | 72 / 55 / 78 |
| D5b.2 | 144 / 106 / 168 |
| D5b.3 | 297 / 195 / 401 |
| D5b.4b | 747 / 490 / 977 |
| D5b.4c-b | 978 / 665 / 1282 |
| D5b.5b | 1169 / 801 / 1543 |
